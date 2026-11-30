-- Prove2me | solution 1 for MoserTardos.Inst.nres_eq_idx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:47:35.639505+00:00
-- url     : https://prove2.me/submissions/dec4a815-cc35-4733-9cf1-788739ff102a

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_2c.hex_6f.Thm_MoserTardos_Inst_le_of_mem
public import Theorems.hex_49.hex_f9.Thm_MoserTardos_Inst_dp_lt
public import Theorems.hex_04.hex_3b.Thm_MoserTardos_Inst_logAt_of_mem
public import Theorems.hex_48.hex_20.Thm_MoserTardos_Inst_adj_of_mem_nbrIncl
public import Theorems.hex_29.hex_12.Thm_MoserTardos_Inst_eq_of_lab_dp
public import Theorems.hex_41.hex_68.Thm_MoserTardos_Inst_mem_descF_self_iff
public import Theorems.hex_43.hex_fb.Thm_MoserTardos_Inst_verts_build_root
public import Theorems.hex_47.hex_24.Thm_MoserTardos_Inst_mem_nbrIncl_of_mem_vbl


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
variable {j₀ : Fin n}
namespace MoserTardos.Inst
theorem _root_.solution (hs : I.logAt T s = some j₀) {u : ℕ} (hu : I.Mem T s u) {i : ι}
    (hi : i ∈ I.vbl (I.lab T j₀ u)) {d : ℕ} (hsd : s ≤ d) :
    I.nres T i u = I.idx (I.verts (d + 1) j₀ (I.build T s d s j₀) 0).toFinset
      (I.lab T j₀ u, I.dp T s u) i := by
  classical
  rw [I.verts_build_root hs hsd]
  have hinj : Set.InjOn (fun u => (I.lab T j₀ u, I.dp T s u)) (I.descF T s s : Set ℕ) := by
    intro x hx y hy hxy
    exact I.eq_of_lab_dp hs (I.mem_descF_self_iff.1 hx) (I.mem_descF_self_iff.1 hy)
      (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  have himg : ((I.descF T s s).val.map fun u => (I.lab T j₀ u, I.dp T s u)).toFinset =
      (I.descF T s s).image fun u => (I.lab T j₀ u, I.dp T s u) := rfl
  unfold idx
  rw [himg, filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _))]
  unfold nres
  congr 1
  ext r'
  simp only [mem_filter, mem_range, I.mem_descF_self_iff]
  have hus := I.le_of_mem hu
  constructor
  · rintro ⟨hr', e, he, hie⟩
    have hadj : I.Adj (I.logAt T r') (I.logAt T u) :=
      ⟨e, _, he, I.logAt_of_mem hs hu, I.mem_nbrIncl_of_mem_vbl hie hi⟩
    obtain ⟨hm, hlt⟩ := I.dp_lt hr' hus hadj hu
    rw [I.logAt_of_mem hs hm] at he
    obtain rfl := Option.some.inj he
    exact ⟨hm, hlt, hie⟩
  · rintro ⟨hm, hlt, hie⟩
    refine ⟨?_, _, I.logAt_of_mem hs hm, hie⟩
    by_contra hge
    rcases (not_lt.1 hge).lt_or_eq with hgt | heq
    · have := (I.dp_lt hgt (I.le_of_mem hm)
        (I.adj_of_mem_nbrIncl hs hu hm (I.mem_nbrIncl_of_mem_vbl hi hie)) hm).2
      omega
    · subst heq
      omega
end MoserTardos.Inst
