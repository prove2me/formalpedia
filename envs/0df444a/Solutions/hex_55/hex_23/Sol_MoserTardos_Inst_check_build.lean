-- Prove2me | solution 1 for MoserTardos.Inst.check_build
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:11:16.392746+00:00
-- url     : https://prove2.me/submissions/c286a9c7-b7ab-4e03-9a50-cb64d96e19b3

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_35.hex_6e.Thm_MoserTardos_Inst_ev_of_logAt
public import Theorems.hex_08.hex_77.Thm_MoserTardos_Inst_run_spec
public import Theorems.hex_04.hex_3b.Thm_MoserTardos_Inst_logAt_of_mem
public import Theorems.hex_2f.hex_5a.Thm_MoserTardos_Inst_not_mem_nbrIncl_of_dp_eq
public import Theorems.hex_29.hex_12.Thm_MoserTardos_Inst_eq_of_lab_dp
public import Theorems.hex_41.hex_68.Thm_MoserTardos_Inst_mem_descF_self_iff
public import Theorems.hex_43.hex_fb.Thm_MoserTardos_Inst_verts_build_root
public import Theorems.hex_5b.hex_7b.Thm_MoserTardos_Inst_nres_eq_idx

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
theorem _root_.solution (a₀ : α) {L d : ℕ} (T' : ι × Fin L → α)
    (hs : I.logAt (extend a₀ T') s = some j₀) (hsL : s < L) (hsd : s ≤ d) :
    I.Check a₀ (I.build (extend a₀ T') s d s j₀) T' := by
  classical
  set T := extend a₀ T' with hT
  have hV := I.verts_build_root hs hsd
  have hinj : ∀ x ∈ (I.descF T s s).val, ∀ y ∈ (I.descF T s s).val,
      (I.lab T j₀ x, I.dp T s x) = (I.lab T j₀ y, I.dp T s y) → x = y := by
    intro x hx y hy hxy
    exact I.eq_of_lab_dp hs (I.mem_descF_self_iff.1 hx) (I.mem_descF_self_iff.1 hy)
      (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hV]
    exact Multiset.Nodup.map_on hinj (I.descF T s s).nodup
  · rw [hV]
    intro v hv w hw hne hd
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hv
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw
    exact I.not_mem_nbrIncl_of_dp_eq hs (I.mem_descF_self_iff.1 hx) (I.mem_descF_self_iff.1 hy)
      (fun h => hne (h ▸ rfl)) hd
  · rw [hV, Multiset.card_map]
    have : (I.descF T s s).card ≤ (range (s + 1)).card := card_le_card (filter_subset _ _)
    rw [card_range] at this
    exact (show (I.descF T s s).val.card = (I.descF T s s).card from rfl) ▸ (by omega)
  · intro v hv
    have hv' := hv
    rw [hV] at hv'
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hv'
    have hum := I.mem_descF_self_iff.1 hu
    have hev := I.ev_of_logAt (I.logAt_of_mem hs hum)
    refine (I.dep _ _ _ fun i hi => ?_).1 hev
    rw [(I.run_spec T i u).2, I.nres_eq_idx hs hum hi hsd]
end MoserTardos.Inst
