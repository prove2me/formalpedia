-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.isPlanar_of_minorModel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:27:35.581343+00:00
-- url     : https://prove2.me/submissions/2e44791e-636c-40c5-9867-5fc8f506438a

module
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
public import Definitions.hex_42.hex_0d.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorModel
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Theorems.hex_9f.hex_75.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_SameBranch_trans
public import Theorems.hex_03.hex_6f.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_exists_symm_choice
public import Theorems.hex_f1.hex_b2.Thm_LeanPool_K5MinorFreeChoosability_RedInv_reduce
public import Theorems.hex_be.hex_3a.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_connSet
public import Theorems.hex_ce.hex_24.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_eq_of_mem
public import Theorems.hex_1e.hex_37.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_finite_of_finite
public import Theorems.hex_d9.hex_e0.Thm_LeanPool_K5MinorFreeChoosability_RIn_refl
public import Theorems.hex_a7.hex_0f.Thm_LeanPool_K5MinorFreeChoosability_RIn_symm
public import Theorems.hex_59.hex_a8.Thm_LeanPool_K5MinorFreeChoosability_RIn_tail
public import Theorems.hex_dd.hex_57.Thm_LeanPool_K5MinorFreeChoosability_RIn_trans
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_a3.hex_86.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_nonneg
public import Theorems.hex_52.hex_39.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_ofSubtype
public import Theorems.hex_2e.hex_61.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_permCongr
public import Theorems.hex_7b.hex_f8.Thm_LeanPool_K5MinorFreeChoosability_restrict_adj
public import Theorems.hex_d7.hex_4e.Thm_LeanPool_K5MinorFreeChoosability_sameCycle_permCongr_iff
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply
attribute [local simp] LeanPool.K5MinorFreeChoosability.restrict_adj



set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite V] (hG : IsPlanar G) (M : MinorModel G H) :
    IsPlanar H := by
  classical
  have := Fintype.ofFinite V
  have hW : Finite W := M.finite_of_finite
  have hDfin : Finite G.Dart := inferInstance
  obtain ⟨P⟩ := hG
  obtain ⟨cd, hcd1, hcd2, hcds⟩ := M.exists_symm_choice
  have hcd_inj : Function.Injective cd := by
    intro e e' h
    have h1 : e.fst = e'.fst := M.eq_of_mem (hcd1 e) (h ▸ hcd1 e')
    have h2 : e.snd = e'.snd := M.eq_of_mem (hcd2 e) (h ▸ hcd2 e')
    exact SimpleGraph.Dart.ext_iff _ _ |>.2 (Prod.ext h1 h2)
  let inK : G.Dart → Prop := fun z => ∃ e, cd e = z
  have hKsymm : ∀ z, inK z → inK z.symm := by
    rintro z ⟨e, rfl⟩
    exact ⟨e.symm, hcds e⟩
  have I0 : RedInv M inK Finset.univ P.rot (dartSymm G) id := by
    refine ⟨fun z hz => absurd (Finset.mem_univ z) hz, fun z _ => Finset.mem_univ _,
      fun z _ => rfl, fun z => ?_, fun z _ w _ h => P.isRotationSystem.sameCycle z w h,
      fun u v h => Or.inl h, fun z hz => absurd (Finset.mem_univ z) hz,
      fun z _ => Finset.mem_univ _⟩
    simp [P.isRotationSystem.fst_apply z]
  obtain ⟨A, σ, α, r, I, hAK, hδ⟩ := RedInv.reduce hKsymm _ _ _ _ _ rfl I0
  rw [P.eulerDefect_eq_zero] at hδ
  have hmemA : ∀ e, cd e ∈ A := fun e => I.K_sub _ ⟨e, rfl⟩
  -- `r` is constant on branch sets
  have hconst : ∀ w x y, x ∈ M.branch w → y ∈ M.branch w → r x = r y := by
    intro w x y hx hy
    have hr := (M.connSet w).2 x hx y hy
    clear hy
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨hadj, hb, hc⟩ := hbc
      refine ih.trans ?_
      let d : G.Dart := ⟨(b, c), hadj⟩
      have hdA : d ∉ A := by
        intro hd
        obtain ⟨e, he⟩ := hAK d hd
        have h1 : e.fst = w := M.eq_of_mem (hcd1 e) (by rw [he]; exact hb)
        have h2 : e.snd = w := M.eq_of_mem (hcd2 e) (by rw [he]; exact hc)
        exact e.adj.ne (h1.trans h2.symm)
      exact I.internal d hdA ⟨w, hb, hc⟩
  -- restriction to the kept darts
  have hσA : ∀ x, σ x ∈ A ↔ x ∈ A := by
    intro x
    constructor
    · intro h
      by_contra hx
      rw [(I.fix_out x hx).1] at h
      exact hx h
    · intro h
      by_contra hx
      have h2 : σ x = x := σ.injective (I.fix_out _ hx).1
      rw [h2] at hx
      exact hx h
  have hαA : ∀ x, α x ∈ A ↔ x ∈ A := by
    intro x
    constructor
    · intro h
      by_contra hx
      rw [(I.fix_out x hx).2] at h
      exact hx h
    · intro h
      rw [I.α_eq x h]
      exact I.symm_mem x h
  let g : H.Dart → {z // z ∈ A} := fun e => ⟨cd e, hmemA e⟩
  have hg : Function.Bijective g := by
    refine ⟨fun e e' h => hcd_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ => ?_⟩
    obtain ⟨e, he⟩ := hAK z hz
    exact ⟨e, Subtype.ext he⟩
  let eA : {z // z ∈ A} ≃ H.Dart := (Equiv.ofBijective g hg).symm
  have heA_symm : ∀ e, eA.symm e = g e := fun e => rfl
  have heA : ∀ e, eA (g e) = e := fun e => eA.apply_symm_apply e
  let σH : Perm H.Dart := eA.permCongr (σ.subtypePerm hσA)
  have hσH : ∀ e, cd (σH e) = σ (cd e) := by
    intro e
    have : g (σH e) = σ.subtypePerm hσA (g e) := by
      simp only [σH, permCongr_apply, heA_symm]
      exact eA.symm_apply_apply _
    exact congrArg Subtype.val this
  have hαH : eA.permCongr (α.subtypePerm hαA) = dartSymm H := by
    ext1 e
    apply hcd_inj
    have : g (eA.permCongr (α.subtypePerm hαA) e) = α.subtypePerm hαA (g e) := by
      simp only [permCongr_apply, heA_symm]
      exact eA.symm_apply_apply _
    have h2 : cd (eA.permCongr (α.subtypePerm hαA) e) = α (cd e) := congrArg Subtype.val this
    rw [h2, dartSymm_apply, hcds]
    exact I.α_eq _ (hmemA e)
  refine ⟨⟨σH, ⟨fun e => ?_, fun e1 e2 h12 => ?_⟩, ?_⟩⟩
  · have h1 : r (cd (σH e)).fst = r (cd e).fst := by rw [hσH]; exact I.r_rot _
    rcases I.r_inj _ _ h1 with h | ⟨w, hw1, hw2⟩
    · exact M.eq_of_mem (hcd1 _) (h ▸ hcd1 e)
    · exact (M.eq_of_mem (hcd1 _) hw1).trans (M.eq_of_mem (hcd1 e) hw2).symm
  · have hr : r (cd e1).fst = r (cd e2).fst := hconst e1.fst _ _ (hcd1 e1) (h12 ▸ hcd1 e2)
    have hs := I.cyc _ (hmemA e1) _ (hmemA e2) hr
    have hs' : SameCycle (σ.subtypePerm hσA) (g e1) (g e2) := sameCycle_subtypePerm.2 hs
    rw [sameCycle_permCongr_iff eA, heA, heA] at hs'
    exact hs'
  · have hfin : Finite H.Dart := Finite.of_equiv _ eA
    have hle : eulerDefect σH (dartSymm H) ≤ 0 := by
      rw [← hαH, eulerDefect_permCongr, ← eulerDefect_ofSubtype,
        ofSubtype_subtypePerm _ (fun x hx => by_contra fun h => hx (I.fix_out x h).1),
        ofSubtype_subtypePerm _ (fun x hx => by_contra fun h => hx (I.fix_out x h).2)]
      exact hδ
    exact le_antisymm hle (eulerDefect_nonneg _ _)
end LeanPool.K5MinorFreeChoosability
