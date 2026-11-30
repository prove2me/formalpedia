-- Prove2me | solution 1 for LateralTheory.E.LeafRelPf.surj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:05.472227+00:00
-- url     : https://prove2.me/submissions/167a7572-ff95-43d9-8d2b-2668540e3d57

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)
omit [HomologicalComplex.HasHomotopyCofiber φ]
namespace LateralTheory.E.LeafRelPf
theorem _root_.solution (n m : ℤ) (hm : m + 1 = n) :
    Function.Surjective (cpre (Cocycle.ofHom φ) M n n (zero_add n)) ↔
      ∀ a : Cochain A M n, δ n (n + 1) a = 0 → ∃ (c : Cochain B M n) (e : Cochain A M m),
        δ n (n + 1) c = 0 ∧ a = (Cochain.ofHom φ).comp c (zero_add n) + δ m n e := by
  constructor
  · intro hs a ha
    obtain ⟨x, hx⟩ := hs (CohomologyClass.mk (Cocycle.mk a (n + 1) rfl ha))
    obtain ⟨c, rfl⟩ := x.mk_surjective
    rw [cpre_mk, ← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff,
      mem_coboundaries_iff _ m hm] at hx
    obtain ⟨e, he⟩ := hx
    refine ⟨c.1, -e, Cocycle.δ_eq_zero _ _, ?_⟩
    simp [zcomp] at he
    rw [δ_neg, he]
    abel
  · intro h x
    obtain ⟨a, rfl⟩ := x.mk_surjective
    obtain ⟨c, e, hc, he⟩ := h a.1 (Cocycle.δ_eq_zero _ _)
    refine ⟨CohomologyClass.mk (Cocycle.mk c (n + 1) rfl hc), ?_⟩
    rw [cpre_mk, ← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff,
      mem_coboundaries_iff _ m hm]
    refine ⟨-e, ?_⟩
    simp [zcomp, he]
end LateralTheory.E.LeafRelPf
