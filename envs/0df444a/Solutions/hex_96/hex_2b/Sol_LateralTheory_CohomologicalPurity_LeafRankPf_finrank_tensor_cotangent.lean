-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafRankPf.finrank_tensor_cotangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:33:55.260562+00:00
-- url     : https://prove2.me/submissions/7199ce5e-2d9e-45b6-b9cb-7313c18cd74f

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf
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
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafRankPf
namespace LateralTheory.CohomologicalPurity.LeafRankPf
theorem _root_.solution {A K : Type*} [CommRing A] [Field K] [Algebra A K] (J : Ideal A)
    (hJ : ∀ a ∈ J, algebraMap A K a = 0) :
    Module.finrank K (K ⊗[A] J) = Module.finrank K (K ⊗[A] J.Cotangent) := by
  have hex := lTensor_exact K (LinearMap.exact_subtype_mkQ (J • (⊤ : Submodule A J)))
    (Submodule.mkQ_surjective _)
  have hz : ∀ (x : K) (z : J), z ∈ J • (⊤ : Submodule A J) → (x ⊗ₜ[A] z : K ⊗[A] J) = 0 := by
    intro x z hz
    refine Submodule.smul_induction_on (p := fun z => (x ⊗ₜ[A] z : K ⊗[A] J) = 0) hz ?_ ?_
    · intro a ha m _
      rw [← smul_tmul, Algebra.smul_def, hJ a ha, zero_mul, zero_tmul]
    · intro u v hu hv
      rw [tmul_add, hu, hv, add_zero]
  have h0 : LinearMap.lTensor K (J • (⊤ : Submodule A J)).subtype = 0 := by
    ext x z; exact hz x z z.2
  have hinj : Function.Injective (LinearMap.baseChange K (Ideal.toCotangent J)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have : y ∈ LinearMap.range (LinearMap.lTensor K (J • (⊤ : Submodule A J)).subtype) :=
      (hex y).mp (by rw [LinearMap.baseChange_eq_ltensor] at hy; exact hy)
    rw [h0, LinearMap.range_zero] at this
    simpa using this
  have hsurj : Function.Surjective (LinearMap.baseChange K (Ideal.toCotangent J)) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _)
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
end LateralTheory.CohomologicalPurity.LeafRankPf
