-- Prove2me | solution 1 for GlobalTheory.EtC.GalSec.Tens.lem_ref
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:38:53.554275+00:00
-- url     : https://prove2.me/submissions/cba91deb-3d55-4b62-93a4-97c502cb653e

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUnivers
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


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
private theorem prim_lemma (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsSeparable K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] :
    ∃ θ : Ω, IntermediateField.adjoin K {θ} = E := by
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E Ω
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  refine ⟨(α : Ω), ?_⟩
  simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
    congr_arg IntermediateField.lift hα
namespace GlobalTheory.EtC.GalSec.Tens
end GlobalTheory.EtC.GalSec.Tens
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
namespace GlobalTheory.EtC.GalSec.Tens
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (θ₁ θ₂ : Ω), ∃ θ : Ω, θ₁ ∈ IntermediateField.adjoin K {θ} ∧ θ₂ ∈ IntermediateField.adjoin K {θ} := by
  intro K Ω _ _ _ _ θ₁ θ₂
  have h1 : IsIntegral K θ₁ := (Algebra.IsSeparable.isSeparable K θ₁).isIntegral
  have h2 : IsIntegral K θ₂ := (Algebra.IsSeparable.isSeparable K θ₂).isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K {θ₁, θ₂}) :=
    IntermediateField.finiteDimensional_adjoin_pair h1 h2
  obtain ⟨θ, hθ⟩ := prim_lemma K Ω (IntermediateField.adjoin K {θ₁, θ₂})
  refine ⟨θ, ?_, ?_⟩ <;> rw [hθ]
  · exact IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  · exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)
end GlobalTheory.EtC.GalSec.Tens
