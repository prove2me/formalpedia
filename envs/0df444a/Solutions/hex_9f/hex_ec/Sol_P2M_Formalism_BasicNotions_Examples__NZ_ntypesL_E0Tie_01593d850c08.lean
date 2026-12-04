-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_ntypesL_E0Tie_01593d850c08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:21.867949+00:00
-- url     : https://prove2.me/submissions/55c368de-322c-45d5-a666-eb66d3edc85a

import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Theorems.hex_67.hex_35.Thm_P2M_Formalism_BasicNotions_Examples__NZ_labelCharacter_idempotent_one_ca8f93fdab17
import Theorems.hex_6d.hex_cb.Thm_P2M_Formalism_BasicNotions_Examples__NZ_labelNewtypes_idempotent_eq_05044a764aa9
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_2e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_ambientAction_idempotent_19a0aea92b0d
import Theorems.hex_6e.hex_0c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_matrixAction_idempotent_ac24ce58c29b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable {H} (Lb : Lbl H)
variable (H) (what₂ : Rows.Data R) (h : NHyp H what₂)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ht htm) (hA : ∀ μ, what₂.eOp μ = 1) (hM : ∀ μ j, what₂.eMt μ j = 1) :
    (ntypesL H Lb what₂ h ht htm).IdempotentMatchesAction := by
  have key : (⟨(ntypesL H Lb what₂ h ht htm).e0, idempotent_mem_center _⟩ :
      Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g (ndG H Lb what₂ h)))) = ⟨_, labelIdempotent_mem_center H Lb what₂ h⟩ :=
    Subtype.ext (labelNewtypes_idempotent_eq H Lb what₂ h ht htm)
  refine ⟨fun μ => ?_, fun μ j => ?_⟩
  · rw [hA, ambientAction_idempotent, key]
    show (1 : Module.End ℂ (what₂.Amb μ)) = Algebra.ofId ℂ _ (omL H Lb what₂ h ht _)
    rw [labelCharacter_idempotent_one, map_one]
  · rw [hM, matrixAction_idempotent, key]
    show (1 : Module.End ℂ (what₂.Mt μ j)) = Algebra.ofId ℂ _ (omL H Lb what₂ h ht _)
    rw [labelCharacter_idempotent_one, map_one]
end Formalism.BasicNotions.Examples₂.NZ
