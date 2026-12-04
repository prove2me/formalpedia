-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.tendsto_mul_completedLFunction_neg_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:01.21852+00:00
-- url     : https://prove2.me/submissions/7ec4b4d9-a0dc-4811-ad13-5d06f09fd6d2

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Theorems.hex_41.hex_b6.Thm_GroundTheory_Global_HeckeCharacter_tendsto_const_mul_cpow_half
import Theorems.hex_f1.hex_5c.Thm_GroundTheory_Global_HeckeCharacter_testFunction_mem
import Theorems.hex_0c.hex_c7.Thm_GroundTheory_Global_HeckeCharacter_testFunction_zero_of_forall
import Theorems.hex_d5.hex_a5.Thm_GroundTheory_Global_tendsto_mul_tateZeta_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
variable {χ} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution :
    Tendsto (fun s ↦ (s + (τ : ℂ) * I) * χ.completedLFunction s) (𝓝[≠] (-((τ : ℂ) * I)))
      (𝓝 (-(((normOneClassMeasure K univ).toReal : ℂ) * ((π : ℂ) ^ nrComplexPlaces K)⁻¹ *
        (χ.discrNormConductor : ℂ) ^ (-((τ : ℂ) * I) / 2)))) := by
  have h := (χ.tendsto_const_mul_cpow_half (-((τ : ℂ) * I))).mul
    (tendsto_mul_tateZeta_neg hτ χ.testFunction_mem)
  rw [testFunction_zero_of_forall hτ] at h
  refine (h.congr fun s ↦ ?_).trans (le_of_eq (congrArg 𝓝 (by ring)))
  rw [completedLFunction]
  ring
end GroundTheory.Global.HeckeCharacter
