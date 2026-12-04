-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.rootNumber_mul_rootNumber_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:47:30.510385+00:00
-- url     : https://prove2.me/submissions/ae1c62f6-be44-411f-b02d-03d7bef614ba

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Theorems.hex_fd.hex_25.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq_rootNumber_mul
import Theorems.hex_00.hex_8f.Thm_GroundTheory_Global_HeckeCharacter_two_ne_pole
import Theorems.hex_9c.hex_06.Thm_GroundTheory_Global_HeckeCharacter_neg_one_ne_pole
import Theorems.hex_5f.hex_46.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_two_ne_zero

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
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution : χ.rootNumber * χ⁻¹.rootNumber = 1 := by
  have h1 := χ.completedLFunction_eq_rootNumber_mul (s := 2) fun τ _ ↦ two_ne_pole τ
  have h2 := χ⁻¹.completedLFunction_eq_rootNumber_mul (s := -1) fun τ _ ↦ neg_one_ne_pole τ
  rw [inv_inv, show (1 : ℂ) - -1 = 2 by norm_num] at h2
  rw [show (1 : ℂ) - 2 = -1 by norm_num, h2, ← mul_assoc] at h1
  exact mul_right_cancel₀ χ.completedLFunction_two_ne_zero (h1.symm.trans (one_mul _).symm)
end GroundTheory.Global.HeckeCharacter
