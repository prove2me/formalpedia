-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.detPow_mul_detPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:39.975128+00:00
-- url     : https://prove2.me/submissions/eda00e3b-1e6e-4c66-b287-b573567c5604

import Mathlib
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Definitions.hex_f3.hex_af.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockKernel
import Theorems.hex_1d.hex_28.Thm_GroundTheory_Automorphic_GodementJacquet_det_ne_zero
import Theorems.hex_c5.hex_cc.Thm_GroundTheory_Automorphic_Measures_modulus_ne_zero
import Theorems.hex_91.hex_ee.Thm_GroundTheory_LocalField_modulus_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix ValuativeRel
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (g : GL (Fin m) F) (a b : ℂ) : detPow g a * detPow g b = detPow g (a + b) := by
  have h : (absDet g : ℂ) ≠ 0 := by
    rw [absDet]
    exact_mod_cast LocalField.modulus_ne_zero (det_ne_zero g)
  rw [detPow, detPow, detPow, Complex.cpow_add _ _ h]
end GroundTheory.Automorphic.GodementJacquet
