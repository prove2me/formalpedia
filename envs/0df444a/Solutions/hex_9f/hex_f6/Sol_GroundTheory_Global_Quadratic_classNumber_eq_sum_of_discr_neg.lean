-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.classNumber_eq_sum_of_discr_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:28:35.565508+00:00
-- url     : https://prove2.me/submissions/816f1908-0bb1-49b2-bfb4-2c65b8ac69e5

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Theorems.hex_e1.hex_6e.Thm_GroundTheory_Global_Quadratic_kroneckerChar_ne_one
import Theorems.hex_9c.hex_cd.Thm_GroundTheory_Global_Quadratic_LFunction_kroneckerChar_zero
import Theorems.hex_fb.hex_27.Thm_GroundTheory_Global_Quadratic_LFunction_zero_eq_of_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module GroundTheory.LocalField NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (hd : discr K < 0) :
    (classNumber K : ℂ) = -(torsionOrder K / (2 * (discr K).natAbs)) *
      ∑ a : ZMod (discr K).natAbs, kroneckerChar K a * (a.val : ℂ) := by
  have h0 := LFunction_kroneckerChar_zero K hd
  rw [LFunction_zero_eq_of_ne_one (kroneckerChar_ne_one K)] at h0
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (torsionOrder_ne_zero K)
  have hN : ((discr K).natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 (discr_ne_zero K))
  calc (classNumber K : ℂ) = (torsionOrder K / 2) * (2 * classNumber K / torsionOrder K) := by
        field_simp
    _ = (torsionOrder K / 2) * (-(1 / ((discr K).natAbs : ℂ)) *
          ∑ a : ZMod (discr K).natAbs, kroneckerChar K a * (a.val : ℂ)) := by rw [h0]
    _ = _ := by ring
end GroundTheory.Global.Quadratic
