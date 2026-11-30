-- Prove2me | solution 1 for GlobalTheory.InterpCurv.hasDerivAt_logisticFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:49.887288+00:00
-- url     : https://prove2.me/submissions/053b5280-9df1-43be-9ee4-520cf9e17a9e

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_87.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormula
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution (κ L v : ℝ) :
    HasDerivAt (logisticFactor κ L)
      (-κ * logisticFactor κ L v * (1 - logisticFactor κ L v)) v := by
  have he : HasDerivAt (fun w => Real.exp (κ * (w - L))) (Real.exp (κ * (v - L)) * κ) v := by
    have h1 : HasDerivAt (fun w => κ * (w - L)) κ v := by
      simpa using ((hasDerivAt_id v).sub_const L).const_mul κ
    exact h1.exp
  have hpos : 0 < 1 + Real.exp (κ * (v - L)) := by positivity
  have h2 := (he.const_add 1).inv hpos.ne'
  have h3 : HasDerivAt (logisticFactor κ L)
      (-(Real.exp (κ * (v - L)) * κ) / (1 + Real.exp (κ * (v - L))) ^ 2) v := by
    have : logisticFactor κ L = fun w => (1 + Real.exp (κ * (w - L)))⁻¹ := by
      funext w; simp [logisticFactor]
    rw [this]; exact h2
  convert h3 using 1
  simp only [logisticFactor]
  field_simp
  ring
end GlobalTheory.InterpCurv
