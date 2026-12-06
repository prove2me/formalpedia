-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKEq2.fin_bd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:55:29.428497+00:00
-- url     : https://prove2.me/submissions/7754b29b-f8fb-4875-9066-33c1211b9c74

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_09.hex_d1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualitySecondOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PKEq2
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
theorem solution {X : ℂ} {B C x y : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : ‖X‖ₑ ≤ ENNReal.ofReal B * ENNReal.ofReal (C * x)) : ‖X‖ ≤ B * max C 0 * y := by
  have h1 : ENNReal.ofReal ‖X‖ ≤ ENNReal.ofReal (B * (max C 0 * y)) := by
    calc
      ENNReal.ofReal ‖X‖ = ‖X‖ₑ := ofReal_norm X
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (C * x) := h
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (max C 0 * y) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left C 0) hxy hx (le_max_right C 0))) _
      _ = ENNReal.ofReal (B * (max C 0 * y)) := (ENNReal.ofReal_mul hB).symm
  have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB (mul_nonneg (le_max_right C 0) (hx.trans hxy)))).mp h1
  linarith [mul_assoc B (max C 0) y]
