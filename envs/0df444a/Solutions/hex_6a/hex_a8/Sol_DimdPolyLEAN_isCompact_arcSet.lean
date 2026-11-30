-- Prove2me | solution 1 for DimdPolyLEAN.isCompact_arcSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:27:45.212832+00:00
-- url     : https://prove2.me/submissions/b3c02edb-4424-4746-a655-12197abeb3c8

module
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Definitions.hex_b0.hex_06.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Definitions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Definitions.hex_4f.hex_40.Def_LeanPool_PhaseRetrieval_Constant_Internal_RotationalAveraging
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_f4.hex_fd.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_ImportedAnalyticInputs
public import Theorems.hex_e0.hex_a0.Thm_DimdPolyLEAN_continuous_arcParam
public import Theorems.hex_67.hex_41.Thm_DimdPolyLEAN_arcSet_eq_image

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DimdPolyLEAN
open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace DimdPolyLEAN
theorem _root_.solution (I : CircleArc) : IsCompact (arcSet I) := by
  rw [arcSet_eq_image]
  exact isCompact_Icc.image (continuous_arcParam I)
end DimdPolyLEAN
