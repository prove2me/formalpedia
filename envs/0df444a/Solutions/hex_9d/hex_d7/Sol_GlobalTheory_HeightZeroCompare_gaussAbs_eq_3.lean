-- Prove2me | solution 3 for GlobalTheory.HeightZeroCompare.gaussAbs_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:54:24.468398+00:00
-- url     : https://prove2.me/submissions/f112e185-301e-4929-b0c3-dd984baeda5d

import Mathlib
import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SphereBlockLogMean
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SjIffJensenInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightZeroCompare
open ReciprocityTheory.MultiplicativeHeights GlobalTheory.IndefiniteRowSideFullHecke.UnitSphereMeasure
theorem solution {K : Type} [Field K] [NumberField K] {ι : Type} (w : FinitePlace K)
    (f : MvPolynomial ι K) : gaussAbs w f = gaussAbsValue w f := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold gaussAbs; try unfold gaussAbsValue; first | rfl | ring | abel | norm_num | simp_all | grind)
