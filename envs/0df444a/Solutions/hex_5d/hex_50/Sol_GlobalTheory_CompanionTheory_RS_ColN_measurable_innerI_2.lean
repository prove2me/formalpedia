-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RS.ColN.measurable_innerI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:13:56.38925+00:00
-- url     : https://prove2.me/submissions/735fafb7-d813-42a6-809a-c7123e20330d

import Mathlib
import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableInnerIBlkU
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS GlobalTheory.CompanionTheory.RS.ColN
open PositivityTheory.AdelicQuotientData
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
theorem solution (d : ℕ) [SFinite (nuD E k d)] {F : GA E k → ℝ≥0∞} (hF : Measurable F) (g : GA E k) :
    Measurable (innerI d F g) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold innerI; first | fun_prop | continuity | measurability | simp_all | aesop)
