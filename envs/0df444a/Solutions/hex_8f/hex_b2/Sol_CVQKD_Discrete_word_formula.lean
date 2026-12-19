-- Prove2me | solution 1 for CVQKD.Discrete.word_formula
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:35.819503+00:00
-- url     : https://prove2.me/submissions/31cb8892-18e0-44bf-ad42-13c3e480fa07

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable [SeparableSpace E]

theorem solution (f : Sample n m → HermitianTC E) (hp : ∀ z, Positive (f z)) (y : Outcome n) :
    operator (wordMarginal f y) = (Real.pi⁻¹)^n • operator (∑ r, f (y,r)) := by
  have hi : Integrable (fun r => f (y,r)) (wordMeasure n m) := by
    rw [wordMeasure]
    exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top
  rw [wordMarginal,densityIntegral_operator hi (Eventually.of_forall fun _ => hp _),
    ambientIntegral,wordMeasure,integral_smul_measure,integral_count,map_sum,
    ENNReal.toReal_ofReal (by positivity)]
