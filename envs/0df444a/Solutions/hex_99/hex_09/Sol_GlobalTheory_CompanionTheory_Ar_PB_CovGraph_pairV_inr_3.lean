-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.PB.CovGraph.pairV_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:16:01.527573+00:00
-- url     : https://prove2.me/submissions/c11c5d19-fd7b-4ee7-bf12-977bd319eb68

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ']
  {y' : (Σ k, ι' k) → Φ'}
theorem solution {R : Type} (a : (Σ k, ι k) → R) (b : (Σ k, ι' k) → R) (p : Σ k, ι' k) :
    pairV a b (inrV p) = b p := by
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
  | (try unfold pairV; try unfold inrV; first | rfl | ring | abel | norm_num | simp_all | grind)
