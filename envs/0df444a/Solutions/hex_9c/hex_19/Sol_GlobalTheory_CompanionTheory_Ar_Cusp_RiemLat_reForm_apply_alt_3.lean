-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat.reForm_apply_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:19.522767+00:00
-- url     : https://prove2.me/submissions/c1567bf7-7200-4ccb-b897-9efb795717f4

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminantStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_d6.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMinkowskiCovolumeBound
import Definitions.hex_76.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PCuspWeightBound
import Definitions.hex_f0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder InnerProductSpace
open GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
theorem solution (x y : Fin g → ℂ) : R.realPartBilinForm x y = (R.ip x y).re := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold R.realPartBilinForm; try unfold R.ip; first | rfl | omega | ring | norm_num | simp_all | grind)
