-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PhiI.isPsh_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:59:26.123549+00:00
-- url     : https://prove2.me/submissions/b36085c9-59c1-42a0-b1f9-56581af0ed34

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_ad.hex_19.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFamilySmoothEntriesStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_b9.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentPolynomialInActionStatement
import Definitions.hex_8c.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicQuotientStructureStatement
import Definitions.hex_14.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicLocalQuotientMapStatement
import Definitions.hex_88.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrameStatement
import Definitions.hex_42.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicSpanCoefficientsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
import Definitions.hex_69.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosIffLinearIndependentStatement
import Definitions.hex_e3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetCuspFramePlurisubharmonic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
open ReciprocityTheory.AnForm.A (IsPsh)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
theorem _root_.solution {d : ℕ} {U : Set (Fin d → ℂ)} {φ ψ : (Fin d → ℂ) → ℝ} (hφ : IsPsh U φ) (hψ : IsPsh U ψ) :
    IsPsh U (fun z => φ z + ψ z) := by
  refine ⟨hφ.1.add hψ.1, fun z w hd => ?_⟩
  obtain ⟨h1, h2⟩ := hφ.2 z w hd
  obtain ⟨h3, h4⟩ := hψ.2 z w hd
  refine ⟨h1.add h3, ?_⟩
  have e := Real.circleAverage_fun_add h1 h3
  show φ z + ψ z ≤ Real.circleAverage (fun ζ : ℂ => φ (z + ζ • w) + ψ (z + ζ • w)) 0 1
  rw [e]
  linarith
end GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
