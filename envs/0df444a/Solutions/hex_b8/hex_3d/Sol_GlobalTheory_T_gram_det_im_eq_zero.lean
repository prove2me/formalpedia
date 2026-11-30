-- Prove2me | solution 1 for GlobalTheory.T.gram_det_im_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:46:33.291711+00:00
-- url     : https://prove2.me/submissions/ac88ce9a-d9b2-409a-bb73-79af5bae7aa4

import Mathlib
import Definitions.hex_fc.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetImEqZero
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetImEqZeroStatement
import Theorems.hex_80.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_GramReal_gram_det_im_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (R : RiemLat E g Λ) (m : ℕ) (u : Fin m → Fin g → ℂ), (R.gram u).det.im = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.GramReal.gram_det_im_zero | exact GlobalTheory.CompanionTheory.Ar.Cusp.GramReal.gram_det_im_zero | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.GramReal.gram_det_im_zero <;> assumption)
end _root_.GlobalTheory.T
