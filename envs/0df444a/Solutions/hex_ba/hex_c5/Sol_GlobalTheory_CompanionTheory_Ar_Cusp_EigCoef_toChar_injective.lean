-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.EigCoef.toChar_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:22:24.773954+00:00
-- url     : https://prove2.me/submissions/b87c9130-6794-4827-adac-cff06f1ca157

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_c4.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomial
import Theorems.hex_c6.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_EigCoef_comp_injective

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
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.EigCoef
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.EigCoef
theorem _root_.solution : Function.Injective (toChar (E := E)) := by
  intro s s' h
  exact comp_injective (RingHom.ext fun a => DFunLike.congr_fun h a)
end GlobalTheory.CompanionTheory.Ar.Cusp.EigCoef
