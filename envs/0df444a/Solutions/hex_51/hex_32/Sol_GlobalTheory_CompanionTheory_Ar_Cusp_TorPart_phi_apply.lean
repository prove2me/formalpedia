-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.phi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:19:14.850137+00:00
-- url     : https://prove2.me/submissions/d17f553d-be71-4d13-8bcc-44e8ff46e76d

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_d2.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_theta_apply
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_thetaO_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
variable [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution (ρ : 𝓞 E →+* Module.End L V) {r : ℕ} (v : Fin r → V) (t : E →+* L)
    (w : Fin r → L) : phi ρ v t w = ∑ a, w a • HT.eigProj ρ t (v a) := by
  classical
  simp only [phi, LinearMap.comp_apply, thetaO_apply, theta_apply, LinearMap.coe_single]
  rw [Finset.sum_eq_single t]
  · simp
  · intro u _ hu
    simp [Pi.single_eq_of_ne hu]
  · simp
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
