-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LinPt.sum_normDegree_img_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:03:06.01916+00:00
-- url     : https://prove2.me/submissions/5b294511-e02c-45dc-a864-5d7229b67144

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_4d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeOrthogonalSumStatement
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Definitions.hex_1d.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DegreeTopEqArithDegree
import Definitions.hex_3e.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PInteriorDichotomy
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Theorems.hex_98.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LinPt_img_eq
import Theorems.hex_2c.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LinPt_saturation_iSup_img
import Theorems.hex_a5.hex_58.Thm_GlobalTheory_T_normalized_degree_orthogonal_sum
import Theorems.hex_fe.hex_32.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_degree_le_of_le_of_rank_eq_88525c8fefc7
import Theorems.hex_6b.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_saturation_eac016b7948a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights Polynomial
open GlobalTheory.CompanionTheory.Ar.Cusp.LinPt
variable {E L Ψ : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Fintype Ψ] {V : Type} [AddCommGroup V]
  [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LinPt
theorem _root_.solution (hcard : 2 * Fintype.card Ψ = Module.finrank ℚ E) :
    ∑ s, A.Bq.normDegree (A.img s) ≤ A.Bq.normDegree ⊤ := by
  have hI := GlobalTheory.T.normalized_degree_orthogonal_sum L A.Bq (Ψ ⊕ Ψ) A.img (fun s s' h => by
    rw [img_eq, img_eq]
    exact A.orth s s' h)
  have hr : A.Bq.rank (⨆ s, A.img s) = A.Bq.rank ⊤ := by
    have := CanonicalFiltration.rank_saturation A.Bq (⨆ s, A.img s)
    rw [A.saturation_iSup_img hcard] at this
    exact this.symm
  rw [← hI.1]
  exact div_le_div_of_nonneg_right (CanonicalFiltration.degree_le_of_le_of_rank_eq A.Bq le_top hr)
    (Nat.cast_nonneg _)
end GlobalTheory.CompanionTheory.Ar.Cusp.LinPt
