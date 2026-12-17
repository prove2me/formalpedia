-- Prove2me | solution 1 for GlobalTheory.KernelBd.exists_det_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:46:22.449486+00:00
-- url     : https://prove2.me/submissions/84331e84-30b2-4fd9-863b-357297ef4fb4

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformDerivativeApproxStatement
import Definitions.hex_66.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerFormCompactBoundsStatement
import Definitions.hex_e2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelStatement
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory Set Metric
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ChernReg
open GlobalTheory GlobalTheory.KernelBd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.KernelBd
theorem _root_.solution [FiniteDimensional ℝ E] : ∃ ε > 0, ∀ L : E →L[ℝ] E,
    ‖L - ContinuousLinearMap.id ℝ E‖ ≤ ε → 1 / 2 ≤ |L.det| := by
  have hc : ContinuousAt (fun L : E →L[ℝ] E => L.det) (ContinuousLinearMap.id ℝ E) :=
    ContinuousLinearMap.continuous_det.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨ε, hε, h⟩ := hc (1 / 2) (by norm_num)
  refine ⟨ε / 2, by positivity, fun L hL => ?_⟩
  have h1 := h (x := L) (by rw [dist_eq_norm]; linarith)
  have hid : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
  rw [Real.dist_eq, hid] at h1
  linarith [le_abs_self L.det, (abs_sub_lt_iff.1 h1).2]
end GlobalTheory.KernelBd
