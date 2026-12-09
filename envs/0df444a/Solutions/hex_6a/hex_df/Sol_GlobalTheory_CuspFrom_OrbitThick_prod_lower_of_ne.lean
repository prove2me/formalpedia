-- Prove2me | solution 1 for GlobalTheory.CuspFrom.OrbitThick.prod_lower_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:39:41.830313+00:00
-- url     : https://prove2.me/submissions/4eebf098-52ed-4442-b964-02d45db856ec

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_86.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMatMulVec
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_34.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IntegerApproximationCountHolds
import Definitions.hex_94.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_EventuallyComparable
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlowOrbitFirstMinimumOfIsotropicFlowMajorant
import Theorems.hex_25.hex_a3.Thm_GlobalTheory_CuspFrom_OrbitThick_den_ne_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_80.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticCoefficientForms_one_le_prod_norm
import Theorems.hex_b8.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_herm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CuspFrom GlobalTheory.CuspFrom.OrbitThick
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.CuspFrom.OrbitThick
theorem _root_.solution {y : Frame X.Ψ r}
    (hcs : ∀ (τ : X.Ψ) (v w : Fin r → ℂ), ‖hermC τ.1 X.Gm v w‖ ^ 2 ≤ X.maj y τ v * X.maj y τ w)
    {ξ v : Fin r → E} (hξ : ξ ∈ X.Λ) (hv : v ∈ X.Λ) (h : herm X.Gm v ξ ≠ 0) :
    ∏ τ, X.c τ ^ 2 ≤ (∏ τ, X.c τ * X.maj y τ (Data.emb τ.1 v)) *
      ((∏ τ : X.Ψ, ‖τ.1 (X.den : E)‖ ^ 2) * ∏ τ, X.c τ * X.maj y τ (Data.emb τ.1 ξ)) := by
  have h1 := QuadraticCoefficientForms.one_le_prod_norm X _ (X.Λ_int v hv ξ hξ) (mul_ne_zero (den_ne_zero X) h)
  have h2 : 0 ≤ ∏ τ, X.c τ ^ 2 := Finset.prod_nonneg fun τ _ => sq_nonneg _
  refine (le_mul_of_one_le_right h2 h1).trans ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun τ _ => by positivity) fun τ _ => ?_
  rw [map_mul, norm_mul, mul_pow, emb_herm]
  have := mul_le_mul_of_nonneg_left (hcs τ (Data.emb τ.1 v) (Data.emb τ.1 ξ))
    (show 0 ≤ X.c τ ^ 2 * ‖τ.1 (X.den : E)‖ ^ 2 by positivity)
  nlinarith
end GlobalTheory.CuspFrom.OrbitThick
