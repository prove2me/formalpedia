-- Prove2me | solution 1 for GlobalTheory.maj_harnack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:14:32.448483+00:00
-- url     : https://prove2.me/submissions/3c301c6d-e67a-4c54-a336-63b085d9ae3e

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_7a.hex_43.Thm_GlobalTheory_MajHarnack_rho_sq
import Theorems.hex_58.hex_a0.Thm_GlobalTheory_MajHarnack_real_bound
import Theorems.hex_56.hex_e8.Thm_GlobalTheory_MajHarnack_herm_split
import Theorems.hex_02.hex_85.Thm_GlobalTheory_MajHarnack_herm_self_re
import Theorems.hex_2d.hex_8e.Thm_GlobalTheory_MajHarnack_maj_eq
import Theorems.hex_af.hex_3d.Thm_GlobalTheory_MajHarnack_maj_split
import Theorems.hex_d0.hex_e9.Thm_P2M_GlobalTheory_MajHarnack_cs__e0c171eaf275
import Theorems.hex_fb.hex_e5.Thm_GlobalTheory_MajHarnack_neg_le
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_52.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hermC_ppos_right
import Theorems.hex_48.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_ppos_eq
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_e6.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_maj_eq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_de.hex_e6.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_real_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory
open MajHarnack
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N)
    (T : ℝ) (x : ℂ → Frame X.Ψ N), DifferentiableOn ℂ x {w | T < w.im} →
    (∀ w : ℂ, T < w.im → x w ∈ X.dom) → ∀ w w' : ℂ, T < w.im → T < w'.im →
    ∀ (τ : X.Ψ) (v : Fin N → ℂ), X.maj (x w') τ v ≤
      (2 + ‖w - w'‖ ^ 2 / ((w.im - T) * (w'.im - T))) * X.maj (x w) τ v := by
  intro E _ _ _ N X T x hd hx w w' hw hw' τ v
  have h0 := hx w hw
  have h1 := hx w' hw'
  set u := X.ppos (x w') τ v with hu
  have hba := neg_le X hd hx hw hw' τ _ u (X.ppos_eq (x w') τ v)
  have nn := MajorantConjugateTransfer.maj_nonneg X h0 τ
  have key := real_bound (s := (hermC τ.1 X.Gm u u).re)
    (p := Real.sqrt (X.maj (x w) τ (X.ppos (x w) τ v)))
    (q := Real.sqrt (X.maj (x w) τ (v - X.ppos (x w) τ v)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (norm_nonneg _) (sq_nonneg _) (mul_pos (sub_pos.mpr hw) (sub_pos.mpr hw')) (rho_sq hw hw') hba
    (by rw [Real.sq_sqrt (nn _), Real.sq_sqrt (nn _), herm_self_re X h0])
    (by
      rw [hu, ← X.hermC_ppos_right h1, ← hu, herm_split X h0]
      refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
      exact add_le_add (cs' X h0 τ _ _) (cs' X h0 τ _ _))
  rw [Real.sq_sqrt (nn _), Real.sq_sqrt (nn _), ← herm_self_re X h0, ← maj_split X h0] at key
  rw [maj_eq X h1]
  exact key
end GlobalTheory
