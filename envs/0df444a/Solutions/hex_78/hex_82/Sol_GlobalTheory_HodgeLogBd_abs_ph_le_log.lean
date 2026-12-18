-- Prove2me | solution 1 for GlobalTheory.HodgeLogBd.abs_ph_le_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:33:19.221021+00:00
-- url     : https://prove2.me/submissions/fb163ff0-067c-4ca0-89bf-67e356c87823

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Theorems.hex_2a.hex_b7.Thm_GlobalTheory_HodgeLogBd_abs_lnRatio_le
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_5f.hex_4a.Thm_GlobalTheory_HodgeDomain_BdData_r_eq
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_d7.Thm_GlobalTheory_Mean4O_Setup_CoreWith_h0_eq
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_Mean4O_Setup_CoreWith_hm_eq
import Theorems.hex_b3.hex_37.Thm_GlobalTheory_Mean4O_Setup_CoreWith_r_eq
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_f1.hex_c1.Thm_GlobalTheory_ShFam_IsBdOf_r_eq
import Theorems.hex_df.hex_b6.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_exists_isMuExp
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_ShFam_exp_le_rFlag
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.GradedNorm GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.HodgeLogBd
open GlobalTheory.Mean4O
namespace GlobalTheory.HodgeLogBd
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c, ∃ C : ℝ, ∀ u σ x, x ∉ (T.M c).Z σ →
    |(T.F c).ph u σ x| ≤ C * ‖u‖ * Real.log ((T.M c).r σ x) := by
  intro _ _ D O hO _ A T H h c
  obtain ⟨xa, P, hc⟩ := hO
  have an := h.an c
  obtain ⟨C₀, hC⟩ := xa.exists_isMuExp
  refine ⟨(∑ y : DV.Rt D.what₂.Tau O.N, (∑ z : Pad.Letter O.S.Dw, |(O.ex y z : ℝ)|) / 2) * C₀, fun u σ z hz => ?_⟩
  have hz' := (an.Z σ z).not.1 hz
  rw [an.ph u σ z hz, an.r σ z hz]
  generalize (h.man c).pt σ z = p at hz' ⊢
  have hr : 0 ≤ Real.log (O.met.r c ((h.man c).ε σ) p) :=
    Real.log_nonneg ((Real.add_one_le_exp 1).trans' (by norm_num) |>.trans (hc.r_eq ▸ exp_le_rFlag))
  have hL : ∀ y : DV.Rt D.what₂.Tau O.N, |lnRatio (O.met.hm c none ((h.man c).ε σ) (O.ex y)) (O.met.h0 c ((h.man c).ε σ) (O.ex y)) p| ≤
      (∑ z : Pad.Letter O.S.Dw, |(O.ex y z : ℝ)|) / 2 * (C₀ * Real.log (O.met.r c ((h.man c).ε σ) p)) := fun y => by
    rw [hc.hm_eq, hc.h0_eq, hc.r_eq]
    exact abs_lnRatio_le xa O.Φ hC c ((h.man c).ε σ) (O.ex y) p hz'
  have hu : ∀ y : DV.Rt D.what₂.Tau O.N, |u y.1 y.2| ≤ ‖u‖ := fun y => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (u y.1) y.2).trans (norm_le_pi_norm u y.1)
  have hK : ∀ y : DV.Rt D.what₂.Tau O.N, 0 ≤ (∑ z : Pad.Letter O.S.Dw, |(O.ex y z : ℝ)|) / 2 * (C₀ * Real.log (O.met.r c ((h.man c).ε σ) p)) :=
    fun y => mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_two) (mul_nonneg hC.1 hr)
  unfold Setup.chg
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y : DV.Rt D.what₂.Tau O.N, |u y.1 y.2 * lnRatio (O.met.hm c none ((h.man c).ε σ) (O.ex y)) (O.met.h0 c ((h.man c).ε σ) (O.ex y)) p|
      ≤ ∑ y : DV.Rt D.what₂.Tau O.N, ‖u‖ * ((∑ z : Pad.Letter O.S.Dw, |(O.ex y z : ℝ)|) / 2 * (C₀ * Real.log (O.met.r c ((h.man c).ε σ) p))) :=
        Finset.sum_le_sum fun y _ => by
          rw [abs_mul]
          exact mul_le_mul (hu y) (hL y) (abs_nonneg _) (norm_nonneg _)
    _ = (∑ y : DV.Rt D.what₂.Tau O.N, (∑ z : Pad.Letter O.S.Dw, |(O.ex y z : ℝ)|) / 2) * C₀ * ‖u‖ *
          Real.log (O.met.r c ((h.man c).ε σ) p) := by
        rw [← Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
end GlobalTheory.HodgeLogBd
