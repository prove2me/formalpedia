-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__corankOneBound_le_763c57698496
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:00:48.142129+00:00
-- url     : https://prove2.me/submissions/aa571b3a-a428-468e-8acc-eb951a4b460a

import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_ce.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneE
import Theorems.hex_45.hex_bb.Thm_P2M_Formalism_MainNotions_BridgeLemma__corank_one_numeric_ineq_e7f6e4e9a32b
import Theorems.hex_5c.hex_ea.Thm_P2M_Formalism_MainNotions_BridgeLemma__weightRatio_le_4983c3fb3000
import Theorems.hex_3d.hex_d9.Thm_Formalism_MainNotions_BridgeLemma_d_log_b
import Theorems.hex_0c.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_d_m_eq
import Theorems.hex_18.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_d_one_le_L
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e0.hex_b6.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_f_pos_d5b4e3e348a0
import Theorems.hex_da.hex_cb.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_m_cast_b6714ea5d572
import Theorems.hex_bd.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rDD_nonneg_e898063cccae
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__two_le_gg_of_count_hypotheses_42c126c4a580
import Theorems.hex_fd.hex_4b.Thm_P2M_Formalism_MainNotions_BridgeLemma__weightRatio_nonneg_8efc597ba692


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm C : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A) (hc : 0 ≤ c) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (h1 : 4 * Real.sqrt A ≤ C) (h2 : 2 * Real.sqrt (2 * C0) * c ≤ C) (h3 : large₂.CGam + C2 ≤ C)
    (hexp : 1 + 12 * (D.R.f : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2 + pairCountExponentShift D c Ch *
        (2 * (2 * (c * (D.R.rS : ℝ) ^ 2)) + 2 * (c * (D.R.rS : ℝ) ^ 2) + 6 * ((D.R.rS : ℝ) + 1) ^ 2) ≤
      C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * D.R.f * (C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3)) :
    corankOneBound D large₂ u u' c C2 Ch δ C0 ≤ oneB D large₂ C * rDD D u' := by
  have hb2 := d_two_le_b D large₂
  have hb0 : 0 < large₂.sc.b := by linarith
  have hg : 0 ≤ gg D := by linarith [two_le_gg_of_count_hypotheses hH.1]
  have hΓ : 0 < GamS D large₂ := by unfold GamS; exact Real.exp_pos _
  have hL : 0 ≤ large₂.sc.L := by linarith [d_one_le_L D large₂]
  have hm : (D.R.m : ℝ) = ((2 * D.R.rS + 2 : ℕ) : ℝ) := by rw [d_m_eq D]
  have hm1 : (1 : ℝ) ≤ D.R.m := by rw [rows_m_cast]; have : (0 : ℝ) ≤ D.R.rS := by positivity
                                   linarith
  have hΓE : GamS D large₂ * logHeightExp D large₂ C2 ≤
      Real.exp (C * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 6 * D.R.f * Real.log large₂.sc.b) := by
    unfold GamS logHeightExp
    rw [← Real.exp_add, d_log_b, ← hm]
    apply Real.exp_le_exp.2
    have hfL : 0 ≤ (D.R.f : ℝ) * large₂.sc.L := by positivity
    have h56 : (D.R.m : ℝ) ^ 5 ≤ (D.R.m : ℝ) ^ 6 := pow_le_pow_right₀ hm1 (by norm_num)
    have hG := large₂.CGam_pos
    have a1 : large₂.CGam * (D.R.m : ℝ) ^ 5 + C2 * (D.R.m : ℝ) ^ 6 ≤ C * (D.R.m : ℝ) ^ 6 := by
      have : large₂.CGam * (D.R.m : ℝ) ^ 5 ≤ large₂.CGam * (D.R.m : ℝ) ^ 6 := mul_le_mul_of_nonneg_left h56 hG.le
      have h6 : 0 ≤ (D.R.m : ℝ) ^ 6 := by positivity
      nlinarith
    calc large₂.CGam * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L + C2 * (D.R.m : ℝ) ^ 6 * D.R.f * large₂.sc.L
        = (large₂.CGam * (D.R.m : ℝ) ^ 5 + C2 * (D.R.m : ℝ) ^ 6) * ((D.R.f : ℝ) * large₂.sc.L) := by ring
      _ ≤ (C * (D.R.m : ℝ) ^ 6) * ((D.R.f : ℝ) * large₂.sc.L) := mul_le_mul_of_nonneg_right a1 hfL
      _ = _ := by ring
  have key := corank_one_numeric_ineq (f := D.R.f) (r := D.R.rS) (k := D.R.k) (pe := pairCountExponentShift D c Ch) (cr := c * (D.R.rS : ℝ) ^ 2)
    (rD := rDD D u') hb2 (rows_f_pos D) hc hδ0 hδ hH.1.2.2 hΓ.le (by unfold logHeightExp; exact (Real.exp_pos _).le)
    (rows_rDD_nonneg D u') (weightRatio_nonneg D hg u u') (weightRatio_le hH h1) h2 hΓE hexp
  rw [Real.rpow_mul hb0.le] at key
  unfold corankOneBound labelPairConstant smallTermBound rows_Phi rows_P oneB LatticeSumBounds.bigH
  exact key
end Formalism.MainNotions.BridgeLemma₂
