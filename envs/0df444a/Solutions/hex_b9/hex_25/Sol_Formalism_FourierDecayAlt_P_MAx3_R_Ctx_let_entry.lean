-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Ctx.let_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:40.100208+00:00
-- url     : https://prove2.me/submissions/0d050bb8-b30d-476d-a9e2-721b7d22e03b

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_47.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_Wq_pos
import Theorems.hex_7c.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_bounds
import Theorems.hex_56.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_R_psR_bounds
import Theorems.hex_a5.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_pow_le_exp
import Theorems.hex_b2.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_mem
import Theorems.hex_f8.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_length
import Theorems.hex_27.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_congr
import Theorems.hex_ef.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_congr
import Theorems.hex_66.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_pos
import Theorems.hex_07.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_relabel
import Theorems.hex_f9.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_pairwise
import Theorems.hex_d8.hex_6f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_nodup
import Theorems.hex_5d.hex_90.Thm_Formalism_FourierDecayAlt_P_MAx3_R_let_weight
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_sx_pos
import Theorems.hex_22.hex_19.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_qp_pos
import Theorems.hex_4f.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_mid_I
import Theorems.hex_4c.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_true_real
import Theorems.hex_21.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_false_real
import Theorems.hex_d1.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ixOf_castSucc
import Theorems.hex_54.hex_b0.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_R_ixOf_last__7eb02ed63035
import Theorems.hex_c8.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_agree
import Theorems.hex_7b.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx3_R_plusWord_pairwise
import Theorems.hex_cf.hex_d5.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_h_ratio
import Theorems.hex_91.hex_a9.Thm_Formalism_FourierDecayAlt_P_MAx3_R_multS_bound
import Theorems.hex_68.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx3_R_coef2
import Theorems.hex_3e.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx2_mem_wordP
import Theorems.hex_c7.hex_d3.Thm_Formalism_FourierDecayAlt_P_MAx2_plusWord_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
namespace Ctx
theorem _root_.solution (h : Ctx P l α β Lb Ntot w Y s) (q : Qp P.r P.TT) (i i' : Iota P w.length)
    (n : Fin (wordP w).length) (hPi : (ixOf P w.length i).2 = (ixOf P w.length i').2)
    (h0 : (ixOf P w.length i).1 ((wordP w).get n).intersection_update_fsHerm_neg_one = 0) (h1 : (ixOf P w.length i').1 ((wordP w).get n).intersection_update_fsHerm_neg_one = 1)
    (hrest : ∀ b, b ≠ ((wordP w).get n).intersection_update_fsHerm_neg_one → (ixOf P w.length i).1 b = (ixOf P w.length i').1 b) :
    dwW P l (Y :: w) q (true, i) *
      ‖(((Y : ℂ) - ((wordP w).get n).pt)⁻¹ - (((Y + s : ℝ) : ℂ) - ((wordP w).get n).pt)⁻¹) *
        multS ((wordP w).take n) ((wordP w).get n).pt (ixOf P w.length i').1‖ ^ 2 ≤
      dwW P l (Y :: w) q (false, i') * (Real.exp 14 / Lb ^ 2) := by
  have hTT : 0 < P.TT := mul_pos h.hOK.T_pos h.hOK.T'_pos
  have hLpos : 0 < Lb := by linarith [h.hL2]
  have hYI := h.mid_I Y h.hYm
  have hwI : ∀ p ∈ w, p ∈ Set.Icc α β := fun p hp => h.mid_I p (h.hwm p hp)
  set π := (ixOf P w.length i).2 with hπdef
  obtain ⟨pn, hpnw, hpn⟩ := MAx2.mem_wordP (List.get_mem (wordP w) n)
  set sn := ((wordP w).get n).intersection_update_fsHerm_neg_one

  set la : Letter ℂ (Fin (w.length + 1)) := ⟨((wordP w).get n).plus, Fin.castSucc sn, ((wordP w).get n).pt⟩
  have hla : la ∈ tl w := by rw [tl_relabel]; exact List.mem_map_of_mem (List.get_mem _ _)
  have hlapt : la.pt.re = pn := by show ((wordP w).get n).pt.re = pn; rw [hpn, Complex.ofReal_re]
  set e := (ixOf P (w.length + 1) (true, i)).1
  set e' := (ixOf P (w.length + 1) (true, i')).1
  have he : ∀ x, x ≠ la.intersection_update_fsHerm_neg_one → e x = e' x := by
    intro x hx
    by_cases hl : x = Fin.last w.length
    · rw [hl]
      show (ixOf P (w.length + 1) (true, i)).1 (Fin.last w.length) = (ixOf P (w.length + 1) (true, i')).1 (Fin.last w.length)
      rw [ixOf_last', ixOf_last']
    · obtain ⟨y, rfl⟩ : ∃ y : Fin w.length, x = y.castSucc := ⟨x.castPred hl, (Fin.castSucc_castPred x hl).symm⟩
      show (ixOf P (w.length + 1) (true, i)).1 y.castSucc = (ixOf P (w.length + 1) (true, i')).1 y.castSucc
      rw [ixOf_castSucc, ixOf_castSucc]
      exact hrest y fun e0 => hx (by rw [e0])
  have hea : e la.intersection_update_fsHerm_neg_one = 0 := by show (ixOf P (w.length + 1) (true, i)).1 sn.castSucc = 0; rw [ixOf_castSucc]; exact h0
  have he'a : e' la.intersection_update_fsHerm_neg_one ≠ 0 := by
    show (ixOf P (w.length + 1) (true, i')).1 sn.castSucc ≠ 0; rw [ixOf_castSucc, h1]; decide
  have hpos : ∀ b ∈ tl w, 0 < sx P l π b.pt.re ∧ 0 < sx P l π (b.pt.re + 1) ∧ 0 < qp P b.pt.re := fun b hb => by
    obtain ⟨p, hp, ep⟩ := tl_mem w hb
    rw [ep, Complex.ofReal_re]
    exact ⟨(h.sx_pos π p (hwI p hp)).1, (h.sx_pos π p (hwI p hp)).2, h.qp_pos p (hwI p hp)⟩
  have hfarY : ∀ b ∈ tl w, Lb ≤ Y - b.pt.re := fun b hb => by
    obtain ⟨p, hp, ep⟩ := tl_mem w hb; rw [ep, Complex.ofReal_re]; exact (h.hfar p hp).1
  have hlenN : ((tl w).length : ℝ) ≤ Lb := by
    rw [tl_length]
    have : (w.length : ℝ) + 1 ≤ Ntot := by exact_mod_cast h.hlen
    linarith [h.hNL]
  have hH := h.h_ratio π pn Y (h.hwm pn hpnw) h.hYm
  rw [← hlapt] at hH
  have hsx := h.sx_pos π Y hYI
  have hlw := let_weight (sx P l π) (qp P) Lb Y (Real.exp 4) h.hL2 (tl w) la e e' he hea he'a (tl_nodup w) hla hpos
    (tl_pairwise w Lb h.hord) hfarY hlenN hsx.1 hsx.2 (h.qp_pos Y hYI) hH (Real.exp_pos 4).le

  have hcs : csR (sx P l π) (qp P) (tl w) e' = csR (sx P l π) (qp P) (tl w) (ixOf P (w.length + 1) (false, i')).1 :=
    csR_congr _ _ (tl w) _ _ (tl_agree P w i' true false)
  have hph : phR (tl w) e' (Y + 1) = phR (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1) :=
    phR_congr (tl w) _ _ (tl_agree P w i' true false) _
  rw [dw_true_real, dw_false_real, ← hPi]

  have hc : ‖(((Y : ℂ) - ((wordP w).get n).pt)⁻¹ - (((Y + s : ℝ) : ℂ) - ((wordP w).get n).pt)⁻¹)‖ ^ 2 ≤ 1 / Lb ^ 2 := by
    rw [hpn]; exact coef2 Y s pn Lb hLpos h.hsL (h.hfar pn hpnw).1 (h.hfar pn hpnw).2
  have hm : ‖multS ((wordP w).take n) ((wordP w).get n).pt (ixOf P w.length i').1‖ ^ 2 ≤ Real.exp 2 := by
    have hord := plusWord_pairwise w Lb h.hord
    have hb : ∀ b ∈ (wordP w).take n, b.pt.im = 0 ∧ Lb ≤ b.pt.re - ((wordP w).get n).pt.re := by
      intro b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.1 hb
      have hk1 : k < n := lt_of_lt_of_le hk (min_le_left _ _)
      have hk2 : k < (wordP w).length := lt_of_lt_of_le hk (min_le_right _ _)
      constructor
      · obtain ⟨p, _, ep⟩ := MAx2.mem_wordP (List.getElem_mem (l := wordP w) hk2)
        rw [ep]; simp
      · have := List.pairwise_iff_getElem.1 hord k n hk2 n.isLt hk1
        simpa using this
    have := multS_bound Lb hLpos ((wordP w).get n).pt (by rw [hpn]; simp) (ixOf P w.length i').1
      ((wordP w).take n) hb
    have hlen : (((wordP w).take n).length : ℝ) ≤ Lb := by
      have h1 : (((wordP w).take n).length : ℝ) ≤ w.length := by
        have hwl : (wordP w).length = w.length := by
          have := congrArg List.length (MAx2.plusWord_points w); simpa using this
        have : ((wordP w).take n).length ≤ w.length := by
          rw [List.length_take]; exact (min_le_right _ _).trans hwl.le
        exact_mod_cast this
      have : (w.length : ℝ) + 1 ≤ Ntot := by exact_mod_cast h.hlen
      linarith [h.hNL]
    have e1 := pow_le_exp 1 _ Lb hLpos (by norm_num) hlen
    calc ‖multS ((wordP w).take n) ((wordP w).get n).pt (ixOf P w.length i').1‖ ^ 2
        ≤ ((1 + 1 / Lb) ^ ((wordP w).take n).length) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by positivity) e1 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [norm_mul, mul_pow]
  set W := Wq P q ^ (w.length + 1)
  have hW : 0 ≤ W := pow_nonneg (MAx3.Wq_pos P hTT.le q).le _
  have hlw' : csR (sx P l π) (qp P) (tl w) e * xsR (sx P l π) (tl w) e Y ≤
      csR (sx P l π) (qp P) (tl w) (ixOf P (w.length + 1) (false, i')).1 *
        (qwR (qp P) (tl w) Y / xsR (sx P l π) (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1)) *
        (Real.exp 8 * Real.exp 4) := by
    rw [← hcs]
    simp only [xsR, qwR]
    rw [← hph, ← mul_div_assoc]
    exact hlw
  have hσ0 : 0 ≤ csR (sx P l π) (qp P) (tl w) (ixOf P (w.length + 1) (false, i')).1 *
      (qwR (qp P) (tl w) Y / xsR (sx P l π) (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1)) := by
    have h1 := csR_pos (sx P l π) (qp P) Lb h.hL2.le (tl w) (ixOf P (w.length + 1) (false, i')).1
      (tl_pairwise w Lb h.hord) hpos
    have hps := psR_bounds Lb h.hL2.le (tl w) Y hfarY
    have hph2 := phR_bounds Lb h.hL2.le (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1)
      (fun b hb => by have := hfarY b hb; linarith)
    exact mul_nonneg h1.le (div_nonneg (mul_nonneg (h.qp_pos Y hYI).le (by linarith [hps.1]))
      (mul_nonneg hsx.2.le (by linarith [hph2.1])))
  have he12 : Real.exp 8 * Real.exp 4 * (1 / Lb ^ 2 * Real.exp 2) = Real.exp 14 / Lb ^ 2 := by
    have : Real.exp 14 = Real.exp 8 * Real.exp 4 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [this]; field_simp
  calc W * (csR (sx P l π) (qp P) (tl w) e * xsR (sx P l π) (tl w) e Y) *
        (‖(((Y : ℂ) - ((wordP w).get n).pt)⁻¹ - (((Y + s : ℝ) : ℂ) - ((wordP w).get n).pt)⁻¹)‖ ^ 2 *
          ‖multS ((wordP w).take n) ((wordP w).get n).pt (ixOf P w.length i').1‖ ^ 2)
      ≤ W * (csR (sx P l π) (qp P) (tl w) (ixOf P (w.length + 1) (false, i')).1 *
          (qwR (qp P) (tl w) Y / xsR (sx P l π) (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1)) *
          (Real.exp 8 * Real.exp 4)) * (1 / Lb ^ 2 * Real.exp 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlw' hW) (mul_le_mul hc hm (sq_nonneg _) (by positivity))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        exact mul_nonneg hW (mul_nonneg hσ0 (by positivity))
    _ = W * (csR (sx P l π) (qp P) (tl w) (ixOf P (w.length + 1) (false, i')).1 *
          (qwR (qp P) (tl w) Y / xsR (sx P l π) (tl w) (ixOf P (w.length + 1) (false, i')).1 (Y + 1))) *
          (Real.exp 14 / Lb ^ 2) := by rw [← he12]; ring
end Ctx
end Formalism.FourierDecayAlt.P.MAx3.R
