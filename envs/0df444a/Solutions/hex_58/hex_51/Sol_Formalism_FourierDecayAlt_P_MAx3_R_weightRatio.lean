-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.weightRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:45:58.088242+00:00
-- url     : https://prove2.me/submissions/c23615cc-3169-4c22-bb73-abf98e847546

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
import Theorems.hex_47.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_R_xs_real
import Theorems.hex_42.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qw_real
import Theorems.hex_7c.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_bounds
import Theorems.hex_56.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_R_psR_bounds
import Theorems.hex_73.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx3_R_prodRatio
import Theorems.hex_a5.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_pow_le_exp
import Theorems.hex_c7.hex_35.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_pts
import Theorems.hex_b2.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_mem
import Theorems.hex_f8.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_length
import Theorems.hex_10.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_tl_real
import Theorems.hex_af.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx3_R_onBoxes_mem
import Theorems.hex_9e.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_R_coordinate_real
import Theorems.hex_63.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qC_real
import Theorems.hex_9c.hex_e2.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_true
import Theorems.hex_f3.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx3_R_dw_false
import Theorems.hex_82.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sx_abs
import Theorems.hex_bc.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qp_split
import Theorems.hex_7e.hex_e6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qp_abs
import Theorems.hex_30.hex_d0.Thm_Formalism_FourierDecayAlt_P_MAx3_R_real_false
import Theorems.hex_8a.hex_83.Thm_Formalism_FourierDecayAlt_P_MAx3_R_real_true
import Theorems.hex_6d.hex_9e.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ofReal_add_one
import Theorems.hex_cd.hex_a4.Thm_Formalism_FourierDecayAlt_P_LEx2_onBoxes_mem
import Theorems.hex_60.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_coordinate_real
import Theorems.hex_e0.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_qC_real
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_85.hex_92.Thm_Formalism_FourierDecayAlt_P_Mx8_coordinate_real
import Theorems.hex_35.hex_8b.Thm_Formalism_FourierDecayAlt_P_Mx8_qC_real
import Theorems.hex_4b.hex_6c.Thm_Formalism_FourierDecayAlt_P_boxes_fit
import Theorems.hex_12.hex_f1.Thm_Formalism_FourierDecayAlt_P_cPos_true
import Theorems.hex_19.hex_0d.Thm_Formalism_FourierDecayAlt_P_c_pos_truncated
import Theorems.hex_aa.hex_91.Thm_Formalism_FourierDecayAlt_P_interlacing_sign
import Theorems.hex_d2.hex_a7.Thm_Formalism_FourierDecayAlt_P_q_positive_interlacing
import Theorems.hex_d4.hex_ca.Thm_Formalism_FourierDecayAlt_P_q_positive_shift
import Theorems.hex_2b.hex_8f.Thm_Formalism_FourierDecayAlt_P_types_interlace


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution : WeightRatioQ := by
  refine ⟨Real.exp 12, (Real.exp_pos _).le, ?_⟩
  intro P l L j lam α β Lb c Ntot hH w hw hl Y s hY hYs (ω : Qp P.r P.TT) (k : Iota P (w.length + 1))
  obtain ⟨b, i⟩ := k
  obtain ⟨⟨hOK, hl1, hlk, _, hu, hu', hαβ, hcut⟩, _, _, _, _, hNL, hL2, hn, h6⟩ := hH
  have hBF := Formalism.FourierDecayAlt.P.boxes_fit (sysQ P l L j lam α β Lb c Ntot) hL2 h6
  have hYb : Y ∈ (sysQ P l L j lam α β Lb c Ntot).box w.length := hY
  have hYsb : Y + s ∈ (sysQ P l L j lam α β Lb c Ntot).box w.length := hYs
  have hY' : α + (β - α) / 3 + 2 * (w.length : ℝ) * Lb ≤ Y ∧ Y ≤ α + (β - α) / 3 + 2 * (w.length : ℝ) * Lb + Lb := hY
  have hYs' : α + (β - α) / 3 + 2 * (w.length : ℝ) * Lb ≤ Y + s ∧
      Y + s ≤ α + (β - α) / 3 + 2 * (w.length : ℝ) * Lb + Lb := hYs
  have hYm : α + (β - α) / 3 ≤ Y ∧ Y ≤ β - (β - α) / 3 := hBF.1 w.length hl hYb
  have hYsm : α + (β - α) / 3 ≤ Y + s ∧ Y + s ≤ β - (β - α) / 3 := hBF.1 w.length hl hYsb
  have hsL : |s| ≤ Lb := by rw [abs_le]; constructor <;> linarith [hY'.1, hY'.2, hYs'.1, hYs'.2]
  have hsL' : |-s| ≤ Lb := by rw [abs_neg]; exact hsL
  have hYI : Y ∈ Set.Icc α β := ⟨by linarith [hYm.1], by linarith [hYm.2]⟩
  have hYsI : Y + s ∈ Set.Icc α β := ⟨by linarith [hYsm.1], by linarith [hYsm.2]⟩
  have hfar : ∀ p ∈ w, Lb ≤ Y - p ∧ Lb ≤ Y + s - p := fun p hp => by
    obtain ⟨a, ha, hpa⟩ := onBoxes_mem _ w hw p hp
    exact ⟨hBF.2.1 a w.length ha p hpa Y hYb, hBF.2.1 a w.length ha p hpa (Y + s) hYsb⟩
  have htl : ∀ Z : ℝ, (∀ p ∈ w, Lb ≤ Z - p) → ∀ a ∈ tl w, Lb ≤ Z - a.pt.re := fun Z hZ a ha => by
    obtain ⟨p, hp, e⟩ := tl_mem w ha
    rw [e, Complex.ofReal_re]; exact hZ p hp
  have hNLb : ((tl w).length : ℝ) ≤ Lb := by
    rw [tl_length]
    have : (w.length : ℝ) + 1 ≤ Ntot := by exact_mod_cast hl
    linarith
  have hL2' : (2 : ℝ) ≤ Lb := hL2.le
  have hLpos : (0 : ℝ) < Lb := by linarith
  have hph : ∀ (e : Wd.Ix (Fin (w.length + 1))) (Z : ℝ), (∀ p ∈ w, Lb ≤ Z - p) →
      1 ≤ phR (tl w) e Z ∧ phR (tl w) e Z ≤ Real.exp 2 := fun e Z hZ => by
    obtain ⟨h1, h2⟩ := phR_bounds Lb hL2' (tl w) e Z (htl Z hZ)
    exact ⟨h1, h2.trans (pow_le_exp 2 _ Lb hLpos (by norm_num) hNLb)⟩
  have hps : ∀ Z : ℝ, (∀ p ∈ w, Lb ≤ Z - p) → 1 ≤ psR (tl w) Z ∧ psR (tl w) Z ≤ Real.exp 1 := fun Z hZ => by
    obtain ⟨h1, h2⟩ := psR_bounds Lb hL2' (tl w) Z (htl Z hZ)
    exact ⟨h1, h2.trans (pow_le_exp 1 _ Lb hLpos (by norm_num) hNLb)⟩
  have hY1 : ∀ p ∈ w, Lb ≤ Y - p := fun p hp => (hfar p hp).1
  have hYs1 : ∀ p ∈ w, Lb ≤ Y + s - p := fun p hp => (hfar p hp).2
  have hY1' : ∀ p ∈ w, Lb ≤ Y + 1 - p := fun p hp => by linarith [(hfar p hp).1]
  have hYs1' : ∀ p ∈ w, Lb ≤ Y + s + 1 - p := fun p hp => by linarith [(hfar p hp).2]

  set π := (ixOf P w.length i).2 with hπdef
  have hπ := Formalism.FourierDecayAlt.P.types_interlace P hOK π
  have hsx : ∀ Z ∈ Set.Icc α β, 0 < sx P l π Z ∧ 0 < sx P l π (Z + 1) := fun Z hZ => by
    have h0 := Formalism.FourierDecayAlt.P.interlacing_sign P.k P.u P.u' (M.rho P π) l Z hl1 hlk hπ (hcut Z hZ) 0 (by simp)
    have h1 := Formalism.FourierDecayAlt.P.interlacing_sign P.k P.u P.u' (M.rho P π) l Z hl1 hlk hπ (hcut Z hZ) 1 (by simp)
    rw [add_zero] at h0
    exact ⟨h0, h1⟩
  have hT : 0 < P.T * P.T' := mul_pos hOK.T_pos hOK.T'_pos
  have hqp : ∀ Z ∈ Set.Icc α β, 0 < qp P Z := fun Z hZ =>
    Formalism.FourierDecayAlt.P.q_positive_interlacing P.k P.u P.u' (M.rho P π) l Z P.T P.T' hl1 hlk hπ (hcut Z hZ) hOK.T_pos hOK.T'_pos
  have hnn : ((P.k + 2 * P.r + 1 : ℕ) : ℝ) * Lb ≤ β - α := hn
  have hcardx : (((Finset.Icc 1 (P.k - 1)).card : ℕ) : ℝ) * Lb ≤ β - α := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hLpos.le) hnn
    rw [Nat.card_Icc]; exact_mod_cast (by omega)
  have hcardq : (((Finset.Icc 1 P.k).card : ℕ) : ℝ) * Lb ≤ β - α := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hLpos.le) hnn
    rw [Nat.card_Icc]; exact_mod_cast (by omega)

  have hrx : ∀ t ∈ Finset.Icc 1 (P.k - 1), -(M.rho P π t) ∉ Set.Ioo α β := fun t ht hin => by
    have h := (hsx _ ⟨hin.1.le, hin.2.le⟩).1
    have h0 : I.xpoly P.k (M.rho P π) (-(M.rho P π t)) = 0 := Finset.prod_eq_zero ht (by ring)
    rw [sx, h0, mul_zero] at h
    exact lt_irrefl _ h
  have hrx1 : ∀ t ∈ Finset.Icc 1 (P.k - 1), -(M.rho P π t + 1) ∉ Set.Ioo α β := fun t ht hin => by
    have h := (hsx _ ⟨hin.1.le, hin.2.le⟩).2
    have h0 : I.xpoly P.k (M.rho P π) (-(M.rho P π t + 1) + 1) = 0 := Finset.prod_eq_zero ht (by ring)
    rw [sx, h0, mul_zero] at h
    exact lt_irrefl _ h
  have hru : ∀ t ∈ Finset.Icc 1 P.k, -(1 / 2 + P.u t) ∉ Set.Ioo α β := fun t ht hin => by
    have h := hqp _ ⟨hin.1.le, hin.2.le⟩
    have h0 : ∏ i ∈ Finset.Icc 1 P.k, (-(1 / 2 + P.u t) + (1 / 2 + P.u i)) = 0 :=
      Finset.prod_eq_zero ht (by ring)
    rw [qp_split, h0, zero_mul, mul_zero] at h
    exact lt_irrefl _ h
  have hru' : ∀ t ∈ Finset.Icc 1 P.k, -(1 / 2 + P.u' t) ∉ Set.Ioo α β := fun t ht hin => by
    have h := hqp _ ⟨hin.1.le, hin.2.le⟩
    have h0 : ∏ i ∈ Finset.Icc 1 P.k, (-(1 / 2 + P.u' t) + (1 / 2 + P.u' i)) = 0 :=
      Finset.prod_eq_zero ht (by ring)
    rw [qp_split, h0, mul_zero, mul_zero] at h
    exact lt_irrefl _ h

  have hsxr : sx P l π Y ≤ Real.exp 3 * sx P l π (Y + s) := by
    rw [sx_abs P l π Y (hsx Y hYI).1, sx_abs P l π (Y + s) (hsx (Y + s) hYsI).1]
    exact prodRatio _ _ α β Lb Y s (by linarith) hrx hLpos.le hcardx hsL hYsm.1 hYsm.2
  have hsxr1 : sx P l π (Y + s + 1) ≤ Real.exp 3 * sx P l π (Y + 1) := by
    rw [sx_abs P l π _ (hsx (Y + s) hYsI).2, sx_abs P l π _ (hsx Y hYI).2]
    have h := prodRatio (Finset.Icc 1 (P.k - 1)) (fun t => M.rho P π t + 1) α β Lb (Y + s) (-s) (by linarith) hrx1
      hLpos.le hcardx hsL' (by linarith [hYm.1]) (by linarith [hYm.2])
    have e1 : ∀ Z : ℝ, I.xpoly P.k (M.rho P π) (Z + 1) = ∏ t ∈ Finset.Icc 1 (P.k - 1), (Z + (M.rho P π t + 1)) :=
      fun Z => Finset.prod_congr rfl fun t _ => by ring
    rw [e1, e1]
    convert h using 3
    ring
  have hqr : qp P Y ≤ Real.exp 6 * qp P (Y + s) := by
    rw [qp_abs P hT Y (hqp Y hYI), qp_abs P hT (Y + s) (hqp (Y + s) hYsI)]
    have h1 := prodRatio (Finset.Icc 1 P.k) (fun t => 1 / 2 + P.u t) α β Lb Y s (by linarith) hru hLpos.le hcardq
      hsL hYsm.1 hYsm.2
    have h2 := prodRatio (Finset.Icc 1 P.k) (fun t => 1 / 2 + P.u' t) α β Lb Y s (by linarith) hru' hLpos.le hcardq
      hsL hYsm.1 hYsm.2
    have he : Real.exp 6 = Real.exp 3 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
    rw [he]
    calc P.T * P.T' * (|∏ i ∈ Finset.Icc 1 P.k, (Y + (1 / 2 + P.u i))| * |∏ i ∈ Finset.Icc 1 P.k, (Y + (1 / 2 + P.u' i))|)
        ≤ P.T * P.T' * ((Real.exp 3 * |∏ i ∈ Finset.Icc 1 P.k, (Y + s + (1 / 2 + P.u i))|) *
            (Real.exp 3 * |∏ i ∈ Finset.Icc 1 P.k, (Y + s + (1 / 2 + P.u' i))|)) := by gcongr
      _ = Real.exp 3 * Real.exp 3 * (P.T * P.T' * (|∏ i ∈ Finset.Icc 1 P.k, (Y + s + (1 / 2 + P.u i))| *
            |∏ i ∈ Finset.Icc 1 P.k, (Y + s + (1 / 2 + P.u' i))|)) := by ring

  have hAdm := hBF.2.2 w hw hl.le
  have hwI : ∀ p ∈ w, p ∈ Set.Icc α β := fun p hp => hAdm.1 (true, p) (List.mem_map.2 ⟨p, hp, rfl⟩)
  have hpw : w.Pairwise fun Y Y' => 2 < |Y - Y'| := by
    have h2 := hAdm.2
    unfold LE.plus at h2
    rw [List.pairwise_map] at h2
    exact h2
  have hcutw : ∀ a ∈ tl w, a.pt.im = 0 ∧ I.OnCut P.u P.u' l a.pt.re := fun a ha => by
    obtain ⟨p, hp, e⟩ := tl_mem w ha
    rw [e]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hcut _ (hwI _ hp)⟩
  have hpwt : (tl w).Pairwise fun a a' => 2 < |a.pt.re - a'.pt.re| := by
    have h2 : ((tl w).map Letter.pt).Pairwise fun z z' : ℂ => 2 < |z.re - z'.re| := by
      rw [tl_pts, List.pairwise_map]
      exact hpw.imp fun h => by simpa using h
    rwa [List.pairwise_map] at h2
  have hcs : ∀ e, Pos (cs (M.x0 P l π) (M.qC P) (tl w) e) := fun e =>
    Formalism.FourierDecayAlt.P.c_pos_truncated Formalism.FourierDecayAlt.P.interlacing_sign Formalism.FourierDecayAlt.P.q_positive_interlacing
      Formalism.FourierDecayAlt.P.q_positive_shift Formalism.FourierDecayAlt.P.cPos_true (Fin (w.length + 1)) P.k P.u P.u'
      (M.rho P π) l P.T P.T' (tl w) hl1 hlk hπ hOK.T_pos hOK.T'_pos hcutw hpwt e
  have hcsr : ∀ e, cs (M.x0 P l π) (M.qC P) (tl w) e = (((cs (M.x0 P l π) (M.qC P) (tl w) e).re : ℝ) : ℂ) :=
    fun e => Complex.ext (by simp) (by simp [(hcs e).2])
  have hW : 0 ≤ Wq P ω ^ (w.length + 1) := pow_nonneg (MAx3.Wq_pos P (mul_pos hOK.T_pos hOK.T'_pos).le ω).le _
  cases b
  · show dwW P l (Y :: w) ω (false, i) ≤ Real.exp 12 * dwW P l ((Y + s) :: w) ω (false, i)
    rw [dw_false, dw_false]
    set e := (ixOf P (w.length + 1) (false, i)).1
    rw [ofReal_add_one, ofReal_add_one, qw_real _ _ (tl_real w), qw_real _ _ (tl_real w),
      xs_real _ _ (tl_real w), xs_real _ _ (tl_real w), coordinate_real, coordinate_real, qC_real, qC_real, hcsr e]
    have hform : ∀ (c0 a b' c' d : ℝ), ((c0 : ℂ) * ((a : ℂ) * (b' : ℂ) / ((c' : ℂ) * (d : ℂ)))).re =
        c0 * (a * b' / (c' * d)) := fun c0 a b' c' d => by
      rw [show ((c0 : ℂ) * ((a : ℂ) * (b' : ℂ) / ((c' : ℂ) * (d : ℂ)))) = ((c0 * (a * b' / (c' * d)) : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    rw [hform, hform]
    have hph1 := hph e (Y + 1) hY1'
    have hph2 := hph e (Y + s + 1) hYs1'
    have hps1 := hps Y hY1
    have hps2 := hps (Y + s) hYs1
    have hpsr : psR (tl w) Y ≤ Real.exp 1 * psR (tl w) (Y + s) :=
      calc psR (tl w) Y ≤ Real.exp 1 := hps1.2
        _ = Real.exp 1 * 1 := (mul_one _).symm
        _ ≤ Real.exp 1 * psR (tl w) (Y + s) := mul_le_mul_of_nonneg_left hps2.1 (Real.exp_pos 1).le
    have hphr : phR (tl w) e (Y + s + 1) ≤ Real.exp 2 * phR (tl w) e (Y + 1) :=
      calc phR (tl w) e (Y + s + 1) ≤ Real.exp 2 := hph2.2
        _ = Real.exp 2 * 1 := (mul_one _).symm
        _ ≤ Real.exp 2 * phR (tl w) e (Y + 1) := mul_le_mul_of_nonneg_left hph1.1 (Real.exp_pos 2).le
    exact real_false (Wq P ω ^ (w.length + 1)) (cs (M.x0 P l π) (M.qC P) (tl w) e).re (qp P Y) (qp P (Y + s))
      (psR (tl w) Y) (psR (tl w) (Y + s)) (sx P l π (Y + 1)) (sx P l π (Y + s + 1)) (phR (tl w) e (Y + 1))
      (phR (tl w) e (Y + s + 1)) hW (hcs e).1 (hqp _ hYsI).le (zero_le_one.trans hps2.1) (hsx Y hYI).2
      (hsx _ hYsI).2 (zero_lt_one.trans_le hph1.1) (zero_lt_one.trans_le hph2.1) (hqp _ hYI).le
      (zero_le_one.trans hps1.1) hqr hpsr hsxr1 hphr
  · show dwW P l (Y :: w) ω (true, i) ≤ Real.exp 12 * dwW P l ((Y + s) :: w) ω (true, i)
    rw [dw_true, dw_true]
    set e := (ixOf P (w.length + 1) (true, i)).1
    rw [xs_real _ _ (tl_real w), xs_real _ _ (tl_real w), coordinate_real, coordinate_real, hcsr e]
    have hform : ∀ (c0 a b' : ℝ), ((c0 : ℂ) * ((a : ℂ) * (b' : ℂ))).re = c0 * (a * b') := fun c0 a b' => by
      rw [show ((c0 : ℂ) * ((a : ℂ) * (b' : ℂ))) = ((c0 * (a * b') : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [hform, hform]
    have hph1 := hph e Y hY1
    have hph2 := hph e (Y + s) hYs1
    have hphr : phR (tl w) e Y ≤ Real.exp 2 * phR (tl w) e (Y + s) :=
      calc phR (tl w) e Y ≤ Real.exp 2 := hph1.2
        _ = Real.exp 2 * 1 := (mul_one _).symm
        _ ≤ Real.exp 2 * phR (tl w) e (Y + s) := mul_le_mul_of_nonneg_left hph2.1 (Real.exp_pos 2).le
    exact real_true (Wq P ω ^ (w.length + 1)) (cs (M.x0 P l π) (M.qC P) (tl w) e).re (sx P l π Y) (sx P l π (Y + s))
      (phR (tl w) e Y) (phR (tl w) e (Y + s)) hW (hcs e).1 (hsx Y hYI).1.le (hsx _ hYsI).1.le
      (zero_le_one.trans hph1.1) (zero_le_one.trans hph2.1) hsxr hphr
end Formalism.FourierDecayAlt.P.MAx3.R
