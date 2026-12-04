-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRateSplit.rho_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:54:01.500692+00:00
-- url     : https://prove2.me/submissions/a7a52a8c-f284-4267-8c2a-fede6b0e28fa

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
import Theorems.hex_a7.hex_42.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_rho_fac
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.GermRateSplit
theorem _root_.solution (TT ε0 dH0 MK mK : ℝ) (hTT : 0 < TT) (hε0 : 0 < ε0) (hdH0 : 0 ≤ dH0) (hmK : 0 < mK)
    (k N m : ℕ) (l1 x y c : ℂ) (hl1 : l1 ≠ 0) (hx : x ≠ 0) (hy0 : y ≠ 0) (hc0 : c ≠ 0) (hyM : ‖y‖ ≤ MK)
    (hym : mK ≤ ‖y‖) (hnc : Complex.normSq c = ‖x‖ ^ (2 * (m + 1)) * ‖y‖ ^ 2)
    (hA : ε0 ≤ dH0 * ‖l1 * x⁻¹‖ ^ (2 * (m + 1)) * (Complex.normSq c - TT)) :
    |√((Complex.normSq c - TT) ^ k) / ‖c‖ ^ k * √((Complex.normSq c / (Complex.normSq c - TT)) ^ N)| ≤
        √(((ε0 / (max dH0 1 * ‖l1‖ ^ (2 * (m + 1)) * (max MK 1) ^ 2))⁻¹) ^ N) ∧
      |√((Complex.normSq c - TT) ^ k) / ‖c‖ ^ k * √((Complex.normSq c / (Complex.normSq c - TT)) ^ N) - 1| ≤
        ((k : ℝ) + N * ((ε0 / (max dH0 1 * ‖l1‖ ^ (2 * (m + 1)) * (max MK 1) ^ 2))⁻¹) ^ N) *
          (TT / mK ^ 2) * ‖x‖⁻¹ ^ (2 * (m + 1)) := by
  set n := 2 * (m + 1) with hn
  set δ := ε0 / (max dH0 1 * ‖l1‖ ^ n * (max MK 1) ^ 2) with hδ
  set GG := Complex.normSq c - TT with hGG
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hl1pos : 0 < ‖l1‖ := norm_pos_iff.2 hl1
  have hncpos : 0 < Complex.normSq c := by rw [hnc]; positivity
  have hnt : ‖l1 * x⁻¹‖ ^ n = ‖l1‖ ^ n * (‖x‖ ^ n)⁻¹ := by
    rw [norm_mul, norm_inv, mul_pow, inv_pow]
  rw [hnt] at hA
  have hGGpos : 0 < GG := by
    by_contra hle
    have : dH0 * (‖l1‖ ^ n * (‖x‖ ^ n)⁻¹) * GG ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hle)
    linarith
  set u := GG / Complex.normSq c with hu
  have hu0 : 0 ≤ u := div_nonneg hGGpos.le hncpos.le
  have huy : u * ‖y‖ ^ 2 = GG * (‖x‖ ^ n)⁻¹ := by
    rw [hu, hnc]; field_simp
  have hu1 : δ ≤ u := by
    have hden : 0 < max dH0 1 * ‖l1‖ ^ n * (max MK 1) ^ 2 := by positivity
    rw [hδ, div_le_iff₀ hden]
    have hyM' : ‖y‖ ^ 2 ≤ (max MK 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hyM.trans (le_max_left _ _)) 2
    calc ε0 ≤ dH0 * (‖l1‖ ^ n * (‖x‖ ^ n)⁻¹) * GG := hA
      _ = dH0 * ‖l1‖ ^ n * (u * ‖y‖ ^ 2) := by rw [huy]; ring
      _ ≤ max dH0 1 * ‖l1‖ ^ n * (u * (max MK 1) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_left hyM' hu0) (by positivity) (by positivity)
      _ = u * (max dH0 1 * ‖l1‖ ^ n * (max MK 1) ^ 2) := by ring
  have hu2 : u ≤ 1 := by
    rw [hu, div_le_one hncpos, hGG]; linarith
  have h1u : 1 - u ≤ TT / mK ^ 2 * (‖x‖ ^ n)⁻¹ := by
    have e : 1 - u = TT / Complex.normSq c := by
      rw [hu, hGG]; field_simp; ring
    rw [e, hnc]
    have hmy : mK ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hmK.le hym 2
    calc TT / (‖x‖ ^ n * ‖y‖ ^ 2) ≤ TT / (‖x‖ ^ n * mK ^ 2) :=
          div_le_div_of_nonneg_left hTT.le (by positivity) (mul_le_mul_of_nonneg_left hmy (by positivity))
      _ = TT / mK ^ 2 * (‖x‖ ^ n)⁻¹ := by field_simp
  have hρu : √(GG ^ k) / ‖c‖ ^ k * √((Complex.normSq c / GG) ^ N) = √(u ^ k) * √((u⁻¹) ^ N) := by
    have hinv : Complex.normSq c / GG = u⁻¹ := by rw [hu, inv_div]
    rw [hinv]
    congr 1
    have hcn : ‖c‖ ^ 2 = Complex.normSq c := (Complex.normSq_eq_norm_sq c).symm
    have hGu : GG = u * ‖c‖ ^ 2 := by rw [hcn, hu, div_mul_cancel₀ _ hncpos.ne']
    rw [hGu, mul_pow, Real.sqrt_mul (pow_nonneg hu0 _), ← pow_mul, mul_comm 2, pow_mul,
      Real.sqrt_sq (pow_nonneg (norm_nonneg _) _)]
    have : ‖c‖ ^ k ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hc0)
    field_simp
  have hδpos : 0 < δ := by rw [hδ]; positivity
  obtain ⟨hb1, hb2⟩ := rho_fac δ hδpos k N u hu1 hu2
  rw [hρu]
  refine ⟨hb1, hb2.trans ?_⟩
  rw [mul_assoc, inv_pow ‖x‖ n]
  exact mul_le_mul_of_nonneg_left h1u (by positivity)
end Formalism.FourierDecayAlt.P.GermRateSplit
