-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.decay_K_finite_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:24.363068+00:00
-- url     : https://prove2.me/submissions/bd8f643b-e814-49de-a983-a8560aed4039

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_fd.hex_63.Thm_Formalism_MainNotions_BridgeCPX_sig_of_cayley
import Theorems.hex_99.hex_cc.Thm_Formalism_MainNotions_BridgeCPX_kfin_decay_UJ
import Theorems.hex_3b.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_exists_highest_weight_unit
import Theorems.hex_d3.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_one_le_hilbert_schmidt_of_mem
import Theorems.hex_32.hex_f4.Thm_Formalism_MainNotions_BridgeLemma_poly_decay_of_decay_statement
import Theorems.hex_ef.hex_20.Thm_Formalism_MainNotions_BridgeLemma_star_projection_is_orth_proj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_80.Thm_Formalism_MainNotions_gap_at_least_of_low_gap
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData Formalism.BasicNotions
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (D : D7) {c0 : ℝ} (hc0 : 0 ≤ c0) (hc8 : c0 ≤ 1 / 8)
    (ha2 : PlaceDegreeData.adm2 D) (h1 : PlaceDegreeData.DiscreteSeriesDecayBound D) (hadm : HCAdmDS) : CayleySignature.adm3 D c0 := by
  intro k r z c u v b hSet H _ _ _ σ P hP hDS x x' hx hx' ws ws' hws hws' h hlow
  obtain ⟨hk1, _, _, _, _, _, hlam, _, _, t, _, ht, _, hgapT⟩ := hSet
  have hσ : IsURepOn (UJset (CayleySignature.eps48 k r)) (fun g => σ (P⁻¹ * g * P)) := hDS.2.2.1
  have hirr : IsIrredOn (UJset (CayleySignature.eps48 k r)) (fun g => σ (P⁻¹ * g * P)) := hDS.2.2.2.1
  obtain ⟨w, hw⟩ := exists_highest_weight_unit _ _ _ hDS
  have hw0 : w ≠ 0 := by
    intro h0
    have := hw.1
    rw [h0, norm_zero] at this
    norm_num at this
  have hlowU : IsLowUnit (CayleySignature.eps48 k r) (CayleySignature.lam48 k r v b) (fun g => σ (P⁻¹ * g * P)) w := ⟨hw.1, hw.2.1⟩
  have : FiniteDimensional ℂ (lowKSub (CayleySignature.eps48 k r) (CayleySignature.lam48 k r v b) (fun g => σ (P⁻¹ * g * P))) :=
    (ha2 _ _ _ hlam H _ hDS).1.1
  have hE := star_projection_is_orth_proj (lowKSub (CayleySignature.eps48 k r) (CayleySignature.lam48 k r v b) (fun g => σ (P⁻¹ * g * P)))
  obtain ⟨hp, hq⟩ := sig_of_cayley k r _ P hP
  have hmin : min (pOf (CayleySignature.eps48 k r)) (qOf (CayleySignature.eps48 k r)) = r + 1 := by rw [hp, hq]; omega
  set T0 : ℝ := 2 * ((CayleySignature.rk48 k r + (2 * r + 2) * t : ℕ) : ℝ) ^ 3 + (t : ℝ) + 3 with hT0
  set hh : ℝ := max h T0 with hhh
  have hlow' : CayleySignature.LowGapGe hh r b := fun j hj => max_le (hlow j hj) (hgapT j hj).le
  have hgapAt := gap_at_least_of_low_gap k r v b hh hk1 hlam.1 hlow'
  have hth0 : 120 * ((2 * r + k + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ T0 := by
    set a : ℝ := ((2 * r + k + 1 : ℕ) : ℝ) with ha
    set q : ℝ := ((r + 1 : ℕ) : ℝ) with hq'
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have hq1 : 1 ≤ q := by rw [hq']; exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    have htt : a + 5 ≤ (t : ℝ) := by
      have : 2 * r + k + 1 + 5 ≤ t := ht
      rw [ha]; exact_mod_cast this
    have hM : ((CayleySignature.rk48 k r + (2 * r + 2) * t : ℕ) : ℝ) = a + 2 * q * t := by
      rw [ha, hq']; unfold CayleySignature.rk48; push_cast; ring
    have e1 : q ^ ((3 : ℝ) / 2) ≤ q ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    have e2 : 2 * q * (a + 5) ≤ a + 2 * q * t := by nlinarith
    have e3 : (2 * q * (a + 5)) ^ 3 ≤ (a + 2 * q * t) ^ 3 := pow_le_pow_left₀ (by positivity) e2 3
    have e4 : 75 * a ≤ (a + 5) ^ 3 := by nlinarith [sq_nonneg a, mul_nonneg ha0 (sq_nonneg a)]
    have e5 : q ^ 2 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
    have e6 : 120 * a * q ^ 2 ≤ 2 * (2 * q * (a + 5)) ^ 3 := by
      have : (2 * q * (a + 5)) ^ 3 = 8 * q ^ 3 * (a + 5) ^ 3 := by ring
      rw [this]
      have h7 : q ^ 2 * (75 * a) ≤ q ^ 3 * (a + 5) ^ 3 := mul_le_mul e5 e4 (by positivity) (by positivity)
      nlinarith [mul_nonneg ha0 (sq_nonneg q)]
    rw [hT0, hM]
    have h8 : 120 * a * q ^ ((3 : ℝ) / 2) ≤ 120 * a * q ^ 2 := mul_le_mul_of_nonneg_left e1 (by positivity)
    have h9 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have hth : 120 * ((2 * r + k + 1 : ℕ) : ℝ) *
      ((min (pOf (CayleySignature.eps48 k r)) (qOf (CayleySignature.eps48 k r)) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ hh := by
    rw [hmin]; exact le_trans hth0 (le_max_right _ _)
  have hh0 : 0 ≤ hh := le_trans (by positivity) hth
  have hsq : (2 : ℝ) * ((r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 2 := by push_cast; ring
  set sm : ℝ := Real.sqrt (2 * (r : ℝ) + 2) with hsm
  have hsm0 : 0 < sm := Real.sqrt_pos.2 (by positivity)
  set A : ℝ := hh / (8 * sm) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAle : c0 * h / sm ≤ A := by
    rw [hA, div_le_div_iff₀ hsm0 (by positivity)]
    have e1 : c0 * h ≤ hh / 8 := by
      have : c0 * h ≤ c0 * hh := mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e1 hsm0.le]
  have hdec : ∀ γ : UJ (CayleySignature.eps48 k r), ‖⟪w, σ (P⁻¹ * umat γ * P) w⟫_ℂ‖ ≤
      (Real.sqrt ((2 * r + k + 1 : ℕ) : ℝ) ^ A * Real.exp (A / sm)) * Real.sqrt (hs (umat γ)) ^ (-A) := by
    intro γ
    have key := poly_decay_of_decay_statement D h1 _ _ _ hlam H _ hDS _ hE hh hgapAt hth
      (by rw [hmin]; omega) w hlowU (umat γ) (umat_mem γ)
    rw [hmin, hsq] at key
    exact key
  obtain ⟨Cf, hCf⟩ := kfin_decay_UJ hσ hirr (hadm _ _ _ H _ hDS) hw0 hA0 (by positivity) hdec hx hx' ws ws' hws hws'
  refine ⟨max Cf 0, fun g hg => ?_⟩
  refine le_trans (hCf g hg) ?_
  have hs1 : 1 ≤ Real.sqrt (hs g) := Real.one_le_sqrt.2 (one_le_hilbert_schmidt_of_mem _ _ hg ⟨0, by omega⟩)
  calc Cf * Real.sqrt (hs g) ^ (-A) ≤ max Cf 0 * Real.sqrt (hs g) ^ (-A) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
    _ ≤ max Cf 0 * Real.sqrt (hs g) ^ (-(c0 * h / sm)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
end Formalism.MainNotions.BridgeCPX
