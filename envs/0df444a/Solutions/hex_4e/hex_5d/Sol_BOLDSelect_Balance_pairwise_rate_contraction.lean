-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_rate_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:18:19.811492+00:00
-- url     : https://prove2.me/submissions/a2bd008f-b63f-4b73-aa58-b88a6f5b8d22

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- Jensen for the log-MGF: `l * mean ≤ Ψ(l)`. -/
lemma ge3_jensen (F : Measure ℝ) [IsProbabilityMeasure F] (hint : Integrable id F) (p : ℝ)
    (hmean : ∫ t, t ∂F = p) (l : ℝ) :
    ((l * p : ℝ) : EReal) ≤ BellWilliams2001.ThresholdPolicy.logMGF F id l := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  have hf : Integrable (fun t : ℝ => Real.exp (l * p) * (1 + l * (t - p))) F := by
    have h1 : Integrable (fun t : ℝ => t) F := hint
    exact ((integrable_const 1).add ((h1.sub (integrable_const p)).const_mul l)).const_mul _
  have hval : ∫ t, Real.exp (l * p) * (1 + l * (t - p)) ∂F = Real.exp (l * p) := by
    have h1 : Integrable (fun t : ℝ => t) F := hint
    rw [integral_const_mul]
    have e : ∫ a, (1 + l * (a - p)) ∂F = ∫ a, ((1 - l * p) + l * a) ∂F := by
      congr 1; ext a; ring
    rw [e, integral_add (integrable_const _) (h1.const_mul l), integral_const, integral_const_mul,
      hmean]
    simp
  have hle : ENNReal.ofReal (Real.exp (l * p)) ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (l * id t)) ∂F := by
    rcases eq_top_or_lt_top (∫⁻ t, ENNReal.ofReal (Real.exp (l * id t)) ∂F) with h | h
    · rw [h]; exact le_top
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[F] fun t => Real.exp (l * id t) :=
      Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    have hI : Integrable (fun t => Real.exp (l * id t)) F :=
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 h⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn]
    apply ENNReal.ofReal_le_ofReal
    rw [← hval]
    refine integral_mono hf hI fun t => ?_
    have := Real.add_one_le_exp (l * (t - p))
    have hexp : Real.exp (l * id t) = Real.exp (l * p) * Real.exp (l * (t - p)) := by
      rw [← Real.exp_add]; simp only [id]; ring_nf
    simp only
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have := ENNReal.log_monotone hle
  rwa [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at this

lemma ge3_zero (F : Measure ℝ) [IsProbabilityMeasure F] :
    BellWilliams2001.ThresholdPolicy.logMGF F id 0 = 0 := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  simp

lemma ge3_nonneg (F : Measure ℝ) [IsProbabilityMeasure F] (u : ℝ) :
    0 ≤ BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF F id) u := by
  unfold BellWilliams2001.ThresholdPolicy.legendre
  refine le_trans ?_ (le_iSup _ (0 : ℝ))
  rw [ge3_zero]; simp

/-- Left of the mean the rate function is antitone. -/
lemma ge3_left (F : Measure ℝ) [IsProbabilityMeasure F] (hint : Integrable id F) (p : ℝ)
    (hmean : ∫ t, t ∂F = p) (u w : ℝ) (huw : u ≤ w) (hwp : w ≤ p) :
    BellWilliams2001.ThresholdPolicy.legendre (BellWilliams2001.ThresholdPolicy.logMGF F id) w ≤
      BellWilliams2001.ThresholdPolicy.legendre (BellWilliams2001.ThresholdPolicy.logMGF F id) u := by
  have h0 := ge3_nonneg F u
  unfold BellWilliams2001.ThresholdPolicy.legendre at h0 ⊢
  refine iSup_le fun l => ?_
  rcases le_or_gt l 0 with hl | hl
  · refine le_trans (EReal.sub_le_sub ?_ le_rfl)
      (le_iSup (fun l : ℝ => ((l * u : ℝ) : EReal) -
        BellWilliams2001.ThresholdPolicy.logMGF F id l) l)
    exact_mod_cast mul_le_mul_of_nonpos_left huw hl
  · refine le_trans ?_ h0
    refine (EReal.sub_le_sub le_rfl (ge3_jensen F hint p hmean l)).trans ?_
    rw [← EReal.coe_sub]
    exact_mod_cast (by nlinarith : l * w - l * p ≤ 0)

/-- Right of the mean the rate function is monotone. -/
lemma ge3_right (F : Measure ℝ) [IsProbabilityMeasure F] (hint : Integrable id F) (p : ℝ)
    (hmean : ∫ t, t ∂F = p) (u w : ℝ) (hpw : p ≤ w) (hwu : w ≤ u) :
    BellWilliams2001.ThresholdPolicy.legendre (BellWilliams2001.ThresholdPolicy.logMGF F id) w ≤
      BellWilliams2001.ThresholdPolicy.legendre (BellWilliams2001.ThresholdPolicy.logMGF F id) u := by
  have h0 := ge3_nonneg F u
  unfold BellWilliams2001.ThresholdPolicy.legendre at h0 ⊢
  refine iSup_le fun l => ?_
  rcases le_or_gt 0 l with hl | hl
  · refine le_trans (EReal.sub_le_sub ?_ le_rfl)
      (le_iSup (fun l : ℝ => ((l * u : ℝ) : EReal) -
        BellWilliams2001.ThresholdPolicy.logMGF F id l) l)
    exact_mod_cast mul_le_mul_of_nonneg_left hwu hl
  · refine le_trans ?_ h0
    refine (EReal.sub_le_sub le_rfl (ge3_jensen F hint p hmean l)).trans ?_
    rw [← EReal.coe_sub]
    exact_mod_cast (by nlinarith : l * w - l * p ≤ 0)

lemma ge3_self (F : Measure ℝ) [IsProbabilityMeasure F] (hint : Integrable id F) (p : ℝ)
    (hmean : ∫ t, t ∂F = p) :
    BellWilliams2001.ThresholdPolicy.legendre (BellWilliams2001.ThresholdPolicy.logMGF F id) p = 0 := by
  refine le_antisymm ?_ (ge3_nonneg F p)
  unfold BellWilliams2001.ThresholdPolicy.legendre
  refine iSup_le fun l => ?_
  refine (EReal.sub_le_sub le_rfl (ge3_jensen F hint p hmean l)).trans ?_
  rw [← EReal.coe_sub, sub_self]; simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x y : Fin M) (p q : ℝ)
    (hqp : q ≤ p)
    (hPx : IsProbabilityMeasure (Fam x p)) (hix : Integrable id (Fam x p))
    (hmx : ∫ t, t ∂(Fam x p) = p)
    (hPy : IsProbabilityMeasure (Fam y q)) (hiy : Integrable id (Fam y q))
    (hmy : ∫ t, t ∂(Fam y q) = q)
    (α₁ α₂ : ℝ) (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) :
    ⨅ (u : ℝ × ℝ) (_ : u.1 ≤ u.2),
        (α₁ : EReal) * rateI Fam x u.1 p + (α₂ : EReal) * rateI Fam y u.2 q =
      ⨅ u ∈ Set.Icc q p, (α₁ : EReal) * rateI Fam x u p + (α₂ : EReal) * rateI Fam y u q := by
  have ha₁ : (0 : EReal) ≤ (α₁ : EReal) := by exact_mod_cast h₁
  have ha₂ : (0 : EReal) ≤ (α₂ : EReal) := by exact_mod_cast h₂
  apply le_antisymm
  · refine le_iInf₂ fun u hu => ?_
    exact iInf₂_le (u, u) (le_refl u)
  · refine le_iInf₂ fun u hu => ?_
    set v := min (max u.1 q) p with hv
    have hvI : v ∈ Set.Icc q p := ⟨le_min (le_max_right _ _) hqp, min_le_right _ _⟩
    refine le_trans (iInf₂_le v hvI) (add_le_add (mul_le_mul_of_nonneg_left ?_ ha₁)
      (mul_le_mul_of_nonneg_left ?_ ha₂))
    · -- I_x(v; p) ≤ I_x(u.1; p)
      simp only [rateI]
      rcases le_or_gt u.1 p with h1 | h1
      · have hv' : v = max u.1 q := min_eq_left (max_le h1 hqp)
        exact ge3_left _ hix p hmx u.1 v (hv' ▸ le_max_left _ _) (min_le_right _ _)
      · have hv' : v = p := min_eq_right (le_max_of_le_left h1.le)
        rw [hv', ge3_self _ hix p hmx]
        exact ge3_nonneg _ _
    · -- I_y(v; q) ≤ I_y(u.2; q)
      simp only [rateI]
      rcases le_or_gt u.1 q with h1 | h1
      · have hv' : v = q := by
          simp only [hv, max_eq_right h1, min_eq_left hqp]
        rw [hv', ge3_self _ hiy q hmy]
        exact ge3_nonneg _ _
      · exact ge3_right _ hiy q hmy u.2 v hvI.1
          ((min_le_left _ _).trans ((max_eq_left h1.le).le.trans hu))


