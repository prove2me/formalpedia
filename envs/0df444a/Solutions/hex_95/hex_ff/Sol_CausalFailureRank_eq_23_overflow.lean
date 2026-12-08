-- Prove2me | solution 1 for CausalFailureRank.eq_23_overflow
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T15:49:14.928776+00:00
-- url     : https://prove2.me/submissions/edf503d8-a87a-4378-a960-8d425012423c

import Definitions.hex_64.hex_27.Def_CausalFailureRank_tapeLaw
import Definitions.hex_4e.hex_13.Def_CausalFailureRank_J
import Definitions.hex_35.hex_10.Def_CausalFailureRank_Qanalytic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Probability.ProbabilityMassFunction.Basic

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeOverflowPK
variable {N q : ℕ}

theorem sprt_unstopped_at_prefix (I : Instance N q) (i : Fin N) (p : ℝ)
    (t : ℕ → I.α i) (n : ℕ)
    (h : (n : ℕ∞) < stopTime (sprtRule I i p) t) :
    p < min (posterior I i (tapePrefix t n)) (1 - posterior I i (tapePrefix t n)) := by
  by_contra hn
  have E : (sprtRule I i p (tapePrefix t n)).isSome = true := by
    simp [sprtRule,le_of_not_gt hn]
  have e := (show ∃ k, (sprtRule I i p (tapePrefix t k)).isSome from ⟨n,E⟩)
  unfold stopTime at h
  rw [dif_pos e] at h
  have hN := Nat.find_min' e E
  exact (not_lt_of_ge (by exact_mod_cast hN)) h

noncomputable def signedReview (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) : ℝ :=
  Real.log ((I.P i x y).toReal / (I.P i (!x) y).toReal)

noncomputable def signedTapeScore (I : Instance N q) (i : Fin N) (x : Bool)
    (t : ℕ → I.α i) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, signedReview I i x (t k)

noncomputable def bitPrior (I : Instance N q) (i : Fin N) (x : Bool) : ℝ :=
  if x then I.prior i else 1 - I.prior i

noncomputable def weightFor (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) : ℝ :=
  bitPrior I i x * (ys.map fun y => (I.P i x y).toReal).prod

theorem bitPrior_pos (I : Instance N q) (i : Fin N) (x : Bool) : 0 < bitPrior I i x := by
  cases x <;> simp [bitPrior,I.prior_pos,I.prior_lt_one,sub_pos]

theorem weightFor_pos (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    0 < weightFor I i x ys := by
  unfold weightFor
  apply mul_pos (bitPrior_pos I i x)
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_pos (ENNReal.toReal_pos (I.P_support i x y) ((I.P i x).apply_ne_top y)) ih

theorem posterior_wrong_is_weight (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    (if x then 1 - posterior I i ys else posterior I i ys) =
      weightFor I i (!x) ys / (weightFor I i x ys + weightFor I i (!x) ys) := by
  have h₀ := weightFor_pos I i false ys
  have h₁ := weightFor_pos I i true ys
  cases x with
  | false =>
    simp only [Bool.false_eq_true, if_false, Bool.not_false]
    rw [add_comm]
    rfl
  | true =>
    simp only [if_true,Bool.not_true]
    change 1 - weightFor I i true ys / (weightFor I i true ys + weightFor I i false ys) = _
    field_simp [show weightFor I i true ys + weightFor I i false ys ≠ 0 from (add_pos h₁ h₀).ne']
    <;> ring

theorem log_weight_ratio (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    Real.log (weightFor I i x ys / weightFor I i (!x) ys) =
      Real.log (bitPrior I i x / bitPrior I i (!x)) +
      (ys.map (signedReview I i x)).sum := by
  induction ys with
  | nil => simp [weightFor]
  | cons y ys ih =>
    have H (b : Bool) : weightFor I i b (y::ys) =
        (I.P i b y).toReal * weightFor I i b ys := by
      simp only [weightFor,List.map_cons,List.prod_cons]
      ring
    have hh (b : Bool) : 0 < (I.P i b y).toReal :=
      ENNReal.toReal_pos (I.P_support i b y) ((I.P i b).apply_ne_top y)
    rw [H x,H (!x),mul_div_mul_comm,
      Real.log_mul (div_pos (hh x) (hh (!x))).ne'
        (div_pos (weightFor_pos I i x ys) (weightFor_pos I i (!x) ys)).ne',
      ih,List.map_cons,List.sum_cons]
    unfold signedReview
    ring

theorem signedTapeScore_prefix (I : Instance N q) (i : Fin N) (x : Bool)
    (t : ℕ → I.α i) (n : ℕ) :
    ((tapePrefix t n).map (signedReview I i x)).sum = signedTapeScore I i x t n := by
  induction n with
  | zero => simp [tapePrefix,signedTapeScore]
  | succ n ih =>
    have E : tapePrefix t (n+1) = tapePrefix t n ++ [t n] := by simp [tapePrefix,List.range_succ,List.map_append]
    rw [E,List.map_append,List.sum_append,ih,signedTapeScore,signedTapeScore,Finset.sum_range_succ]
    simp

theorem prior_log_ratio_lower (I : Instance N q) (i : Fin N) (x : Bool) :
    -(Lbound I i) ≤ Real.log (bitPrior I i x / bitPrior I i (!x)) := by
  cases x
  · have h₀ := (sub_pos.mpr (I.prior_lt_one i)).ne'
    have h₁ := (I.prior_pos i).ne'
    simp only [Lbound,bitPrior,Bool.not_false,Bool.false_eq_true,if_false,if_true]
    rw [Real.log_div h₀ h₁,Real.log_div h₁ h₀]
    linarith [le_abs_self (Real.log (I.prior i) - Real.log (1-I.prior i))]
  · have h := neg_abs_le (Real.log (I.prior i / (1-I.prior i)))
    simpa [Lbound,bitPrior] using h

theorem sprt_overflow_score_bound (I : Instance N q) (i : Fin N) (x : Bool)
    (δ : ℝ) (hδ : 0 < δ) (p : ℝ) (hp : δ / CN N ≤ p) (t : ℕ → I.α i) (n : ℕ)
    (h : (n : ℕ∞) < stopTime (sprtRule I i p) t) :
    signedTapeScore I i x t n < bmax N δ + Lbound I i := by
  let ys := tapePrefix t n
  let A := weightFor I i x ys
  let B := weightFor I i (!x) ys
  have ha : 0 < A := weightFor_pos I i x ys
  have hb : 0 < B := weightFor_pos I i (!x) ys
  have hc : 0 < CN N := by unfold CN; positivity
  have H := sprt_unstopped_at_prefix I i p t n h
  have H' : p < B/(A+B) := by
    change p < weightFor I i (!x) ys / (weightFor I i x ys + weightFor I i (!x) ys)
    rw [← posterior_wrong_is_weight]
    cases x
    · exact H.trans_le (min_le_left _ _)
    · exact H.trans_le (min_le_right _ _)
  by_contra hn
  have l := le_of_not_gt hn
  have E : Real.log (A/B) =
    Real.log (bitPrior I i x / bitPrior I i (!x)) + signedTapeScore I i x t n := by
    rw [← signedTapeScore_prefix]
    exact log_weight_ratio I i x ys
  have F : Real.log (CN N / δ) ≤ Real.log (A/B) := by
    rw [E]
    linarith [prior_log_ratio_lower I i x, show bmax N δ = Real.log (CN N / δ) from rfl]
  have hlarge := (Real.log_le_log_iff (div_pos hc hδ) (div_pos ha hb)).mp F
  have hcross := (div_le_div_iff₀ hδ hb).mp hlarge
  have hsmall : B/(A+B) ≤ δ / CN N := by
    apply (div_le_div_iff₀ (add_pos ha hb) hc).mpr
    nlinarith
  exact (not_lt_of_ge (hsmall.trans hp)) H'

end NativeOverflowPK
end CausalFailureRank

end

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeOverflowPK
variable {N q : ℕ}

theorem certificate_log_bounds (i : Fin N) {δ : ℝ} (hδ : 0 < δ) :
    bmax N δ ≤ (Edelta N δ : ℝ) ∧ Real.log (2 * N / δ) ≤ (Edelta N δ : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hc : (1 : ℝ) ≤ CN N := by
    unfold CN
    have H : (1 : ℝ) ≤ 2 ^ (N+1) := one_le_pow₀ (by norm_num)
    linarith
  have hcp : 0 < CN N := zero_lt_one.trans_le hc
  have hp : (0 : ℝ) < 2 * N * CN N / δ := by positivity
  have he : 2 * N * CN N / δ ≤ (2 : ℝ) ^ Edelta N δ :=
    (Nat.find_spec (exists_two_pow (2 * N * CN N / δ))).2
  have hlog2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at H
    exact H
  have hb : Real.log (2 * N * CN N / δ) ≤ (Edelta N δ : ℝ) := by
    calc
      _ ≤ Real.log ((2 : ℝ)^Edelta N δ) := Real.log_le_log hp he
      _ = (Edelta N δ : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ (Edelta N δ : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = _ := mul_one _
  constructor
  · apply (Real.log_le_log (div_pos (lt_of_lt_of_le zero_lt_one hc) hδ) ?_).trans hb
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith
  · apply (Real.log_le_log (by positivity) ?_).trans hb
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith

theorem Mbound_nonneg (I : Instance N q) (i : Fin N) : 0 ≤ Mbound I i := by
  obtain ⟨y,hy⟩ := (I.P i false).support_nonempty
  let f (z : I.α i) := |Real.log ((I.P i true z).toReal / (I.P i false z).toReal)|
  change 0 ≤ iSup f
  exact (abs_nonneg _).trans (le_ciSup (Set.finite_range f).bddAbove y)

theorem certificate_quota_from_divergence (I : Instance N q) (δ : ℝ) (hδ : 0 < δ)
    (Mbar Lbar : Fin N → ℕ) (hM : ∀ i, Mbound I i ≤ Mbar i)
    (hL : ∀ i, Lbound I i ≤ Lbar i) (i : Fin N)
    (hlo : 0 < dLow I i) (hdiv : dLow I i ≤ dmin I i) :
    Qanalytic I δ i ≤ Qhat I δ Mbar Lbar i := by
  obtain ⟨ha,hb⟩ := certificate_log_bounds i hδ
  have hd : 0 < dmin I i := hlo.trans_le hdiv
  have hi : 0 ≤ Mbound I i := Mbound_nonneg I i
  have e : (0 : ℝ) ≤ Edelta N δ := by positivity
  unfold Qanalytic Qhat
  apply Nat.ceil_mono
  apply max_le_max
  · calc
      _ ≤ 2 * ((Edelta N δ : ℝ) + Lbar i) / dmin I i := by
        exact div_le_div_of_nonneg_right (by gcongr; exact hL i) hd.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlo hdiv
  · calc
      _ ≤ (8 * Mbound I i ^ 2 / dmin I i ^ 2) * (Edelta N δ : ℝ) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (8 * Mbound I i ^ 2 * Edelta N δ) / dmin I i ^ 2 := by ring
      _ ≤ (8 * (Mbar i : ℝ) ^ 2 * Edelta N δ) / dmin I i ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have H : Mbound I i ^ 2 ≤ (Mbar i : ℝ)^2 := pow_le_pow_left₀ hi (hM i) 2
        gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlo)
        (pow_le_pow_left₀ hlo.le hdiv 2)

end NativeOverflowPK
end CausalFailureRank

end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeOverflowPK
variable {N q : ℕ}

theorem signedReview_bound (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    |signedReview I i x y| ≤ Mbound I i := by
  let f (z : I.α i) := |Real.log ((I.P i true z).toReal / ((I.P i false z).toReal))|
  have H : f y ≤ Mbound I i := le_ciSup (Set.finite_range f).bddAbove y
  cases x
  · have h₀ := (ENNReal.toReal_pos (I.P_support i false y) ((I.P i false).apply_ne_top y)).ne'
    have h₁ := (ENNReal.toReal_pos (I.P_support i true y) ((I.P i true).apply_ne_top y)).ne'
    have E : |signedReview I i false y| = f y := by
      unfold signedReview f
      simp only [Bool.not_false]
      rw [Real.log_div h₀ h₁, Real.log_div h₁ h₀, abs_sub_comm]
    exact E.le.trans H
  · exact H

theorem D_le_reviewBound (I : Instance N q) (i : Fin N) (x : Bool) :
    D I i x ≤ Mbound I i := by
  unfold D
  calc
    _ ≤ ∑ y, ((I.P i x) y).toReal * Mbound I i := by
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (signedReview_bound I i x y))
        ENNReal.toReal_nonneg
    _ = _ := by
      rw [← Finset.sum_mul,← ENNReal.toReal_sum (fun y _ => (I.P i x).apply_ne_top y)]
      have E : (∑ y, I.P i x y) = 1 :=
        (tsum_fintype (f := fun y : I.α i => I.P i x y)).symm.trans (I.P i x).tsum_coe
      rw [E,ENNReal.toReal_one,one_mul]

theorem signedReview_negative_mean (I : Instance N q) (i : Fin N) (x : Bool) (k : ℕ) :
    (∫ t, -signedReview I i x (t k) ∂(iidLaw I i x)) = - D I i x := by
  let f := signedReview I i x
  have P := measurePreserving_eval_infinitePi (fun _ : ℕ => (I.P i x).toMeasure) k
  rw [integral_neg]
  congr 1
  unfold iidLaw
  change (∫ t : ℕ → I.α i, f (Function.eval k t) ∂_) = _
  rw [← integral_map P.measurable.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    P.map_eq,PMF.integral_eq_sum]
  rfl

theorem iid_score_lower_tail (I : Instance N q) (i : Fin N) (x : Bool) (n : ℕ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (iidLaw I i x) {t | ε ≤ (n : ℝ)*D I i x - signedTapeScore I i x t n} ≤
      ENNReal.ofReal (Real.exp (-ε^2/(2*(n : ℝ)*(Mbound I i)^2))) := by
  let μ := iidLaw I i x
  let f (t : I.α i) := - signedReview I i x t
  let X (k : ℕ) (t : ℕ → I.α i) := D I i x + f (t k)
  let c : ℝ≥0 := (‖Mbound I i - (-Mbound I i)‖₊ / 2)^2
  have hM : 0 ≤ Mbound I i := Mbound_nonneg I i
  have hc : (c : ℝ) = (Mbound I i)^2 := by
    change ((‖Mbound I i - (-Mbound I i)‖ / 2)^2 : ℝ) = _
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    ring
  have hMeas : Measurable f := measurable_of_countable f
  have hInd : iIndepFun X μ := by
    unfold X μ iidLaw
    exact iIndepFun_infinitePi (X := fun _ y => D I i x + f y)
      (fun _ => measurable_const.add hMeas)
  have hsub (k : ℕ) : HasSubgaussianMGF (X k) c μ := by
    let u : (ℕ → I.α i) → ℝ := fun t => f (t k)
    have hm : Measurable u := hMeas.comp (measurable_pi_apply k)
    have hb : ∀ᵐ t ∂μ, u t ∈ Icc (-Mbound I i) (Mbound I i) := by
      apply ae_of_all
      intro t
      have hb := abs_le.mp (signedReview_bound I i x (t k))
      exact ⟨neg_le_neg hb.2,by dsimp [u,f]; linarith [hb.1]⟩
    have H := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb
    have hm' : (∫ t, u t ∂μ) = - D I i x := signedReview_negative_mean I i x k
    rw [hm'] at H
    exact H.congr (ae_of_all _ (fun t => by dsimp [X,u] <;> ring))
  have H := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hInd
    (c := c) (n := n) (fun k _ => hsub k) hε
  rw [hc] at H
  have E : {t | ε ≤ ∑ k ∈ Finset.range n, X k t} =
      {t | ε ≤ (n : ℝ)*D I i x - signedTapeScore I i x t n} := by
    ext t
    simp [X,f,signedTapeScore,Finset.sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [E] at H
  change μ.real _ ≤ _ at H
  have H' := ENNReal.ofReal_le_ofReal H
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at H'

end NativeOverflowPK
end CausalFailureRank

end

section

open scoped BigOperators
open Set
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeOverflowPK

theorem finite_log_sum_lower {α : Type*} (S : Finset α) (a b : α → ℝ)
    (hS : S.Nonempty) (ha : ∀ i ∈ S, 0 < a i) (hb : ∀ i ∈ S, 0 < b i) :
    (∑ i ∈ S,a i) * Real.log ((∑ i ∈ S,a i) / (∑ i ∈ S,b i)) ≤
      ∑ i ∈ S, a i * Real.log (a i / b i) := by
  let A := ∑ i ∈ S,a i
  let B := ∑ i ∈ S,b i
  have hA : 0 < A := Finset.sum_pos ha hS
  have hB : 0 < B := Finset.sum_pos hb hS
  have one (i) (hi : i ∈ S) :
      a i * Real.log (A/B) + (a i - (A/B) * b i) ≤ a i * Real.log (a i / b i) := by
    have H := Real.log_le_sub_one_of_pos
      (div_pos (div_pos hA hB) (div_pos (ha i hi) (hb i hi)))
    rw [Real.log_div (div_ne_zero hA.ne' hB.ne') (div_ne_zero (ha i hi).ne' (hb i hi).ne')] at H
    have E : a i * ((A/B)/(a i/b i) - 1) = (A/B) * b i - a i := by
      field_simp [(ha i hi).ne',(hb i hi).ne',hB.ne']
      <;> ring
    have L := mul_le_mul_of_nonneg_left H (ha i hi).le
    rw [E,mul_sub] at L
    linarith
  have H := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at H
  change A * Real.log (A/B) + (A - A/B * B) ≤ _ at H
  rw [div_mul_cancel₀ _ hB.ne',sub_self,add_zero] at H
  exact H

theorem bernoulli_pinsker (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    2 * (a-b)^2 ≤ a * Real.log (a/b) + (1-a) * Real.log ((1-a)/(1-b)) := by
  let f (x : ℝ) := a * (Real.log a - Real.log x) +
    (1-a) * (Real.log (1-a) - Real.log (1-x)) - 2*(a-x)^2
  have H (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      HasDerivAt f ((x-a) * ((x*(1-x))⁻¹ - 4)) x := by
    have h₁ := (hasDerivAt_id x).log hx.ne'
    have h₂ := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
      (sub_ne_zero.mpr hx'.ne')
    have h₃ := (((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 2).const_mul 2
    have L := ((hasDerivAt_const x (Real.log a)).sub h₁).const_mul a
    have R := ((hasDerivAt_const x (Real.log (1-a))).sub h₂).const_mul (1-a)
    convert ((L.add R).sub h₃) using 1
    all_goals first | rfl | (dsimp; field_simp [hx.ne',sub_ne_zero.mpr hx'.ne'] <;> ring)
  have coef_nonneg (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      0 ≤ (x*(1-x))⁻¹ - 4 := by
    have hp : 0 < x*(1-x) := mul_pos hx (sub_pos.mpr hx')
    rw [sub_nonneg,← one_div,le_div_iff₀ hp]
    nlinarith [sq_nonneg (x - 1/2)]
  have C : f a = 0 := by simp [f]
  have F : 0 ≤ f b := by
    by_cases hab : a ≤ b
    · have hcont : ContinuousOn f (Icc a b) := fun x hx =>
        (H x (ha.trans_le hx.1) (hx.2.trans_lt hb')).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun x hx =>
        let h := interior_subset hx
        (H x (ha.trans_le h.1) (h.2.trans_lt hb')).differentiableAt.differentiableWithinAt
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff (by
        intro x hx
        have h : x ∈ Icc a b := interior_subset hx
        have hp := ha.trans_le h.1
        have hp' := h.2.trans_lt hb'
        rw [(H x hp hp').deriv]
        exact mul_nonneg (sub_nonneg.mpr h.1) (coef_nonneg x hp hp'))
      exact C ▸ hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    · have hba := le_of_lt (lt_of_not_ge hab)
      have hcont : ContinuousOn f (Icc b a) := fun x hx =>
        (H x (hb.trans_le hx.1) (hx.2.trans_lt ha')).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (interior (Icc b a)) := fun x hx =>
        let h := interior_subset hx
        (H x (hb.trans_le h.1) (h.2.trans_lt ha')).differentiableAt.differentiableWithinAt
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc b a) hcont hdiff (by
        intro x hx
        have h : x ∈ Icc b a := interior_subset hx
        have hp := hb.trans_le h.1
        have hp' := h.2.trans_lt ha'
        rw [(H x hp hp').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (coef_nonneg x hp hp'))
      exact C ▸ hanti ⟨le_rfl,hba⟩ ⟨hba,le_rfl⟩ hba
  unfold f at F
  rw [Real.log_div ha.ne' hb.ne', Real.log_div (sub_ne_zero.mpr ha'.ne') (sub_ne_zero.mpr hb'.ne')]
  linarith

end NativeOverflowPK
end CausalFailureRank

end

section

open scoped ENNReal Classical BigOperators
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeOverflowPK

theorem finite_pinsker_positive {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1) (hne : a ≠ b) :
    0 < (1/2) * ∑ i, |a i - b i| ∧
    2 * ((1/2) * ∑ i, |a i - b i|)^2 ≤ ∑ i, a i * Real.log (a i / b i) := by
  let S := Finset.univ.filter fun i => b i < a i
  let T := Finset.univ.filter fun i => ¬ b i < a i
  let A := ∑ i ∈ S, a i
  let B := ∑ i ∈ S, b i
  have E (f : α → ℝ) : (∑ i ∈ S, f i) + (∑ i ∈ T, f i) = ∑ i, f i := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α => b i < a i) f
  have P (i) : i ∈ S ↔ b i < a i := by simp [S]
  have Q (i) : i ∈ T ↔ a i ≤ b i := by simp [T,not_lt]
  have hS : S.Nonempty := by
    by_contra hn
    have H (i) : a i ≤ b i := le_of_not_gt (fun hi => hn ⟨i,(P i).mpr hi⟩)
    have hstrict : ∃ i, a i < b i := by
      by_contra h'
      exact hne (funext fun i => (H i).antisymm (le_of_not_gt fun h => h' ⟨i,h⟩))
    obtain ⟨i,hi⟩ := hstrict
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => H j) ⟨i,Finset.mem_univ _,hi⟩
    rw [ha1,hb1] at hh
    exact (lt_irrefl _ hh)
  have hT : T.Nonempty := by
    by_contra hn
    have H (i) : b i < a i := lt_of_not_ge (fun hi => hn ⟨i,(Q i).mpr hi⟩)
    obtain ⟨i,hi⟩ := hS
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (H j).le) ⟨i,Finset.mem_univ _,H i⟩
    rw [ha1,hb1] at hh
    exact (lt_irrefl _ hh)
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) hS
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) hS
  have Ea : (∑ i ∈ T, a i) = 1 - A := by have H := E a; rw [ha1] at H; simpa [A] using eq_sub_of_add_eq' H
  have Eb : (∑ i ∈ T, b i) = 1 - B := by have H := E b; rw [hb1] at H; simpa [B] using eq_sub_of_add_eq' H
  have hA' : A < 1 := by
    have H := Finset.sum_pos (fun i (_ : i ∈ T) => ha i) hT
    linarith
  have hB' : B < 1 := by
    have H := Finset.sum_pos (fun i (_ : i ∈ T) => hb i) hT
    linarith
  have Habs : (1/2) * ∑ i, |a i - b i| = A - B := by
    rw [← E (fun i => |a i - b i|)]
    have HS : (∑ i ∈ S, |a i-b i|) = A-B := by
      change _ = (∑ i ∈ S, a i)-(∑ i ∈ S, b i)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (P i |>.mp hi).le)
    have HT : (∑ i ∈ T, |a i-b i|) = A-B := by
      calc
        _ = ∑ i ∈ T, (b i - a i) := Finset.sum_congr rfl fun i hi => by
          rw [abs_of_nonpos (sub_nonpos.mpr ((Q i).mp hi)),neg_sub]
        _ = A-B := by rw [Finset.sum_sub_distrib,Ea,Eb]; ring
    rw [HS,HT]
    ring
  rw [Habs]
  constructor
  · have H := Finset.sum_pos (fun i (hi : i ∈ S) => sub_pos.mpr ((P i).mp hi)) hS
    rwa [Finset.sum_sub_distrib] at H
  · have h₁ := finite_log_sum_lower S a b hS (fun i _ => ha i) (fun i _ => hb i)
    have h₂ := finite_log_sum_lower T a b hT (fun i _ => ha i) (fun i _ => hb i)
    rw [Ea,Eb] at h₂
    change A * Real.log (A/B) ≤ _ at h₁
    exact (bernoulli_pinsker A B hA hA' hB hB').trans
      ((add_le_add h₁ h₂).trans_eq (E (fun i => a i * Real.log (a i/b i))))

theorem pmf_toReal_sum {α : Type*} [Fintype α] (p : PMF α) :
    (∑ i, (p i).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i)]
  have E : (∑ i, p i) = 1 := (tsum_fintype (f := fun i : α => p i)).symm.trans p.tsum_coe
  rw [E,ENNReal.toReal_one]

theorem dLow_pos_le_dmin {N q : ℕ} (I : Instance N q) (i : Fin N) :
    0 < dLow I i ∧ dLow I i ≤ dmin I i := by
  let a (y : I.α i) := (I.P i false y).toReal
  let b (y : I.α i) := (I.P i true y).toReal
  have ha (j) : 0 < a j := ENNReal.toReal_pos (I.P_support i false j) ((I.P i false).apply_ne_top j)
  have hb (j) : 0 < b j := ENNReal.toReal_pos (I.P_support i true j) ((I.P i true).apply_ne_top j)
  have ha' : ∑ j, a j = 1 := pmf_toReal_sum (I.P i false)
  have hb' : ∑ j, b j = 1 := pmf_toReal_sum (I.P i true)
  have e : a ≠ b := by
    intro he
    apply I.P_ne i
    ext j
    have H := congrFun he j
    change (I.P i false j).toReal = (I.P i true j).toReal at H
    rw [← ENNReal.ofReal_toReal ((I.P i false).apply_ne_top j),
      ← ENNReal.ofReal_toReal ((I.P i true).apply_ne_top j),H]
  obtain ⟨hp,hf⟩ := finite_pinsker_positive a b ha hb ha' hb' e
  have ht := (finite_pinsker_positive b a hb ha hb' ha' e.symm).2
  simp_rw [abs_sub_comm (b _) (a _)] at ht
  change 0 < 2 * ((1/2) * ∑ j, |a j - b j|)^2 ∧
    2 * ((1/2) * ∑ j, |a j - b j|)^2 ≤ min _ _
  exact ⟨mul_pos (by norm_num) (sq_pos_of_pos hp),le_min hf ht⟩

end NativeOverflowPK
end CausalFailureRank

end

section
open MeasureTheory ProbabilityTheory Set CausalFailureRank CausalFailureRank.NativeOverflowPK
open scoped ENNReal NNReal Classical
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (i : Fin N) (x : Bool) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (p : ℝ) (hp : δ / CN N ≤ p) :
    iidLaw I i x {tape | ((Qanalytic I δ i : ℕ) : ℕ∞) < stopTime (sprtRule I i p) tape} ≤
      ENNReal.ofReal (δ / (2 * N)) := by
  let d := dmin I i
  let m := Mbound I i
  let n := Qanalytic I δ i
  let b := bmax N δ + Lbound I i
  let L := Real.log (2 * N / δ)
  obtain ⟨hl,hdmin⟩ := dLow_pos_le_dmin I i
  have hd : 0 < d := hl.trans_le hdmin
  have hdD : d ≤ D I i x := by cases x; exact min_le_left _ _; exact min_le_right _ _
  have hm : 0 < m := (hd.trans_le hdD).trans_le (D_le_reviewBound I i x)
  have hnN : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hN : (0 : ℝ) < N := zero_lt_one.trans_le hnN
  have hposL : 0 < L := Real.log_pos ((lt_div_iff₀ hδ).mpr (by nlinarith))
  have H : max (2*b/d) (8*m^2 / d^2 * L) ≤ (n : ℝ) := Nat.le_ceil _
  have H₁ : b ≤ (n : ℝ)*d/2 := by
    have H := (div_le_iff₀ hd).mp ((le_max_left _ _).trans H)
    linarith
  have H₂ : L ≤ (n : ℝ)*d^2/(8*m^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H := (le_max_right _ _).trans H
    rw [div_mul_eq_mul_div] at H
    have H := (div_le_iff₀ (sq_pos_of_pos hd)).mp H
    nlinarith
  have hn : (0 : ℝ) < n := (mul_pos (div_pos (by positivity) (sq_pos_of_pos hd)) hposL).trans_le
    ((le_max_right _ _).trans H)
  let ε := (n : ℝ)*d/2
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg hn.le hd.le) (by norm_num)
  calc
    _ ≤ iidLaw I i x {t | ε ≤ (n : ℝ)*D I i x - signedTapeScore I i x t n} := by
      apply measure_mono
      intro t ht
      have hb := sprt_overflow_score_bound I i x δ hδ p hp t n ht
      have H := mul_le_mul_of_nonneg_left hdD hn.le
      change ε ≤ (n : ℝ)*D I i x - signedTapeScore I i x t n
      change _ < b at hb
      dsimp only [ε]
      linarith
    _ ≤ ENNReal.ofReal (Real.exp (-ε^2/(2*(n : ℝ)*m^2))) :=
      iid_score_lower_tail I i x n ε hε
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have E : -ε^2/(2*(n : ℝ)*m^2) = -((n : ℝ)*d^2/(8*m^2)) := by
        dsimp only [ε]
        field_simp [hn.ne',hm.ne']
        <;> ring
      rw [E]
      refine (Real.exp_le_exp.mpr (neg_le_neg H₂)).trans_eq ?_
      dsimp only [L]
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      exact inv_div _ _

end
