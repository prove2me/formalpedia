-- Prove2me | solution 1 for PolynomialSampling137.OneThird.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T05:27:30.501965+00:00
-- url     : https://prove2.me/submissions/256390f7-d69f-4d2d-9651-215995f1aae7

import Definitions.hex_b0.hex_b0.Def_PolynomialSampling137_OneThird_FiniteProbability
open scoped ENNReal NNReal
noncomputable section
open Finset Real
namespace Tilt85

lemma tilt {r q x : ℝ} (hr : 0 ≤ r) (hq : 0 < q) :
    r * x ≤ r * Real.log (r/q) + q * Real.exp x - r := by
  rcases hr.eq_or_lt with e|h
  · rw [← e]
    simp [mul_nonneg hq.le (Real.exp_pos x).le]
  have hl := Real.log_le_sub_one_of_pos (show 0 < q * Real.exp x / r by positivity)
  rw [Real.log_div (by positivity) h.ne',Real.log_mul hq.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hl
  have hm := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at hm
  rw [Real.log_div h.ne' hq.ne']
  linarith

open PolynomialSampling137.OneThird
lemma normMass {ι : Type*} [Fintype ι] (r : PMF ι) : ∑ x, mass r x = 1 := by
  unfold mass
  have h := r.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => r.apply_ne_top x),h,ENNReal.toReal_one]

lemma compareLaw {ι : Type*} [Fintype ι] (r : PMF ι) (q S : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hac : ∀ i, q i = 0 → mass r i = 0)
    (t v : ℝ) (hm : ∑ i, q i * Real.exp (t * S i) ≤ Real.exp v) :
    t * expectation r S ≤ (relativeEntropy (mass r) q).toReal + v := by
  have h1 : ∑ i, q i * Real.exp (t * S i - v) ≤ 1 := by
    simp_rw [Real.exp_sub,← mul_div_assoc]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.exp_pos _)).mpr hm
  have ht := sum_le_sum (s := univ) (f := fun i => mass r i * (t * S i - v))
    (g := fun i => mass r i * Real.log (mass r i / q i) +
      q i * Real.exp (t * S i - v) - mass r i) (by
      intro i _
      rcases (hq i).eq_or_lt with he|hp
      · simp [hac i he.symm, ← he]
      · exact tilt ENNReal.toReal_nonneg hp)
  have h2 : ∑ i, mass r i * Real.log (mass r i / q i) ≤
      (relativeEntropy (mass r) q).toReal := by
    rw [relativeEntropy,if_pos hac]
    rw [ENNReal.toReal_ofReal']
    refine le_trans ?_ (le_max_left _ _)
    apply sum_le_sum
    intro i _
    by_cases hi : mass r i = 0 <;> simp [hi]
  have he (i : ι) : mass r i * (t * S i - v) = t * (mass r i * S i) - mass r i * v := by ring
  simp_rw [he] at ht
  rw [sum_sub_distrib,← mul_sum,← sum_mul,sum_sub_distrib,sum_add_distrib,normMass] at ht
  unfold expectation
  linarith

open MeasureTheory ProbabilityTheory
lemma centered {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ x y, |f x - f y| ≤ a) (t : ℝ) :
    ∑ x, mass p x * Real.exp (t * (f x - expectation p f)) ≤ Real.exp (a^2 * t^2 / 8) := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  obtain ⟨x, _⟩ := p.support_nonempty
  obtain ⟨b, _, hb⟩ := univ.exists_min_image f ⟨x, mem_univ _⟩
  have hi : ∀ᵐ y ∂p.toMeasure, f y ∈ Set.Icc (f b) (f b + a) :=
    Filter.Eventually.of_forall fun y => ⟨hb y (mem_univ _), by linarith [(abs_le.mp (h y b)).2]⟩
  have he := (hasSubgaussianMGF_of_mem_Icc (measurable_of_finite f).aemeasurable hi).mgf_le t
  unfold mgf at he
  simp only [PMF.integral_eq_sum, smul_eq_mul, add_sub_cancel_left, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha] at he
  unfold expectation mass
  convert he using 2
  ring

lemma push {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β) (g : β → ℝ) :
    expectation (p.map f) g = expectation p (fun x => g (f x)) := by
  classical
  have hm (y : β) : mass (p.map f) y = ∑ x, if y = f x then mass p x else 0 := by
    rw [mass, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro x _
      by_cases h : y = f x <;> simp [h, mass]
    · intro x _
      split <;> simp [p.apply_ne_top]
  unfold expectation
  simp_rw [hm, sum_mul]
  rw [sum_comm]
  simp

lemma optimize {A C D : ℝ} (hp : 0 < C)
    (h : ∀ t : ℝ, t * A ≤ D + C * t^2) : A^2 ≤ 4 * C * D := by
  have he := h (A / (2 * C))
  field_simp at he
  nlinarith

lemma transport {n : ℕ} {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (R : PMF (∀ i, Ω i)) (M : ∀ i, PMF (Ω i))
    (a : ℝ) (ha : 0 ≤ a) (g : ∀ i, Ω i → ℝ)
    (hg : ∀ i x y, |g i x - g i y| ≤ a)
    (hac : ∀ y, productMass M y = 0 → mass R y = 0) (t : ℝ) :
    t * (∑ i, (expectation (marginal R i) (g i) - expectation (M i) (g i))) ≤
      (relativeEntropy (mass R) (productMass M)).toReal + (n * a^2 / 8) * t^2 := by
  classical
  let f := fun (i : Fin n) (x : Ω i) => g i x - expectation (M i) (g i)
  let S := fun y : ∀ i, Ω i => ∑ i, f i (y i)
  have he : expectation R S = ∑ i,
      (expectation (marginal R i) (g i) - expectation (M i) (g i)) := by
    unfold expectation S
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    change (∑ y, mass R y * f i (y i)) =
      expectation (R.map (fun y => y i)) (g i) - expectation (M i) (g i)
    rw [push]
    simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, normMass, one_mul, expectation]
  rw [← he]
  refine compareLaw R (productMass M) S
    (fun y => prod_nonneg fun _ _ => ENNReal.toReal_nonneg) hac t _ ?_
  let w := fun (i : Fin n) (x : Ω i) => mass (M i) x * Real.exp (t * f i x)
  calc
    _ = ∏ i, ∑ x, w i x := by
      rw [Fintype.prod_sum w]
      apply sum_congr rfl
      intro y _
      simp only [w,S,productMass,mul_sum,Real.exp_sum,prod_mul_distrib]
    _ ≤ ∏ _i : Fin n, Real.exp (a^2 * t^2 / 8) := by
      apply prod_le_prod
      · exact fun i _ => sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      · exact fun i _ => centered (M i) (g i) ha (hg i) t
    _ = _ := by
      rw [← Real.exp_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      ring

end Tilt85
open Tilt85 PolynomialSampling137.OneThird Finset

theorem solution (n : ℕ) (Ω : Fin n → Type*) [∀ i, Fintype (Ω i)]
    (R : PMF (∀ i, Ω i)) (M : ∀ i, PMF (Ω i))
    (a : ℝ≥0) (g : ∀ i, Ω i → ℝ)
    (hg : ∀ i x y, |g i x - g i y| ≤ (a : ℝ)) :
    ENNReal.ofReal |∑ i, (expectation (marginal R i) (g i) - expectation (M i) (g i))| ≤
      (a : ℝ≥0∞) *
        (ENNReal.ofReal ((n : ℝ) / 2) * relativeEntropy (mass R) (productMass M)) ^
          (1 / 2 : ℝ) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  by_cases hz : a = 0
  · subst a
    have hc (i : Fin n) : expectation (marginal R i) (g i) - expectation (M i) (g i) = 0 := by
      obtain ⟨b, _⟩ := (M i).support_nonempty
      have c : g i = fun _ => g i b := funext fun x => sub_eq_zero.mp
        (abs_nonpos_iff.mp (by simpa using hg i x b))
      rw [c]
      simp only [expectation, ← sum_mul, normMass, sub_self]
    simp [hc]
  have ha : 0 < (a : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
  have hN : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  by_cases hac : ∀ y, productMass M y = 0 → mass R y = 0
  · apply ENNReal.ofReal_le_of_le_toReal
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow]
    change _ ≤ (a : ℝ) * Real.sqrt _
    have he := optimize (by positivity : 0 < (n : ℝ) * (a : ℝ)^2 / 8)
      (transport R M a ha.le g hg hac)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  · rw [relativeEntropy, if_neg hac, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)),
      ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by exact_mod_cast hz)]
    exact le_top

end
