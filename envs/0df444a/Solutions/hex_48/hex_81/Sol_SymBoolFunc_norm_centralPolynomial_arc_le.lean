-- Prove2me | solution 1 for SymBoolFunc.norm_centralPolynomial_arc_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:49.594289+00:00
-- url     : https://prove2.me/submissions/02dbdac6-81d5-426e-83a8-a1e27bf66247

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial

section

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

/-- Pairing the data with an arbitrary polynomial test. -/
def momentPairing {n : ℕ} (H : Fin (n + 1) → K) (p : K[X]) : K :=
  ∑ k : Fin (n + 1), (-1 : K) ^ k.val * (n.choose k.val : K) *
    p.eval (k.val : K) * H k

omit [CharZero K] in
theorem momentPairing_eq_sum_moments {n : ℕ} (H : Fin (n + 1) → K) (p : K[X]) :
    momentPairing H p = ∑ j ∈ range (p.natDegree + 1), p.coeff j * moment H j := by
  classical
  simp only [momentPairing, moment, p.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [CharZero K] in
/-- Vanishing monomial moments imply vanishing against every test of degree below `r`. -/
theorem momentPairing_eq_zero {n r : ℕ} (H : Fin (n + 1) → K)
    (hm : ∀ j < r, moment H j = 0) (p : K[X]) (hp : p.degree < r) :
    momentPairing H p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [momentPairing]
  · rw [momentPairing_eq_sum_moments]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hm j (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj))
      ((natDegree_lt_iff_degree_lt hp0).mpr hp)), mul_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter Metric Set
open scoped Topology

/-- Maximum modulus after dividing out a zero of order at least `r`. -/
theorem norm_le_of_vanishing_derivatives {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℕ} (hr : ∀ j < r, iteratedDeriv j f 0 = 0) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f z‖ ≤ M * (‖z‖ / R) ^ r := by
  obtain ⟨g, hg, hfg⟩ := (hf.analyticAt 0).exists_eq_sum_add_pow_mul r
  have heq (w : ℂ) : f w = w ^ r * g w := by
    have hs : (∑ i ∈ Finset.range r,
        (w ^ i / i.factorial) • iteratedDeriv i f 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hr i (Finset.mem_range.mp hi), smul_zero]
    have hw := hfg w
    rw [hs, zero_add] at hw
    exact hw
  have hdg : Differentiable ℂ g := by
    intro w
    by_cases hw : w = 0
    · subst w
      exact hg.differentiableAt
    · have hquot : g =ᶠ[𝓝 w] fun v ↦ f v / v ^ r := by
        filter_upwards [eventually_ne_nhds hw] with v hv
        rw [heq v]
        field_simp
      exact ((hf w).div (differentiableAt_id.pow r) (pow_ne_zero _ hw)).congr_of_eventuallyEq hquot
  have hgz : ‖g z‖ ≤ M / R ^ r := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hdg.diffContOnCl (U := ball (0 : ℂ) R)
    · intro w hw
      have hwR : ‖w‖ = R := by
        simpa using frontier_ball_subset_sphere hw
      apply (le_div_iff₀ (pow_pos hR r)).mpr
      have := hM w hwR
      rwa [heq w, norm_mul, norm_pow, hwR, mul_comm] at this
    · simpa [closure_ball _ hR.ne', mem_closedBall] using hz
  rw [heq, norm_mul, norm_pow]
  calc
    ‖z‖ ^ r * ‖g z‖ ≤ ‖z‖ ^ r * (M / R ^ r) :=
      mul_le_mul_of_nonneg_left hgz (by positivity)
    _ = M * (‖z‖ / R) ^ r := by rw [div_pow]; ring

/-- The centered exponential transform, for arbitrary complex data on the weight grid. -/
noncomputable def smallTransform {n : ℕ} (H : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ ^ n * ∑ k : Fin (n + 1),
    ((-1 : ℂ) ^ k.val * (n.choose k.val : ℂ) * H k) *
      Complex.exp (((2 * k.val - n : ℂ) / (Real.sqrt n : ℂ)) * z)

theorem differentiable_smallTransform {n : ℕ} (H : Fin (n + 1) → ℂ) :
    Differentiable ℂ (smallTransform H) := by
  unfold smallTransform
  fun_prop

/-- The affine polynomial giving the normalized weight. -/
noncomputable def centeredWeight (n : ℕ) : ℂ[X] :=
  C (2 / (Real.sqrt n : ℂ)) * X - C ((n : ℂ) / (Real.sqrt n : ℂ))

theorem eval_centeredWeight (n : ℕ) (x : ℂ) :
    (centeredWeight n).eval x = (2 * x - n) / (Real.sqrt n : ℂ) := by
  simp only [centeredWeight, eval_sub, eval_mul, eval_C, eval_X]
  ring

theorem iteratedDeriv_smallTransform_zero {n : ℕ} (H : Fin (n + 1) → ℂ) (j : ℕ) :
    iteratedDeriv j (smallTransform H) 0 =
      (2 : ℂ)⁻¹ ^ n * momentPairing H (centeredWeight n ^ j) := by
  unfold smallTransform
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum (by intro k hk; fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul, mul_zero,
    Complex.exp_zero, mul_one, momentPairing, eval_pow, eval_centeredWeight]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem iteratedDeriv_smallTransform_eq_zero {n r : ℕ} (H : Fin (n + 1) → ℂ)
    (hm : ∀ j < r, moment H j = 0) {j : ℕ} (hj : j < r) :
    iteratedDeriv j (smallTransform H) 0 = 0 := by
  rw [iteratedDeriv_smallTransform_zero, momentPairing_eq_zero H hm, mul_zero]
  have hd : (centeredWeight n).natDegree ≤ 1 := by
    unfold centeredWeight
    compute_degree
  have hp : (centeredWeight n ^ j).natDegree ≤ j := by
    calc
      _ ≤ j * (centeredWeight n).natDegree := natDegree_pow_le
      _ ≤ j * 1 := Nat.mul_le_mul_left j hd
      _ = j := mul_one _
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hp.trans_lt hj))

/-- The binomial moment generating identity, in a centered normalization. -/
theorem binomial_exp_sum (n : ℕ) (t : ℝ) :
    (∑ k : Fin (n + 1), (n.choose k.val : ℝ) *
      Real.exp ((2 * k.val - n : ℝ) * t)) = (2 * Real.cosh t) ^ n := by
  calc
    _ = (Real.exp t + Real.exp (-t)) ^ n := by
      rw [add_pow, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt), mul_comm]
      congr 2
      ring
    _ = (2 * Real.cosh t) ^ n := by
      congr 1
      rw [Real.cosh_eq]
      ring

theorem norm_smallTransform_le_cosh {n : ℕ} (H : Fin (n + 1) → ℂ)
    (hH : ∀ k, ‖H k‖ ≤ 1) (z : ℂ) :
    ‖smallTransform H z‖ ≤ Real.cosh (z.re / Real.sqrt n) ^ n := by
  have hterm (k : Fin (n + 1)) :
      ‖((-1 : ℂ) ^ k.val * (n.choose k.val : ℂ) * H k) *
        Complex.exp (((2 * k.val - n : ℂ) / (Real.sqrt n : ℂ)) * z)‖ ≤
      (n.choose k.val : ℝ) * Real.exp ((2 * k.val - n : ℝ) *
        (z.re / Real.sqrt n)) := by
    have hc : (2 * k.val - n : ℂ) / (Real.sqrt n : ℂ) =
        (((2 * k.val - n : ℝ) / Real.sqrt n : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [hc, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.norm_natCast]
    have he : (2 * k.val - n : ℝ) / Real.sqrt n * z.re =
        (2 * k.val - n : ℝ) * (z.re / Real.sqrt n) := by ring
    rw [he]
    calc
      _ ≤ (n.choose k.val : ℝ) * 1 *
          Real.exp ((2 * k.val - n : ℝ) * (z.re / Real.sqrt n)) := by gcongr; exact hH k
      _ = _ := by rw [mul_one]
  calc
    ‖smallTransform H z‖ ≤ (2 : ℝ)⁻¹ ^ n *
        ∑ k : Fin (n + 1), (n.choose k.val : ℝ) *
          Real.exp ((2 * k.val - n : ℝ) * (z.re / Real.sqrt n)) := by
      unfold smallTransform
      rw [norm_mul, norm_pow, norm_inv]
      norm_num only [Complex.norm_ofNat]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
    _ = Real.cosh (z.re / Real.sqrt n) ^ n := by
      rw [binomial_exp_sum, ← mul_pow]
      congr 1
      ring

theorem norm_smallTransform_le_gaussian {n : ℕ} (hn : 0 < n)
    (H : Fin (n + 1) → ℂ) (hH : ∀ k, ‖H k‖ ≤ 1) (z : ℂ) :
    ‖smallTransform H z‖ ≤ Real.exp (z.re ^ 2 / 2) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ Real.cosh (z.re / Real.sqrt n) ^ n := norm_smallTransform_le_cosh H hH z
    _ ≤ (Real.exp ((z.re / Real.sqrt n) ^ 2 / 2)) ^ n := by
      gcongr
      exact Real.cosh_le_exp_half_sq _
    _ = Real.exp (z.re ^ 2 / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [div_pow, Real.sq_sqrt hnr.le]
      field_simp

/-- Maximum modulus on the radius `√r`, in a form using natural powers. -/
theorem norm_smallTransform_le_pow {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (H : Fin (n + 1) → ℂ) (hH : ∀ k, ‖H k‖ ≤ 1)
    (hm : ∀ j < r, moment H j = 0) {z : ℂ} (hz : ‖z‖ ≤ Real.sqrt r) :
    ‖smallTransform H z‖ ≤ Real.exp ((r : ℝ) / 2) * (‖z‖ / Real.sqrt r) ^ r := by
  apply norm_le_of_vanishing_derivatives (differentiable_smallTransform H)
    (fun j hj ↦ iteratedDeriv_smallTransform_eq_zero H hm hj)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)) _ hz
  intro w hw
  apply (norm_smallTransform_le_gaussian hn H hH w).trans
  apply Real.exp_le_exp.mpr
  have hs := Complex.re_sq_le_normSq w
  rw [Complex.normSq_eq_norm_sq, hw, Real.sq_sqrt (Nat.cast_nonneg r)] at hs
  linarith

/-- The exponentially small disk used to remove the binomial weights. -/
theorem norm_smallTransform_le_exp_neg {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (H : Fin (n + 1) → ℂ) (hH : ∀ k, ‖H k‖ ≤ 1)
    (hm : ∀ j < r, moment H j = 0) {z : ℂ}
    (hz : ‖z‖ ≤ Real.exp (-(3 / 2 : ℝ)) * Real.sqrt r) :
    ‖smallTransform H z‖ ≤ Real.exp (-(r : ℝ)) := by
  have hsr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hexp : Real.exp (-(3 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hz' : ‖z‖ ≤ Real.sqrt r := hz.trans (by nlinarith)
  calc
    _ ≤ Real.exp ((r : ℝ) / 2) * (‖z‖ / Real.sqrt r) ^ r :=
      norm_smallTransform_le_pow hn hr H hH hm hz'
    _ ≤ Real.exp ((r : ℝ) / 2) * (Real.exp (-(3 / 2 : ℝ))) ^ r := by
      gcongr
      exact (div_le_iff₀ hsr).mpr hz
    _ = Real.exp (-(r : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset

/-- The Bernoulli probability obtained by exponential tilting. -/
noncomputable def tiltProbability (t : ℝ) : ℝ := (1 + Real.tanh t) / 2

theorem cosh_mul_tiltProbability (t : ℝ) :
    Real.cosh t * tiltProbability t = Real.exp t / 2 := by
  rw [tiltProbability, Real.cosh_eq, Real.tanh_eq]
  have h : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
  field_simp
  ring

theorem cosh_mul_one_sub_tiltProbability (t : ℝ) :
    Real.cosh t * (1 - tiltProbability t) = Real.exp (-t) / 2 := by
  have := cosh_mul_tiltProbability t
  rw [mul_sub, mul_one, this, Real.cosh_eq]
  ring

/-- The equality of individual binomial weights under the tilt. -/
theorem tilted_weight {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
    Real.cosh t ^ n * tiltProbability t ^ k * (1 - tiltProbability t) ^ (n - k) =
      (2 : ℝ)⁻¹ ^ n * Real.exp ((2 * k - n : ℝ) * t) := by
  calc
    _ = (Real.cosh t * tiltProbability t) ^ k *
        (Real.cosh t * (1 - tiltProbability t)) ^ (n - k) := by
      rw [mul_pow, mul_pow]
      have hn : n = k + (n - k) := (Nat.add_sub_of_le hk).symm
      conv_lhs => arg 1; arg 1; rw [hn, pow_add]
      ring
    _ = (Real.exp t / 2) ^ k * (Real.exp (-t) / 2) ^ (n - k) := by
      rw [cosh_mul_tiltProbability, cosh_mul_one_sub_tiltProbability]
    _ = _ := by
      rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hk,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hk]
      have he : (k : ℝ) * t + ((n : ℝ) - k) * -t = (2 * k - n : ℝ) * t := by ring
      rw [he, inv_pow]
      ring

/-- The alternating Fourier transform of binomial data with probability `p`. -/
noncomputable def biasedTransform {n : ℕ} (H : Fin (n + 1) → ℂ) (p θ : ℝ) : ℂ :=
  ∑ k : Fin (n + 1),
    ((-1 : ℂ) ^ k.val * (n.choose k.val : ℂ) * H k) *
      ((p : ℂ) ^ k.val * (1 - p : ℂ) ^ (n - k.val)) *
        Complex.exp ((θ * k.val : ℝ) * Complex.I)

/-- The alternating convention is exactly the arc parametrization about `-1`. -/
theorem biasedTransform_eq_arc_sum {n : ℕ} (H : Fin (n + 1) → ℂ) (p θ : ℝ) :
    biasedTransform H p θ = ∑ k : Fin (n + 1),
      (n.choose k.val : ℂ) * (p : ℂ) ^ k.val * (1 - p : ℂ) ^ (n - k.val) * H k *
        Complex.exp ((((Real.pi + θ) * k.val : ℝ) : ℂ) * Complex.I) := by
  unfold biasedTransform
  apply Finset.sum_congr rfl
  intro k _
  have he : (((Real.pi + θ) * k.val : ℝ) : ℂ) * Complex.I =
      k.val * ((Real.pi : ℂ) * Complex.I) + (θ * k.val : ℝ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  ring

/-- The exact change of measure, before taking absolute values. -/
theorem smallTransform_tilt {n : ℕ} (hn : 0 < n) (H : Fin (n + 1) → ℂ) (t s : ℝ) :
    smallTransform H ((Real.sqrt n : ℂ) * ((t : ℂ) + s * Complex.I)) =
      (Real.cosh t : ℂ) ^ n * Complex.exp (-(n * s : ℝ) * Complex.I) *
        biasedTransform H (tiltProbability t) (2 * s) := by
  have hsn : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  unfold smallTransform biasedTransform
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hexp : ((2 * k.val - n : ℂ) / (Real.sqrt n : ℂ)) *
      ((Real.sqrt n : ℂ) * ((t : ℂ) + s * Complex.I)) =
      ((2 * k.val - n : ℝ) * t : ℝ) +
        (-(n * s : ℝ) * Complex.I + ((2 * s * k.val : ℝ) * Complex.I)) := by
    push_cast
    field_simp
    ring
  rw [hexp, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
  have hw := congrArg (fun x : ℝ ↦ (x : ℂ))
    (tilted_weight (Nat.le_of_lt_succ k.isLt) t)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_ofNat] at hw
  calc
    _ = ((-1 : ℂ) ^ k.val * (n.choose k.val : ℂ) * H k) *
        ((2 : ℂ)⁻¹ ^ n * (Real.exp ((2 * k.val - n : ℝ) * t) : ℂ)) *
          (Complex.exp (-(n * s : ℝ) * Complex.I) *
            Complex.exp ((2 * s * k.val : ℝ) * Complex.I)) := by ring
    _ = _ := by rw [← hw]; ring

theorem norm_biasedTransform_le_smallTransform {n : ℕ} (hn : 0 < n)
    (H : Fin (n + 1) → ℂ) (t s : ℝ) :
    ‖biasedTransform H (tiltProbability t) (2 * s)‖ ≤
      ‖smallTransform H ((Real.sqrt n : ℂ) * ((t : ℂ) + s * Complex.I))‖ := by
  have hphase : ‖Complex.exp (-(n * s : ℝ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp]
  rw [smallTransform_tilt hn, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t), hphase, mul_one]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (Real.one_le_cosh t))

/-- Every probability in the manuscript's interval has a bounded real tilt. -/
theorem exists_tiltProbability_of_mem {p ε : ℝ}
    (hp : p ∈ Set.Icc ((1 - Real.tanh (ε / 2)) / 2)
      ((1 + Real.tanh (ε / 2)) / 2)) :
    ∃ t : ℝ, |t| ≤ ε / 2 ∧ tiltProbability t = p := by
  have hx : 2 * p - 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
    have ht := Real.tanh_lt_one (ε / 2)
    constructor <;> linarith [hp.1, hp.2]
  refine ⟨Real.artanh (2 * p - 1), ?_, ?_⟩
  · apply abs_le.mpr
    constructor
    · have h := Real.artanh_le_artanh (Real.neg_one_lt_tanh (-(ε / 2))) hx.2
        (show Real.tanh (-(ε / 2)) ≤ 2 * p - 1 by rw [Real.tanh_neg]; linarith [hp.1])
      simpa only [Real.artanh_tanh] using h
    · have h := Real.artanh_le_artanh hx.1 (Real.tanh_lt_one (ε / 2))
        (show 2 * p - 1 ≤ Real.tanh (ε / 2) by linarith [hp.2])
      simpa only [Real.artanh_tanh] using h
  · rw [tiltProbability, Real.tanh_artanh hx]
    ring

theorem norm_scaled_rectangle_le (n : ℕ) (t s ε : ℝ)
    (ht : |t| ≤ ε / 2) (hs : |s| ≤ ε / 2) :
    ‖(Real.sqrt n : ℂ) * ((t : ℂ) + s * Complex.I)‖ ≤ Real.sqrt n * ε := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    ‖(t : ℂ) + s * Complex.I‖ ≤ ‖(t : ℂ)‖ + ‖(s : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |t| + |s| := by simp
    _ ≤ ε := by linarith

/-- The biased-binomial bound, with the radius condition kept explicit. -/
theorem norm_biasedTransform_le_exp_neg_of_scale {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (H : Fin (n + 1) → ℂ) (hH : ∀ k, ‖H k‖ ≤ 1)
    (hm : ∀ j < r, moment H j = 0) {ε p θ : ℝ}
    (hscale : Real.sqrt n * ε ≤ Real.exp (-(3 / 2 : ℝ)) * Real.sqrt r)
    (hp : p ∈ Set.Icc ((1 - Real.tanh (ε / 2)) / 2)
      ((1 + Real.tanh (ε / 2)) / 2)) (hθ : |θ| ≤ ε) :
    ‖biasedTransform H p θ‖ ≤ Real.exp (-(r : ℝ)) := by
  obtain ⟨t, ht, rfl⟩ := exists_tiltProbability_of_mem hp
  have h := norm_biasedTransform_le_smallTransform hn H t (θ / 2)
  have hθ' : 2 * (θ / 2) = θ := by ring
  rw [hθ'] at h
  apply h.trans
  apply norm_smallTransform_le_exp_neg hn hr H hH hm
  apply (norm_scaled_rectangle_le n t (θ / 2) ε ht ?_).trans hscale
  simpa only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
    (div_le_div_of_nonneg_right hθ (by norm_num : (0 : ℝ) ≤ 2))

theorem sqrt_mul_smallArcRadius {n : ℕ} (hn : 0 < n) (r : ℕ) :
    Real.sqrt n * smallArcRadius n r = Real.exp (-(3 / 2 : ℝ)) * Real.sqrt r := by
  unfold smallArcRadius
  rw [Real.sqrt_div (Nat.cast_nonneg r)]
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp

/-- The full estimate `eq:biased-binomial-smallness` for arbitrary bounded data with the required
moments. -/
theorem norm_biasedTransform_le_exp_neg {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (H : Fin (n + 1) → ℂ) (hH : ∀ k, ‖H k‖ ≤ 1)
    (hm : ∀ j < r, moment H j = 0) {p θ : ℝ}
    (hp : p ∈ Set.Icc ((1 - Real.tanh (smallArcRadius n r / 2)) / 2)
      ((1 + Real.tanh (smallArcRadius n r / 2)) / 2))
    (hθ : |θ| ≤ smallArcRadius n r) :
    ‖biasedTransform H p θ‖ ≤ Real.exp (-(r : ℝ)) :=
  norm_biasedTransform_le_exp_neg_of_scale hn hr H hH hm
    (sqrt_mul_smallArcRadius hn r).le hp hθ

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset MeasureTheory Set

theorem binomialWeight_eq (n k : ℕ) (p : ℝ) :
    binomialWeight n k p = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  simp [binomialWeight, bernsteinPolynomial]

theorem binomialWeight_nonneg (n k : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 ≤ binomialWeight n k p := by
  rw [binomialWeight_eq]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

theorem continuous_binomialWeight (n k : ℕ) : Continuous (binomialWeight n k) :=
  (bernsteinPolynomial ℝ n k).continuous

theorem sum_binomialWeight (n : ℕ) (p : ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k.val p) = 1 := by
  have h := congrArg (fun q : ℝ[X] ↦ q.eval p) (bernsteinPolynomial.sum ℝ n)
  simpa [binomialWeight, Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] using h

/-- Polynomial cumulative binomial probability, including weight `k`. -/
noncomputable def binomialCdfPolynomial (n k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), bernsteinPolynomial ℝ n j

noncomputable def binomialCdf (n k : ℕ) (p : ℝ) : ℝ :=
  (binomialCdfPolynomial n k).eval p

theorem binomialCdf_eq (n k : ℕ) (p : ℝ) :
    binomialCdf n k p = ∑ j ∈ Finset.range (k + 1), binomialWeight n j p := by
  simp [binomialCdf, binomialCdfPolynomial, binomialWeight, Polynomial.eval_finsetSum]

/-- The binomial upper tail strictly above weight `k`. -/
noncomputable def binomialUpperTail (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (k + 1) (n + 1), binomialWeight n j p

theorem binomialUpperTail_eq {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    binomialUpperTail n k p = 1 - binomialCdf n k p := by
  rw [binomialUpperTail, Finset.sum_Ico_eq_sub _ (by omega), ← binomialCdf_eq n k p]
  have h : (∑ j ∈ Finset.range (n + 1), binomialWeight n j p) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_binomialWeight n p
  rw [h]

theorem derivative_binomialCdfPolynomial (n k : ℕ) :
    (binomialCdfPolynomial (n + 1) k).derivative =
      C (-(n + 1 : ℝ)) * bernsteinPolynomial ℝ n k := by
  induction k with
  | zero =>
    simp [binomialCdfPolynomial, bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    have hsum : binomialCdfPolynomial (n + 1) (k + 1) =
        binomialCdfPolynomial (n + 1) k + bernsteinPolynomial ℝ (n + 1) (k + 1) := by
      simp only [binomialCdfPolynomial, Finset.sum_range_succ]
    rw [hsum, derivative_add, ih, bernsteinPolynomial.derivative_succ_aux]
    simp only [map_neg, map_add, map_natCast, map_one]
    ring

theorem binomialCdf_zero (n k : ℕ) : binomialCdf n k 0 = 1 := by
  simp [binomialCdf, binomialCdfPolynomial, Polynomial.eval_finsetSum,
    bernsteinPolynomial.eval_at_0]

theorem binomialCdf_one {n k : ℕ} (hk : k < n) : binomialCdf n k 1 = 0 := by
  rw [binomialCdf_eq]
  apply Finset.sum_eq_zero
  intro j hj
  rw [binomialWeight, bernsteinPolynomial.eval_at_1, ite_eq_right]
  have := Finset.mem_range.mp hj
  omega

/-- A polynomial proof of the beta–binomial antiderivative. -/
theorem integral_binomialWeight (n k : ℕ) (a b : ℝ) :
    (n + 1 : ℝ) * (∫ p in a..b, binomialWeight n k p) =
      binomialCdf (n + 1) k a - binomialCdf (n + 1) k b := by
  have hd (p : ℝ) : HasDerivAt (binomialCdf (n + 1) k)
      (-(n + 1 : ℝ) * binomialWeight n k p) p := by
    unfold binomialCdf binomialWeight
    simpa only [derivative_binomialCdfPolynomial, eval_mul, eval_C] using
      (binomialCdfPolynomial (n + 1) k).hasDerivAt p
  have hi : IntervalIntegrable (fun p ↦ -(n + 1 : ℝ) * binomialWeight n k p)
      volume a b := ((continuous_binomialWeight n k).const_mul _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hd p) hi
  rw [intervalIntegral.integral_const_mul] at h
  linarith

theorem integral_binomialWeight_unit {n k : ℕ} (hk : k ≤ n) :
    (n + 1 : ℝ) * (∫ p in (0 : ℝ)..1, binomialWeight n k p) = 1 := by
  rw [integral_binomialWeight, binomialCdf_zero, binomialCdf_one (by omega), sub_zero]

theorem flatteningWeight_eq (n k : ℕ) (a b : ℝ) :
    flatteningWeight n k a b = binomialCdf (n + 1) k a - binomialCdf (n + 1) k b :=
  integral_binomialWeight n k a b

/-- The beta–binomial identity `eq:flattening-weight-tails`, with the upper tail written as
`1 - CDF`. -/
theorem one_sub_flatteningWeight (n k : ℕ) (a b : ℝ) :
    1 - flatteningWeight n k a b =
      binomialCdf (n + 1) k b + (1 - binomialCdf (n + 1) k a) := by
  rw [flatteningWeight_eq]
  ring

/-- The beta–binomial identity written as two finite binomial tails. -/
theorem flatteningWeight_error_eq_tails {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    1 - flatteningWeight n k a b =
      binomialCdf (n + 1) k b + binomialUpperTail (n + 1) k a := by
  rw [binomialUpperTail_eq (hk.trans (Nat.le_succ n)), one_sub_flatteningWeight]

theorem flatteningWeight_le_one {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : flatteningWeight n k a b ≤ 1 := by
  have hi : (∫ p in a..b, binomialWeight n k p) ≤
      ∫ p in (0 : ℝ)..1, binomialWeight n k p := by
    apply intervalIntegral.integral_mono_interval ha hab hb
    · apply (ae_restrict_iff' measurableSet_Ioc).mpr
      exact ae_of_all _ (fun p hp ↦ binomialWeight_nonneg n k ⟨hp.1.le, hp.2⟩)
    · exact (continuous_binomialWeight n k).intervalIntegrable _ _
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq
    (integral_binomialWeight_unit hk)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Finset MeasureTheory ProbabilityTheory Set
open scoped unitInterval ProbabilityTheory

/-- Hoeffding's lemma for one Bernoulli trial, in explicit scalar form. -/
theorem bernoulli_exp_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 8) := by
  let q : I := ⟨p, hp⟩
  let μ := bernoulliMeasure (1 : ℝ) 0 q
  have hb : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem q measurableSet_Icc.compl
      (by simp) (by simp)
  have hm : (∫ x, x ∂μ) = p := by
    simp [μ, integral_bernoulliMeasure, q]
  have h := hasSubgaussianMGF_of_mem_Icc (X := fun x : ℝ ↦ x)
    (by fun_prop : AEMeasurable (fun x : ℝ ↦ x) μ) hb
  have hbound := h.mgf_le t
  rw [hm] at hbound
  convert hbound using 1 <;>
    norm_num [mgf, μ, integral_bernoulliMeasure, q, neg_mul]; ring

/-- Exact centered moment-generating formula for a binomial distribution. -/
theorem binomial_exp_sum_centered (n : ℕ) (p t : ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k.val p * Real.exp (t * (k.val - n * p))) =
      (p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p)) ^ n := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [binomialWeight_eq, mul_pow, mul_pow]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have he : (k.val : ℝ) * (t * (1 - p)) + ((n - k.val : ℕ) : ℝ) * (-t * p) =
      t * (k.val - n * p) := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
    ring
  rw [← he, Real.exp_add]
  ring

theorem binomial_exp_sum_le (n : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (∑ k : Fin (n + 1), binomialWeight n k.val p * Real.exp (t * (k.val - n * p))) ≤
      Real.exp (n * t ^ 2 / 8) := by
  rw [binomial_exp_sum_centered]
  calc
    _ ≤ (Real.exp (t ^ 2 / 8)) ^ n := by
      gcongr
      · exact add_nonneg (mul_nonneg hp.1 (Real.exp_nonneg _))
          (mul_nonneg (sub_nonneg.mpr hp.2) (Real.exp_nonneg _))
      · exact bernoulli_exp_le hp t
    _ = Real.exp (n * t ^ 2 / 8) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- A finite-sum Chernoff bound, with the exponential parameter allowed either sign. -/
theorem binomial_chernoff {n : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (s : Finset ℕ) (hs : s ⊆ Finset.range (n + 1)) (t u : ℝ)
    (hevent : ∀ k ∈ s, t * u ≤ t * (k - n * p)) :
    (∑ k ∈ s, binomialWeight n k p) ≤ Real.exp (n * t ^ 2 / 8 - t * u) := by
  have hmul : Real.exp (t * u) * (∑ k ∈ s, binomialWeight n k p) ≤
      Real.exp (n * t ^ 2 / 8) := by
    calc
      _ = ∑ k ∈ s, binomialWeight n k p * Real.exp (t * u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ ∑ k ∈ s, binomialWeight n k p * Real.exp (t * (k - n * p)) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hevent k hk))
          (binomialWeight_nonneg n k hp)
      _ ≤ ∑ k ∈ Finset.range (n + 1),
          binomialWeight n k p * Real.exp (t * (k - n * p)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro k _ _
        exact mul_nonneg (binomialWeight_nonneg n k hp) (Real.exp_nonneg _)
      _ ≤ Real.exp (n * t ^ 2 / 8) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact binomial_exp_sum_le n hp t
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rwa [mul_comm]

/-- The right-tail bound with Hoeffding's exact exponent. -/
theorem binomial_upper_tail_bound {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (s : Finset ℕ) (hs : s ⊆ Finset.range (n + 1))
    {u : ℝ} (hu : 0 ≤ u) (hevent : ∀ k ∈ s, u ≤ (k : ℝ) - n * p) :
    (∑ k ∈ s, binomialWeight n k p) ≤ Real.exp (-2 * u ^ 2 / n) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht : 0 ≤ 4 * u / n := by positivity
  have h := binomial_chernoff hp s hs (4 * u / n) u
    (fun k hk ↦ mul_le_mul_of_nonneg_left (hevent k hk) ht)
  convert h using 1
  congr 1
  field_simp
  ring

/-- The left-tail bound with Hoeffding's exact exponent. -/
theorem binomial_lower_tail_bound {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (s : Finset ℕ) (hs : s ⊆ Finset.range (n + 1))
    {u : ℝ} (hu : 0 ≤ u) (hevent : ∀ k ∈ s, (k : ℝ) - n * p ≤ -u) :
    (∑ k ∈ s, binomialWeight n k p) ≤ Real.exp (-2 * u ^ 2 / n) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht : -4 * u / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hnr.le
  have h := binomial_chernoff hp s hs (-4 * u / n) (-u)
    (fun k hk ↦ mul_le_mul_of_nonpos_left (hevent k hk) ht)
  convert h using 1
  congr 1
  field_simp
  ring

theorem binomialCdf_le_exp {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {p u : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hkmean : (k : ℝ) - n * p ≤ -u) :
    binomialCdf n k p ≤ Real.exp (-2 * u ^ 2 / n) := by
  rw [binomialCdf_eq]
  apply binomial_lower_tail_bound hn hp _ (Finset.range_mono (by omega)) hu
  intro j hj
  have hjk : (j : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  linarith

theorem binomialUpperTail_le_exp {n k : ℕ} (hn : 0 < n) {p u : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hkmean : u ≤ (k + 1 : ℝ) - n * p) :
    binomialUpperTail n k p ≤ Real.exp (-2 * u ^ 2 / n) := by
  unfold binomialUpperTail
  apply binomial_upper_tail_bound hn hp _ ?_ hu
  · intro j hj
    have hjk : (k + 1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    linarith
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2

/-- The first bound in `eq:flattening-weight-error`, retaining the exact finite-size exponent. -/
theorem flatteningWeight_error_le {n k : ℕ} (hk : k ≤ n) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hcentral : |(k : ℝ) - n / 2| ≤ n * τ / 4) :
    1 - flatteningWeight n k ((1 - τ) / 2) ((1 + τ) / 2) ≤
      2 * Real.exp (-((n : ℝ) ^ 2 * τ ^ 2) / (8 * (n + 1))) := by
  rw [flatteningWeight_error_eq_tails hk]
  have hτ0 := hτ.1
  have hu : 0 ≤ (n : ℝ) * τ / 4 := by positivity
  have hp : (1 + τ) / 2 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hτ.1, hτ.2]
  have hm : (1 - τ) / 2 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hτ.1, hτ.2]
  have hc := abs_le.mp hcentral
  have hleft := binomialCdf_le_exp (Nat.succ_pos n) (hk.trans (Nat.le_succ n)) hp hu
    (show (k : ℝ) - (n + 1 : ℕ) * ((1 + τ) / 2) ≤ -(n * τ / 4) by
      push_cast
      nlinarith [hc.2])
  have hright := binomialUpperTail_le_exp (n := n + 1) (k := k) (Nat.succ_pos n) hm hu
    (show n * τ / 4 ≤ (k + 1 : ℝ) - (n + 1 : ℕ) * ((1 - τ) / 2) by
      push_cast
      nlinarith [hc.1])
  have he : -2 * ((n : ℝ) * τ / 4) ^ 2 / (n + 1 : ℕ) =
      -((n : ℝ) ^ 2 * τ ^ 2) / (8 * (n + 1)) := by
    push_cast
    field_simp
    ring
  rw [he] at hleft hright
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Set

theorem half_le_tanh {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x / 2 ≤ Real.tanh x := by
  have hcosh : Real.cosh x ≤ 2 := by
    rw [Real.cosh_eq]
    have hp := (Real.exp_le_exp.mpr hx.2).trans Real.exp_one_lt_three.le
    have hm : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
    linarith
  rw [Real.tanh_eq_sinh_div_cosh]
  apply (le_div_iff₀ (Real.cosh_pos x)).mpr
  have hs := Real.self_le_sinh_iff.mpr hx.1
  nlinarith [mul_le_mul_of_nonneg_left hcosh hx.1]

theorem smallArcRadius_nonneg (n r : ℕ) : 0 ≤ smallArcRadius n r := by
  unfold smallArcRadius
  positivity

theorem smallArcRadius_le_one {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    smallArcRadius n r ≤ 1 := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : Real.exp (-(3 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hs : Real.sqrt ((r : ℝ) / n) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    exact (div_le_one hnr).mpr (Nat.cast_le.mpr hr)
  unfold smallArcRadius
  simpa only [one_mul] using
    mul_le_mul he hs (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem smallArcRadius_sq {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (n : ℝ) * smallArcRadius n r ^ 2 = Real.exp (-(3 / 2 : ℝ)) ^ 2 * r := by
  unfold smallArcRadius
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem tiltWidth_mem {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    tiltWidth n r ∈ Icc (0 : ℝ) 1 := by
  have he := smallArcRadius_nonneg n r
  have he1 := smallArcRadius_le_one hn hr
  have h := half_le_tanh (x := smallArcRadius n r / 2) (by constructor <;> linarith)
  exact ⟨by unfold tiltWidth; linarith, (Real.tanh_lt_one _).le⟩

theorem quarter_radius_le_tiltWidth {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    smallArcRadius n r / 4 ≤ tiltWidth n r := by
  have he := smallArcRadius_nonneg n r
  have he1 := smallArcRadius_le_one hn hr
  have h := half_le_tanh (x := smallArcRadius n r / 2) (by constructor <;> linarith)
  dsimp [tiltWidth]
  linarith

theorem flatteningDecay_pos : 0 < flatteningDecay := by
  unfold flatteningDecay
  positivity

theorem flatteningDecay_le_one : flatteningDecay ≤ 1 := by
  have he : Real.exp (-(3 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have he0 := Real.exp_nonneg (-(3 / 2 : ℝ))
  unfold flatteningDecay
  nlinarith

theorem flattening_exponent_lower_bound {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    flatteningDecay * r ≤ (n : ℝ) ^ 2 * tiltWidth n r ^ 2 / (8 * (n + 1)) := by
  have hnr : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have he0 := smallArcRadius_nonneg n r
  have hτ := quarter_radius_le_tiltWidth hn hr
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ smallArcRadius n r / 4) hτ 2
  have hscale := smallArcRadius_sq hn r
  have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hnt : Real.exp (-(3 / 2 : ℝ)) ^ 2 * r / 16 ≤ (n : ℝ) * tiltWidth n r ^ 2 := by
    nlinarith [hscale]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (n + 1))).mpr
  calc
    flatteningDecay * r * (8 * (n + 1)) ≤ flatteningDecay * r * (16 * n) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      exact mul_nonneg flatteningDecay_pos.le (Nat.cast_nonneg r)
    _ = (n : ℝ) * (Real.exp (-(3 / 2 : ℝ)) ^ 2 * r / 16) := by
      unfold flatteningDecay
      ring
    _ ≤ (n : ℝ) * ((n : ℝ) * tiltWidth n r ^ 2) :=
      mul_le_mul_of_nonneg_left hnt (Nat.cast_nonneg n)
    _ = _ := by ring

/-- The complete exponential estimate `eq:flattening-weight-error`. -/
theorem flatteningWeight_error_le_exp {n r k : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (hk : k ≤ n) (hcentral : |(k : ℝ) - n / 2| ≤ n * tiltWidth n r / 4) :
    1 - flatteningWeight n k ((1 - tiltWidth n r) / 2) ((1 + tiltWidth n r) / 2) ≤
      2 * Real.exp (-flatteningDecay * r) := by
  apply (flatteningWeight_error_le hk (tiltWidth_mem hn hr) hcentral).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  have h := flattening_exponent_lower_bound hn hr
  simpa only [neg_div, neg_mul] using neg_le_neg h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset MeasureTheory Set

theorem eval_coefficientPolynomial {K : Type*} [Semiring K] {n : ℕ}
    (H : Fin (n + 1) → K) (z : K) :
    (coefficientPolynomial H).eval z = ∑ k : Fin (n + 1), H k * z ^ k.val := by
  simp [coefficientPolynomial, eval_finsetSum, eval_monomial]

/-- A coefficient bound on the unit circle, also for a selected subset of the coefficients. -/
theorem norm_sum_pow_le {n : ℕ} (H : Fin (n + 1) → ℂ) (s : Finset (Fin (n + 1)))
    {C : ℝ} (hH : ∀ k ∈ s, ‖H k‖ ≤ C) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ k ∈ s, H k * z ^ k.val‖ ≤ s.card * C := by
  calc
    _ ≤ ∑ k ∈ s, ‖H k * z ^ k.val‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ s, C := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [norm_mul, norm_pow, hz, one_pow, mul_one] using hH k hk
    _ = _ := by simp

theorem norm_arcPoint (θ : ℝ) : ‖arcPoint θ‖ = 1 := by
  simp [arcPoint, Complex.norm_exp]

theorem biasedTransform_eq_weighted_sum {n : ℕ} (H : Fin (n + 1) → ℂ) (p θ : ℝ) :
    biasedTransform H p θ = ∑ k : Fin (n + 1),
      (binomialWeight n k.val p : ℂ) * H k * arcPoint θ ^ k.val := by
  rw [biasedTransform_eq_arc_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he : Complex.exp ((((Real.pi + θ) * k.val : ℝ) : ℂ) * Complex.I) =
      arcPoint θ ^ k.val := by
    rw [arcPoint, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he, binomialWeight_eq]
  push_cast
  rfl

/-- Integration of the tilted transforms produces the binomial flattening weights. -/
theorem weighted_sum_eq_integral {n : ℕ} (H : Fin (n + 1) → ℂ) (a b θ : ℝ) :
    (∑ k : Fin (n + 1), (flatteningWeight n k.val a b : ℂ) * H k * arcPoint θ ^ k.val) =
      (n + 1 : ℂ) * ∫ p in a..b, biasedTransform H p θ := by
  simp_rw [biasedTransform_eq_weighted_sum]
  have hi (k : Fin (n + 1)) : IntervalIntegrable
      (fun p ↦ (binomialWeight n k.val p : ℂ) * H k * arcPoint θ ^ k.val) volume a b := by
    exact (((Complex.continuous_ofReal.comp (continuous_binomialWeight n k.val)).mul_const
      (H k)).mul_const (arcPoint θ ^ k.val)).intervalIntegrable a b
  rw [intervalIntegral.integral_finsetSum (s := univ) (fun k _ ↦ hi k)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal]
  simp only [flatteningWeight, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]
  ring

/-- A uniform bound for the biased transform can be integrated without losing cancellation. -/
theorem norm_weighted_sum_le {n : ℕ} (H : Fin (n + 1) → ℂ) {a b C θ : ℝ}
    (hab : a ≤ b) (hbound : ∀ p ∈ Set.Icc a b, ‖biasedTransform H p θ‖ ≤ C) :
    ‖∑ k : Fin (n + 1), (flatteningWeight n k.val a b : ℂ) * H k * arcPoint θ ^ k.val‖ ≤
      (n + 1 : ℝ) * C * (b - a) := by
  rw [weighted_sum_eq_integral, norm_mul]
  have hn : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    exact_mod_cast Complex.norm_natCast (n + 1)
  rw [hn]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (fun p hp ↦ hbound p (by
      rw [Set.uIoc_of_le hab] at hp
      exact ⟨hp.1.le, hp.2⟩))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hi
    (by positivity : (0 : ℝ) ≤ n + 1)

/-- The exact two-sum formula `eq:central-polynomial-definition`. -/
theorem eval_flattenedPolynomial {n : ℕ} (H : Fin (n + 1) → ℂ)
    (J : Finset (Fin (n + 1))) (a b : ℝ) (z : ℂ) :
    (flattenedPolynomial H J a b).eval z =
      (∑ k : Fin (n + 1), (flatteningWeight n k.val a b : ℂ) * H k * z ^ k.val) +
        ∑ k ∈ J, (1 - flatteningWeight n k.val a b : ℂ) * H k * z ^ k.val := by
  rw [flattenedPolynomial, eval_coefficientPolynomial]
  have ht (k : Fin (n + 1)) :
      (if k ∈ J then H k else (flatteningWeight n k.val a b : ℂ) * H k) * z ^ k.val =
        (flatteningWeight n k.val a b : ℂ) * H k * z ^ k.val +
          (if k ∈ J then (1 - flatteningWeight n k.val a b : ℂ) * H k * z ^ k.val else 0) := by
    split_ifs <;> ring
  simp_rw [ht, Finset.sum_add_distrib]
  simp

theorem mem_centralWindow {n r : ℕ} {k : Fin (n + 1)} :
    k ∈ centralWindow n r ↔ |(k.val : ℝ) - n / 2| ≤ n * tiltWidth n r / 4 := by
  simp [centralWindow]

/-- The small-arc estimate `eq:central-polynomial-arc-bound`, with the stated constant three. -/
theorem norm_centralPolynomial_arc_le__sol {n r : ℕ} (hn : 0 < n) (hr0 : 0 < r) (hr : r ≤ n)
    (H : Fin (n + 1) → ℂ) (hH : ∀ k, ‖H k‖ ≤ 1) (hm : ∀ j < r, moment H j = 0)
    {θ : ℝ} (hθ : |θ| ≤ smallArcRadius n r) :
    ‖(centralPolynomial H r).eval (arcPoint θ)‖ ≤
      3 * (n + 1 : ℝ) * Real.exp (-flatteningDecay * r) := by
  let a := (1 - tiltWidth n r) / 2
  let b := (1 + tiltWidth n r) / 2
  let E := Real.exp (-flatteningDecay * r)
  have hτ := tiltWidth_mem hn hr
  have ha : 0 ≤ a := by dsimp [a]; linarith [hτ.2]
  have hab : a ≤ b := by dsimp [a, b]; linarith [hτ.1]
  have hb : b ≤ 1 := by dsimp [b]; linarith [hτ.2]
  have hexp : Real.exp (-(r : ℝ)) ≤ E := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right flatteningDecay_le_one (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  have hw : ‖∑ k : Fin (n + 1), (flatteningWeight n k.val a b : ℂ) * H k *
      arcPoint θ ^ k.val‖ ≤ (n + 1 : ℝ) * E := by
    have h := norm_weighted_sum_le H hab (fun p hp ↦
      norm_biasedTransform_le_exp_neg hn hr0 H hH hm hp hθ)
    have hab' : b - a = tiltWidth n r := by dsimp [a, b]; ring
    rw [hab'] at h
    have hprod : Real.exp (-(r : ℝ)) * tiltWidth n r ≤ E := by
      simpa only [mul_one] using mul_le_mul hexp hτ.2 hτ.1 (Real.exp_nonneg _)
    exact h.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ n + 1))
  have hc : ‖∑ k ∈ centralWindow n r,
      (1 - flatteningWeight n k.val a b : ℂ) * H k * arcPoint θ ^ k.val‖ ≤
      (n + 1 : ℝ) * (2 * E) := by
    apply (norm_sum_pow_le _ (centralWindow n r) (C := 2 * E) ?_ (norm_arcPoint θ)).trans
    · apply mul_le_mul_of_nonneg_right _ (by dsimp [E]; positivity)
      exact_mod_cast (show (centralWindow n r).card ≤ n + 1 by
        simpa using Finset.card_le_univ (centralWindow n r))
    · intro k hk
      have hv := flatteningWeight_le_one (Nat.le_of_lt_succ k.isLt) ha hab hb
      have he := flatteningWeight_error_le_exp hn hr (Nat.le_of_lt_succ k.isLt)
        (mem_centralWindow.mp hk)
      rw [norm_mul]
      have hvnorm : ‖(1 - flatteningWeight n k.val a b : ℂ)‖ =
          1 - flatteningWeight n k.val a b := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hv)]
      rw [hvnorm]
      exact (mul_le_mul_of_nonneg_left (hH k) (sub_nonneg.mpr hv)).trans
        (by simpa only [mul_one] using he)
  change ‖(flattenedPolynomial H (centralWindow n r) a b).eval (arcPoint θ)‖ ≤ _
  rw [eval_flattenedPolynomial]
  have h := (norm_add_le _ _).trans (add_le_add hw hc)
  convert h using 1 <;> try with_reducible_and_instances rfl
  dsimp [E]; ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_centralPolynomial_arc_le__sol := @SymBoolFunc.norm_centralPolynomial_arc_le__sol
