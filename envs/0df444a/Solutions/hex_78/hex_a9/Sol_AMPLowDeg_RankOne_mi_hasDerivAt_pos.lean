-- Prove2me | solution 1 for AMPLowDeg.RankOne.mi_hasDerivAt_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:15.258994+00:00
-- url     : https://prove2.me/submissions/6350f5b2-45e5-4304-9fab-368a8eb6ce4f

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
import Theorems.hex_a9.hex_5c.Thm_HighDimProb_RandomProcesses_gaussian_integration_by_parts
open MeasureTheory ProbabilityTheory
open Classical
namespace AMPLD_FS1
open AMPLowDeg.RankOne
lemma quad_le (b y s : ℝ) (hs : 0 < s) : b * y - s * y ^ 2 / 2 ≤ b ^ 2 / (2 * s) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (b - s * y)]
lemma pow_le_fact_exp (m : ℕ) (x : ℝ) : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| := by
  have := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) m
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)] at this; linarith
lemma key_bound (s : ℝ) (hs : 0 < s) (m : ℕ) (x h : ℝ) :
    |x| ^ m * Real.exp (h * x - s * x ^ 2 / 2) ≤
      (m.factorial : ℝ) * Real.exp ((|h| + 1) ^ 2 / (2 * s)) := by
  have h1 := pow_le_fact_exp m x
  have h2 : |x| + (h * x - s * x ^ 2 / 2) ≤ (|h| + 1) ^ 2 / (2 * s) := by
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hhx : h * x ≤ |h| * |x| := by rw [← abs_mul]; exact le_abs_self _
    have := quad_le (|h| + 1) |x| s hs
    nlinarith
  calc |x| ^ m * Real.exp (h * x - s * x ^ 2 / 2)
      ≤ ((m.factorial : ℝ) * Real.exp |x|) * Real.exp (h * x - s * x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * Real.exp (|x| + (h * x - s * x ^ 2 / 2)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)
lemma meas_e (s h : ℝ) (k : ℕ) : Measurable (fun x : ℝ => x ^ k * Real.exp (h * x - s * x ^ 2 / 2)) := by
  fun_prop
lemma integrable_e (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) (h : ℝ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (h * x - s * x ^ 2 / 2)) π := by
  refine Integrable.mono' (integrable_const ((k.factorial : ℝ) * Real.exp ((|h| + 1) ^ 2 / (2 * s))))
    (meas_e s h k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact key_bound s hs k x h
lemma integrable_exp (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    Integrable (fun x : ℝ => Real.exp (h * x - s * x ^ 2 / 2)) π := by
  simpa using integrable_e π s hs 0 h
noncomputable def Nm (π : Measure ℝ) (s : ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  ∫ x, x ^ k * Real.exp (h * x - s * x ^ 2 / 2) ∂π
lemma post_eq_tilted (π : Measure ℝ) (s h : ℝ) :
    post π s h = π.tilted (fun x => h * x - s * x ^ 2 / 2) := rfl
lemma Zpart_eq (π : Measure ℝ) (s h : ℝ) : Zpart π s h = Nm π s 0 h := by
  simp [Zpart, Nm]
lemma Zpart_pos (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    0 < Zpart π s h :=
  integral_exp_pos (integrable_exp π s hs h)
lemma post_prob (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    IsProbabilityMeasure (post π s h) := by
  rw [post_eq_tilted]; exact isProbabilityMeasure_tilted (integrable_exp π s hs h)
lemma integral_post (π : Measure ℝ) (s h : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(post π s h) = (∫ x, g x * Real.exp (h * x - s * x ^ 2 / 2) ∂π) / Zpart π s h := by
  rw [post_eq_tilted, integral_tilted]
  simp only [smul_eq_mul]
  rw [← integral_div]; congr 1; funext x; unfold Zpart; ring
lemma muPost_eq (π : Measure ℝ) (s : ℝ) (k : ℕ) (h : ℝ) :
    muPost π s k h = Nm π s k h / Nm π s 0 h := by
  rw [muPost, integral_post, Zpart_eq]; rfl
lemma integrable_post (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) (h : ℝ) :
    Integrable (fun x : ℝ => x ^ k) (post π s h) := by
  rw [post_eq_tilted, integrable_tilted_iff (integrable_exp π s hs h)]
  simpa [smul_eq_mul, mul_comm] using integrable_e π s hs k h
lemma Nm_hasDerivAt (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) (h0 : ℝ) :
    HasDerivAt (Nm π s k) (Nm π s (k + 1) h0) h0 := by
  have hball : Metric.ball h0 1 ∈ nhds h0 := Metric.ball_mem_nhds h0 one_pos
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π) (x₀ := h0) hball
    (F := fun h x => x ^ k * Real.exp (h * x - s * x ^ 2 / 2))
    (F' := fun h x => x ^ (k + 1) * Real.exp (h * x - s * x ^ 2 / 2))
    (bound := fun _ => ((k + 1).factorial : ℝ) * Real.exp ((|h0| + 2) ^ 2 / (2 * s)))
    (Filter.Eventually.of_forall fun h => (meas_e s h k).aestronglyMeasurable)
    (integrable_e π s hs k h0) (meas_e s h0 (k + 1)).aestronglyMeasurable
    (ae_of_all _ fun x h hh => ?_) (integrable_const _) (ae_of_all _ fun x h _ => ?_)
  · exact this.2
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    refine (key_bound s hs (k + 1) x h).trans ?_
    have : |h - h0| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have : |h| ≤ |h0| + 1 := by
      have := abs_sub_abs_le_abs_sub h h0; linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [abs_nonneg h]
  · have h1 : HasDerivAt (fun h : ℝ => h * x - s * x ^ 2 / 2) x h := by
      simpa using ((hasDerivAt_id h).mul_const x).sub_const (s * x ^ 2 / 2)
    have h2 := (h1.exp).const_mul (x ^ k)
    exact h2.congr_deriv (by ring)
lemma Nm0_pos (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    0 < Nm π s 0 h := by rw [← Zpart_eq]; exact Zpart_pos π s hs h
lemma muPost_hasDerivAt (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) (h : ℝ) :
    HasDerivAt (muPost π s k) (muPost π s (k + 1) h - muPost π s 1 h * muPost π s k h) h := by
  have e : muPost π s k = fun h => Nm π s k h / Nm π s 0 h := funext (muPost_eq π s k)
  rw [e]
  have hd := (Nm_hasDerivAt π s hs k h).div (Nm_hasDerivAt π s hs 0 h) (Nm0_pos π s hs h).ne'
  refine hd.congr_deriv ?_
  simp only [muPost_eq, zero_add]
  have := (Nm0_pos π s hs h).ne'
  field_simp
lemma Nm_cont (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) :
    Continuous (Nm π s k) :=
  continuous_iff_continuousAt.2 fun h => (Nm_hasDerivAt π s hs k h).continuousAt
lemma muPost_cont (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) :
    Continuous (muPost π s k) :=
  continuous_iff_continuousAt.2 fun h => (muPost_hasDerivAt π s hs k h).continuousAt
lemma Zpart_cont (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) :
    Continuous (Zpart π s) := by
  have : Zpart π s = Nm π s 0 := funext (Zpart_eq π s)
  rw [this]; exact Nm_cont π s hs 0
lemma eta_eq (π : Measure ℝ) (s : ℝ) : eta π s = muPost π s 1 := by
  funext h; simp [eta, muPost]
lemma deriv_eta (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    deriv (eta π s) h = muPost π s 2 h - muPost π s 1 h * muPost π s 1 h := by
  rw [eta_eq]; exact (muPost_hasDerivAt π s hs 1 h).deriv
lemma one_add_pow_le (m : ℕ) (x : ℝ) (hx : 0 ≤ x) : (1 + x) ^ m ≤ 2 ^ m * (1 + x ^ m) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + x ^ m) := by
        have : 0 ≤ x ^ m := pow_nonneg hx m
        nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) m]
  · calc (1 + x) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * x ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + x ^ m) := by
        have := pow_pos (show (0:ℝ) < 2 by norm_num) m
        nlinarith
lemma gauss_abs_pow (m : ℕ) : Integrable (fun z : ℝ => |z| ^ m) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) ((m : NNReal) : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal _
  have h' : MemLp (id : ℝ → ℝ) (m : ENNReal) (gaussianReal 0 1) := by simpa using h
  simpa [Real.norm_eq_abs] using h'.integrable_norm_pow'
lemma int_one_add_pow (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℕ)
    (h : Integrable (fun x : ℝ => |x| ^ m) ν) : Integrable (fun x : ℝ => (1 + |x|) ^ m) ν := by
  refine Integrable.mono' (((integrable_const (1:ℝ)).add h).const_mul (2 ^ m))
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_add_pow_le m |x| (abs_nonneg x)
noncomputable def P (m : ℕ) (p : ℝ × ℝ) : ℝ := ((1 + |p.1|) * (1 + |p.2|)) ^ m
lemma P_nonneg (m : ℕ) (p : ℝ × ℝ) : 0 ≤ P m p := by unfold P; positivity
lemma P_one_le (m : ℕ) (p : ℝ × ℝ) : 1 ≤ P m p := by
  unfold P; apply one_le_pow₀
  nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
lemma P_mono {m n : ℕ} (h : m ≤ n) (p : ℝ × ℝ) : P m p ≤ P n p := by
  unfold P; apply pow_le_pow_right₀ _ h
  nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
lemma P_add (m n : ℕ) (p : ℝ × ℝ) : P (m + n) p = P m p * P n p := by unfold P; rw [pow_add]
lemma intP (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (m : ℕ) :
    Integrable (P m) (π.prod (gaussianReal 0 1)) := by
  have := (int_one_add_pow π m (hmom m)).mul_prod (int_one_add_pow _ m (gauss_abs_pow m))
  refine this.congr (ae_of_all _ fun p => ?_)
  simp [P, mul_pow]
lemma measurable_P (m : ℕ) : Measurable (P m) := by unfold P; fun_prop
lemma int_of_le_P (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (π.prod (gaussianReal 0 1))) (C : ℝ) (m : ℕ)
    (hb : ∀ p, |f p| ≤ C * P m p) : Integrable f (π.prod (gaussianReal 0 1)) :=
  Integrable.mono' ((intP π hmom m).const_mul C) hf (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]; exact hb p)
lemma lin_le (a b x y : ℝ) :
    1 + |a * x + b * y| ≤ (1 + |a|) * (1 + |b|) * ((1 + |x|) * (1 + |y|)) := by
  have h1 : |a * x + b * y| ≤ |a| * |x| + |b| * |y| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have ha := abs_nonneg a; have hb := abs_nonneg b
  have hx := abs_nonneg x; have hy := abs_nonneg y
  have e : (1 + |a|) * (1 + |b|) * ((1 + |x|) * (1 + |y|)) =
      ((1 + |a|) * (1 + |x|)) * ((1 + |b|) * (1 + |y|)) := by ring
  have h2 : 1 + |a| * |x| ≤ (1 + |a|) * (1 + |x|) := by nlinarith
  have h3 : 1 + |b| * |y| ≤ (1 + |b|) * (1 + |y|) := by nlinarith
  have h4 : 0 ≤ |a| * |x| := mul_nonneg ha hx
  have h5 : 0 ≤ |b| * |y| := mul_nonneg hb hy
  rw [e]; nlinarith [mul_le_mul h2 h3 (by linarith) (by positivity)]
lemma lin_pow_le (a b x y : ℝ) (m : ℕ) :
    (1 + |a * x + b * y|) ^ m ≤ ((1 + |a|) * (1 + |b|)) ^ m * P m (x, y) := by
  unfold P; rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by simpa [mul_assoc] using lin_le a b x y) m
lemma int_x (π : Measure ℝ) (hmom : AllMomentsFinite π) : Integrable (fun x : ℝ => x) π :=
  (hmom 1).mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun x => by simp)
lemma int_x2 (π : Measure ℝ) (hmom : AllMomentsFinite π) : Integrable (fun x : ℝ => x ^ 2) π :=
  (hmom 2).mono' (by fun_prop) (ae_of_all _ fun x => by simp)
lemma m2_nonneg (π : Measure ℝ) : 0 ≤ m2 π := integral_nonneg fun x => sq_nonneg x
lemma jensen_Z (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (t h : ℝ)
    (ht : 0 < t) : Real.exp (h * mean π - t * m2 π / 2) ≤ Zpart π t h := by
  have hfi : Integrable (fun x : ℝ => h * x - t * x ^ 2 / 2) π :=
    ((int_x π hmom).const_mul h).sub (((int_x2 π hmom).const_mul t).div_const 2)
  have := convexOn_exp.map_integral_le (μ := π) Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hfi (integrable_exp π t ht h)
  have e : ∫ x, (h * x - t * x ^ 2 / 2) ∂π = h * mean π - t * m2 π / 2 := by
    rw [integral_sub ((int_x π hmom).const_mul h) (((int_x2 π hmom).const_mul t).div_const 2),
      integral_const_mul, integral_div, integral_const_mul]
    rfl
  rw [e] at this
  exact this
lemma tail_aux (c : ℝ) (hc : 0 < c) (k : ℕ) (A B R : ℝ) (hR1 : 2 / c ≤ R) (hRA : A ≤ R)
    (hRB : B + Real.log (k.factorial) ≤ R) (x h : ℝ) (hx : R * (1 + |h|) ≤ |x|) :
    |x| ^ k * Real.exp (-c * x ^ 2) ≤ Real.exp (-(A * |h|) - B) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR1
  have hh := abs_nonneg h
  have h1 : R ≤ |x| := le_trans (le_mul_of_one_le_right hR0.le (by linarith)) hx
  have h2 : 2 ≤ c * |x| := by
    have : c * (2 / c) = 2 := by field_simp
    nlinarith
  have h3 : 2 * |x| ≤ c * x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h5 : A * |h| ≤ R * |h| := mul_le_mul_of_nonneg_right hRA hh
  have hfac := pow_le_fact_exp k x
  have hkpos : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hk : (k.factorial : ℝ) = Real.exp (Real.log k.factorial) := (Real.exp_log hkpos).symm
  calc |x| ^ k * Real.exp (-c * x ^ 2)
      ≤ ((k.factorial : ℝ) * Real.exp |x|) * Real.exp (-c * x ^ 2) :=
        mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = Real.exp (Real.log k.factorial + |x| + -c * x ^ 2) := by
        rw [Real.exp_add, Real.exp_add, ← hk]
    _ ≤ Real.exp (-(A * |h|) - B) := by
        apply Real.exp_le_exp.mpr
        nlinarith
lemma pt_bound (a t h x : ℝ) (ha : 0 < a) (hat : a ≤ t) (k : ℕ) (A B R : ℝ)
    (hR1 : 8 / a ≤ R) (hRA : A ≤ R) (hRB : B + Real.log (k.factorial) ≤ R) :
    |x| ^ k * Real.exp (h * x - t * x ^ 2 / 2) ≤
      R ^ k * (1 + |h|) ^ k * Real.exp (h * x - t * x ^ 2 / 2) + Real.exp (-(A * |h|) - B) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR1
  have hh := abs_nonneg h
  by_cases hx : |x| ≤ R * (1 + |h|)
  · have : |x| ^ k ≤ R ^ k * (1 + |h|) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx k
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos (h * x - t * x ^ 2 / 2)).le
    linarith [Real.exp_pos (-(A * |h|) - B)]
  · push Not at hx
    have hc : (0:ℝ) < a / 4 := by positivity
    have hexp : h * x - t * x ^ 2 / 2 ≤ -(a / 4) * x ^ 2 := by
      have hRh : R * |h| ≤ |x| := by nlinarith
      have hhx : h * x ≤ |h| * |x| := by rw [← abs_mul]; exact le_abs_self _
      have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      have h4 : R * (|h| * |x|) ≤ |x| ^ 2 := by nlinarith [abs_nonneg x]
      have h5 : 4 ≤ a * R := by
        have : a * (8 / a) = 8 := by field_simp
        nlinarith
      have h6 : 4 * (|h| * |x|) ≤ a * |x| ^ 2 := by
        nlinarith [mul_nonneg hh (abs_nonneg x)]
      have : a * x ^ 2 ≤ t * x ^ 2 := mul_le_mul_of_nonneg_right hat (sq_nonneg x)
      nlinarith
    have htail := tail_aux (a / 4) hc k A B R (by
      have : 2 / (a / 4) = 8 / a := by field_simp; ring
      rw [this]; exact hR1) hRA hRB x h hx.le
    have : |x| ^ k * Real.exp (h * x - t * x ^ 2 / 2) ≤ |x| ^ k * Real.exp (-(a / 4) * x ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    have : 0 ≤ R ^ k * (1 + |h|) ^ k * Real.exp (h * x - t * x ^ 2 / 2) := by positivity
    linarith
lemma int_abs_e (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) (ht : 0 < t) (k : ℕ) (h : ℝ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (h * x - t * x ^ 2 / 2)) π := by
  refine (integrable_e π t ht k h).norm.congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
lemma mom_bound (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (a b : ℝ)
    (ha : 0 < a) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ, a ≤ t → t ≤ b →
      ∫ x, |x| ^ k * Real.exp (h * x - t * x ^ 2 / 2) ∂π ≤ C * (1 + |h|) ^ k * Zpart π t h := by
  set A := |mean π|
  set B := |b| * m2 π / 2
  have hB : 0 ≤ B := by have := m2_nonneg π; positivity
  have hlog : 0 ≤ Real.log (k.factorial) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
  set R := 1 + 8 / a + A + B + Real.log (k.factorial)
  have hA : 0 ≤ A := abs_nonneg _
  have h8 : 0 ≤ 8 / a := by positivity
  refine ⟨R ^ k + 1, by positivity, fun t h hat htb => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hpt := fun x => pt_bound a t h x ha hat k A B R (by linarith) (by linarith) (by linarith)
  have hZ := Zpart_pos π t ht h
  have hJ : Real.exp (-(A * |h|) - B) ≤ Zpart π t h := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (jensen_Z π hmom t h ht)
    have h1 : -(A * |h|) ≤ h * mean π := by
      have : |h * mean π| = |h| * A := abs_mul _ _
      have := neg_abs_le (h * mean π); nlinarith
    have h2 : t * m2 π / 2 ≤ B := by
      have := m2_nonneg π
      have : t ≤ |b| := le_trans htb (le_abs_self b)
      have : t * m2 π ≤ |b| * m2 π := mul_le_mul_of_nonneg_right this (m2_nonneg π)
      show t * m2 π / 2 ≤ |b| * m2 π / 2
      linarith
    linarith
  have hint : ∫ x, |x| ^ k * Real.exp (h * x - t * x ^ 2 / 2) ∂π ≤
      ∫ x, (R ^ k * (1 + |h|) ^ k * Real.exp (h * x - t * x ^ 2 / 2) + Real.exp (-(A * |h|) - B)) ∂π :=
    integral_mono (int_abs_e π t ht k h)
    ((((integrable_exp π t ht h).const_mul (R ^ k * (1 + |h|) ^ k))).add (integrable_const _)) hpt
  rw [integral_add ((integrable_exp π t ht h).const_mul _) (integrable_const _),
    integral_const_mul, integral_const] at hint
  simp only [probReal_univ, one_smul, smul_eq_mul, one_mul] at hint
  have h1 : 1 ≤ (1 + |h|) ^ k := one_le_pow₀ (by linarith [abs_nonneg h])
  have : Zpart π t h = ∫ x, Real.exp (h * x - t * x ^ 2 / 2) ∂π := rfl
  rw [← this] at hint
  nlinarith
lemma muPost_bound (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (a b : ℝ)
    (ha : 0 < a) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ, a ≤ t → t ≤ b →
      |muPost π t k h| ≤ C * (1 + |h|) ^ k := by
  obtain ⟨C, hC, hb⟩ := mom_bound π hmom a b ha k
  refine ⟨C, hC, fun t h hat htb => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hZ := Zpart_pos π t ht h
  rw [muPost_eq, ← Zpart_eq, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  refine le_trans ?_ (hb t h hat htb)
  refine le_trans (abs_integral_le_integral_abs) (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_)))
  simp only [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
lemma logZ_bound (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (t h : ℝ)
    (ht : 0 < t) : |Real.log (Zpart π t h)| ≤ h ^ 2 / (2 * t) + |h| * |mean π| + t * m2 π / 2 := by
  have hZ := Zpart_pos π t ht h
  have hup : Zpart π t h ≤ Real.exp (h ^ 2 / (2 * t)) := by
    have := integral_mono (integrable_exp π t ht h) (integrable_const (Real.exp (h ^ 2 / (2 * t))))
      (fun x => Real.exp_le_exp.mpr (quad_le h x t ht))
    simpa [Zpart] using this
  have hlo := jensen_Z π hmom t h ht
  have h1 : Real.log (Zpart π t h) ≤ h ^ 2 / (2 * t) := by
    rw [Real.log_le_iff_le_exp hZ]; exact hup
  have h2 : h * mean π - t * m2 π / 2 ≤ Real.log (Zpart π t h) := by
    rw [Real.le_log_iff_exp_le hZ]; exact hlo
  have h3 : -(|h| * |mean π|) ≤ h * mean π := by
    rw [← abs_mul]; exact neg_abs_le _
  have h4 : 0 ≤ h ^ 2 / (2 * t) := by positivity
  have h5 : 0 ≤ t * m2 π / 2 := by have := m2_nonneg π; positivity
  have h6 : 0 ≤ |h| * |mean π| := by positivity
  rw [abs_le]; constructor <;> linarith
lemma gauss_map (a : ℝ) (v : NNReal) (hv : v ≠ 0) (θ : ℝ) :
    (gaussianReal 0 1).map (fun z => a * θ + Real.sqrt v * z) = gaussianReal (a * θ) v := by
  have e : (fun z => a * θ + Real.sqrt v * z) = (fun y => a * θ + y) ∘ (fun z => Real.sqrt v * z) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · ext; simp [Real.sq_sqrt v.2]
lemma meas_rho (a : ℝ) (v : NNReal) :
    Measurable (fun p : ℝ × ℝ => gaussianPDF (a * p.1) v p.2) := by
  simp only [gaussianPDF_def, gaussianPDFReal_def]
  fun_prop
lemma map_eq_withDensity (π : Measure ℝ) [IsProbabilityMeasure π] (a : ℝ) (v : NNReal) (hv : v ≠ 0) :
    (π.prod (gaussianReal 0 1)).map (fun p => (p.1, a * p.1 + Real.sqrt v * p.2)) =
      (π.prod volume).withDensity (fun p => gaussianPDF (a * p.1) v p.2) := by
  have hT : Measurable (fun p : ℝ × ℝ => (p.1, a * p.1 + Real.sqrt v * p.2)) := by fun_prop
  ext S hS
  rw [Measure.map_apply hT hS, Measure.prod_apply (hT hS), withDensity_apply _ hS,
    ← lintegral_indicator hS, lintegral_prod _ ((meas_rho a v).indicator hS).aemeasurable]
  refine lintegral_congr fun θ => ?_
  have hsl : MeasurableSet (Prod.mk θ ⁻¹' S) := measurable_prodMk_left hS
  have e1 : Prod.mk θ ⁻¹' ((fun p : ℝ × ℝ => (p.1, a * p.1 + Real.sqrt v * p.2)) ⁻¹' S) =
      (fun z => a * θ + Real.sqrt v * z) ⁻¹' (Prod.mk θ ⁻¹' S) := rfl
  rw [e1, ← Measure.map_apply (by fun_prop) hsl, gauss_map a v hv θ, gaussianReal_apply _ hv,
    ← lintegral_indicator hsl]
  rfl
lemma gpdf_split (s : ℝ) (hs : 0 < s) (θ h : ℝ) :
    gaussianPDFReal (s * θ) s.toNNReal h =
      ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-h ^ 2 / (2 * s))) *
        Real.exp (h * θ - s * θ ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp only [Real.coe_toNNReal _ hs.le]
  rw [mul_assoc _ (Real.exp _) _, ← Real.exp_add]
  congr 2
  field_simp
  ring
lemma disint (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (g : ℝ × ℝ → ℝ)
    (hg : Measurable g)
    (hgi : Integrable (fun p : ℝ × ℝ => g (p.1, s * p.1 + Real.sqrt s * p.2)) (π.prod (gaussianReal 0 1))) :
    ∫ p, g (p.1, s * p.1 + Real.sqrt s * p.2) ∂(π.prod (gaussianReal 0 1)) =
      ∫ h, (∫ θ, gaussianPDFReal (s * θ) s.toNNReal h * g (θ, h) ∂π) := by
  set v : NNReal := s.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have hT : Measurable (fun p : ℝ × ℝ => (p.1, s * p.1 + Real.sqrt s * p.2)) := by fun_prop
  have hmap := map_eq_withDensity π s v hv
  have hvs : ((v : NNReal) : ℝ) = s := Real.coe_toNNReal _ hs.le
  rw [hvs] at hmap
  have hlt : ∀ᵐ p ∂(π.prod volume), gaussianPDF (s * p.1) v p.2 < ⊤ :=
    ae_of_all _ fun _ => gaussianPDF_lt_top
  have hint1 : Integrable g ((π.prod (gaussianReal 0 1)).map
      (fun p => (p.1, s * p.1 + Real.sqrt s * p.2))) :=
    (integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).2 hgi
  rw [hmap, integrable_withDensity_iff_integrable_smul' (meas_rho s v) hlt] at hint1
  have hint2 := hint1.swap
  calc ∫ p, g (p.1, s * p.1 + Real.sqrt s * p.2) ∂(π.prod (gaussianReal 0 1))
      = ∫ q, g q ∂((π.prod (gaussianReal 0 1)).map
          (fun p => (p.1, s * p.1 + Real.sqrt s * p.2))) :=
        (integral_map hT.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ q, (gaussianPDF (s * q.1) v q.2).toReal • g q ∂(π.prod volume) := by
        rw [hmap, integral_withDensity_eq_integral_toReal_smul (meas_rho s v) hlt]
    _ = ∫ q, (gaussianPDF (s * q.swap.1) v q.swap.2).toReal • g q.swap ∂(volume.prod π) :=
        (integral_prod_swap _).symm
    _ = ∫ h, (∫ θ, (gaussianPDF (s * θ) v h).toReal • g (θ, h) ∂π) :=
        integral_prod _ hint2
    _ = _ := by simp only [toReal_gaussianPDF, smul_eq_mul]
lemma int_gauss_of_le {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (gaussianReal 0 1)) (D : ℝ) (m : ℕ)
    (hb : ∀ z, |f z| ≤ D * (1 + |z|) ^ m) : Integrable f (gaussianReal 0 1) :=
  Integrable.mono' ((int_one_add_pow _ m (gauss_abs_pow m)).const_mul D) hf
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)
noncomputable def Hf (s : ℝ) (p : ℝ × ℝ) : ℝ := s * p.1 + Real.sqrt s * p.2
lemma measurable_Hf (s : ℝ) : Measurable (Hf s) := by unfold Hf; fun_prop
lemma Hf_pow_le (s : ℝ) (m : ℕ) (p : ℝ × ℝ) :
    (1 + |Hf s p|) ^ m ≤ ((1 + |s|) * (1 + |Real.sqrt s|)) ^ m * P m p := by
  unfold Hf; exact lin_pow_le s (Real.sqrt s) p.1 p.2 m
lemma int_comp_Hf (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (C : ℝ) (L : ℕ) (hb : ∀ h, |φ h| ≤ C * (1 + |h|) ^ L) :
    Integrable (fun p => φ (Hf s p)) (π.prod (gaussianReal 0 1)) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
  refine int_of_le_P π hmom (hφ.comp (measurable_Hf s)).aestronglyMeasurable
    (C * ((1 + |s|) * (1 + |Real.sqrt s|)) ^ L) L fun p => ?_
  calc |φ (Hf s p)| ≤ C * (1 + |Hf s p|) ^ L := hb _
    _ ≤ C * (((1 + |s|) * (1 + |Real.sqrt s|)) ^ L * P L p) :=
        mul_le_mul_of_nonneg_left (Hf_pow_le s L p) hC
    _ = _ := by ring
lemma int_fst_comp_Hf (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (C : ℝ) (L : ℕ) (hb : ∀ h, |φ h| ≤ C * (1 + |h|) ^ L) :
    Integrable (fun p : ℝ × ℝ => p.1 * φ (Hf s p)) (π.prod (gaussianReal 0 1)) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
  refine int_of_le_P π hmom ((measurable_fst.mul (hφ.comp (measurable_Hf s)))).aestronglyMeasurable
    (C * ((1 + |s|) * (1 + |Real.sqrt s|)) ^ L) (1 + L) fun p => ?_
  have h1 : |p.1| ≤ P 1 p := by
    unfold P; simp only [pow_one]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
  rw [abs_mul, P_add]
  calc |p.1| * |φ (Hf s p)| ≤ P 1 p * (C * (((1 + |s|) * (1 + |Real.sqrt s|)) ^ L * P L p)) :=
        mul_le_mul h1 ((hb _).trans (mul_le_mul_of_nonneg_left (Hf_pow_le s L p) hC))
          (abs_nonneg _) (P_nonneg _ _)
    _ = _ := by ring
lemma int_snd_comp_Hf (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (C : ℝ) (L : ℕ) (hb : ∀ h, |φ h| ≤ C * (1 + |h|) ^ L) :
    Integrable (fun p : ℝ × ℝ => p.2 * φ (Hf s p)) (π.prod (gaussianReal 0 1)) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
  refine int_of_le_P π hmom ((measurable_snd.mul (hφ.comp (measurable_Hf s)))).aestronglyMeasurable
    (C * ((1 + |s|) * (1 + |Real.sqrt s|)) ^ L) (1 + L) fun p => ?_
  have h1 : |p.2| ≤ P 1 p := by
    unfold P; simp only [pow_one]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
  rw [abs_mul, P_add]
  calc |p.2| * |φ (Hf s p)| ≤ P 1 p * (C * (((1 + |s|) * (1 + |Real.sqrt s|)) ^ L * P L p)) :=
        mul_le_mul h1 ((hb _).trans (mul_le_mul_of_nonneg_left (Hf_pow_le s L p) hC))
          (abs_nonneg _) (P_nonneg _ _)
    _ = _ := by ring
lemma nishimori (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) {φ : ℝ → ℝ} (hφ : Measurable φ) (C : ℝ) (L : ℕ)
    (hb : ∀ h, |φ h| ≤ C * (1 + |h|) ^ L) :
    ∫ p, p.1 * φ (Hf s p) ∂(π.prod (gaussianReal 0 1)) =
      ∫ p, muPost π s 1 (Hf s p) * φ (Hf s p) ∂(π.prod (gaussianReal 0 1)) := by
  obtain ⟨C1, hC1, hb1⟩ := muPost_bound π hmom s s hs 1
  have hb1' : ∀ h, |muPost π s 1 h| ≤ C1 * (1 + |h|) ^ 1 := fun h => hb1 s h le_rfl le_rfl
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hb 0).trans (by simp))
  have hprod : ∀ h, |muPost π s 1 h * φ h| ≤ (C1 * C) * (1 + |h|) ^ (1 + L) := by
    intro h; rw [abs_mul, pow_add]
    calc |muPost π s 1 h| * |φ h| ≤ (C1 * (1 + |h|) ^ 1) * (C * (1 + |h|) ^ L) :=
          mul_le_mul (hb1' h) (hb h) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hm1 : Measurable (muPost π s 1) := (muPost_cont π s hs 1).measurable
  have i1 := int_fst_comp_Hf π hmom s hφ C L hb
  have i2 := int_comp_Hf π hmom s (hm1.mul hφ) (C1 * C) (1 + L) hprod
  have d1 := disint π s hs (fun q => q.1 * φ q.2) (by fun_prop) i1
  have d2 := disint π s hs (fun q => muPost π s 1 q.2 * φ q.2) (by fun_prop) i2
  simp only [Hf] at d1 d2 ⊢
  rw [d1, d2]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [gpdf_split s hs]
  set c := (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-h ^ 2 / (2 * s))
  have e1 : ∀ θ : ℝ, c * Real.exp (h * θ - s * θ ^ 2 / 2) * (θ * φ h) =
      (c * φ h) * (θ ^ 1 * Real.exp (h * θ - s * θ ^ 2 / 2)) := fun θ => by ring
  have e2 : ∀ θ : ℝ, c * Real.exp (h * θ - s * θ ^ 2 / 2) * (muPost π s 1 h * φ h) =
      (c * φ h * muPost π s 1 h) * (θ ^ 0 * Real.exp (h * θ - s * θ ^ 2 / 2)) := fun θ => by ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul]
  have : muPost π s 1 h * Nm π s 0 h = Nm π s 1 h := by
    rw [muPost_eq]; field_simp [(Nm0_pos π s hs h).ne']
  change c * φ h * Nm π s 1 h = c * φ h * muPost π s 1 h * Nm π s 0 h
  rw [mul_assoc (c * φ h), this]
lemma stein_path (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) {g g' : ℝ → ℝ} (hd : ∀ h, HasDerivAt g (g' h) h) (hg' : Measurable g')
    (C : ℝ) (L : ℕ) (hgb : ∀ h, |g h| ≤ C * (1 + |h|) ^ L) (hg'b : ∀ h, |g' h| ≤ C * (1 + |h|) ^ L) :
    ∫ p, p.2 * g (Hf s p) ∂(π.prod (gaussianReal 0 1)) =
      Real.sqrt s * ∫ p, g' (Hf s p) ∂(π.prod (gaussianReal 0 1)) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun h => (hd h).continuousAt
  have hgm := hgc.measurable
  have hC : 0 ≤ C := le_trans (abs_nonneg _) ((hgb 0).trans (by simp))
  rw [integral_prod _ (int_snd_comp_Hf π hmom s hgm C L hgb),
    integral_prod _ (int_comp_Hf π hmom s hg' C L hg'b), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [Hf]
  set K := ((1 + |s|) * (1 + |Real.sqrt s|)) ^ L * (1 + |θ|) ^ L
  have hK : 0 ≤ K := by positivity
  have hbz : ∀ (φ : ℝ → ℝ), (∀ h, |φ h| ≤ C * (1 + |h|) ^ L) → ∀ z : ℝ,
      |φ (s * θ + Real.sqrt s * z)| ≤ (C * K) * (1 + |z|) ^ L := by
    intro φ hφ z
    have hP : P L (θ, z) = (1 + |θ|) ^ L * (1 + |z|) ^ L := by simp [P, mul_pow]
    have := lin_pow_le s (Real.sqrt s) θ z L
    rw [hP] at this
    calc |φ (s * θ + Real.sqrt s * z)| ≤ C * (1 + |s * θ + Real.sqrt s * z|) ^ L := hφ _
      _ ≤ C * (((1 + |s|) * (1 + |Real.sqrt s|)) ^ L * ((1 + |θ|) ^ L * (1 + |z|) ^ L)) :=
          mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring
  have hf : Integrable (fun z => g (s * θ + Real.sqrt s * z)) (gaussianReal 0 1) :=
    int_gauss_of_le (by fun_prop) (C * K) L (hbz g hgb)
  have hf' : Integrable (fun z => Real.sqrt s * g' (s * θ + Real.sqrt s * z)) (gaussianReal 0 1) :=
    (int_gauss_of_le ((hg'.comp (by fun_prop)).aestronglyMeasurable) (C * K) L (hbz g' hg'b)).const_mul _
  have hxf : Integrable (fun z => z * g (s * θ + Real.sqrt s * z)) (gaussianReal 0 1) := by
    refine int_gauss_of_le (by fun_prop) (C * K) (1 + L) fun z => ?_
    rw [abs_mul, pow_add, pow_one]
    calc |z| * |g (s * θ + Real.sqrt s * z)| ≤ (1 + |z|) * ((C * K) * (1 + |z|) ^ L) :=
          mul_le_mul (by linarith [abs_nonneg z]) (hbz g hgb z) (abs_nonneg _) (by linarith [abs_nonneg z])
      _ = _ := by ring
  have hder : ∀ z, HasDerivAt (fun z => g (s * θ + Real.sqrt s * z))
      (Real.sqrt s * g' (s * θ + Real.sqrt s * z)) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => s * θ + Real.sqrt s * z) (Real.sqrt s) z := by
      simpa using ((hasDerivAt_id z).const_mul (Real.sqrt s)).const_add (s * θ)
    have := (hd (s * θ + Real.sqrt s * z)).comp z h1
    exact this.congr_deriv (by ring)
  have := HighDimProb.RandomProcesses.gaussian_integration_by_parts hder hf hf' hxf
  rw [← this, integral_const_mul]
lemma Ioo_pos {s t : ℝ} (ht : t ∈ Set.Ioo (s / 2) (2 * s)) : 0 < s ∧ 0 < t := by
  obtain ⟨h1, h2⟩ := ht
  constructor <;> linarith
lemma Hf_abs_le (s t : ℝ) (ht : t ∈ Set.Ioo (s / 2) (2 * s)) (p : ℝ × ℝ) :
    |Hf t p| ≤ 2 * s * |p.1| + Real.sqrt (2 * s) * |p.2| := by
  obtain ⟨hs, ht0⟩ := Ioo_pos ht
  have hsq : Real.sqrt t ≤ Real.sqrt (2 * s) := Real.sqrt_le_sqrt ht.2.le
  unfold Hf
  calc |t * p.1 + Real.sqrt t * p.2| ≤ |t * p.1| + |Real.sqrt t * p.2| := abs_add_le _ _
    _ = t * |p.1| + Real.sqrt t * |p.2| := by
        rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ 2 * s * |p.1| + Real.sqrt (2 * s) * |p.2| := by
        gcongr
        exact ht.2.le
lemma Hf_pow_le_ball (s t : ℝ) (ht : t ∈ Set.Ioo (s / 2) (2 * s)) (k : ℕ) (p : ℝ × ℝ) :
    (1 + |Hf t p|) ^ k ≤ ((1 + 2 * s) * (1 + Real.sqrt (2 * s))) ^ k * P k p := by
  obtain ⟨hs, ht0⟩ := Ioo_pos ht
  have h1 := Hf_pow_le t k p
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (P_nonneg _ _))
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_of_pos ht0, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : Real.sqrt t ≤ Real.sqrt (2 * s) := Real.sqrt_le_sqrt ht.2.le
  have : t ≤ 2 * s := ht.2.le
  gcongr
lemma coef_le (s t : ℝ) (ht : t ∈ Set.Ioo (s / 2) (2 * s)) (p : ℝ × ℝ) :
    |p.1 + p.2 / (2 * Real.sqrt t)| ≤ (1 + 1 / Real.sqrt (2 * s)) * P 1 p := by
  obtain ⟨hs, ht0⟩ := Ioo_pos ht
  have h2s : 0 < Real.sqrt (2 * s) := Real.sqrt_pos.mpr (by linarith)
  have h4 : Real.sqrt (2 * s) ≤ 2 * Real.sqrt t := by
    have : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
    rw [← this]; exact Real.sqrt_le_sqrt (by linarith [ht.1])
  have h5 : |p.2| / (2 * Real.sqrt t) ≤ |p.2| / Real.sqrt (2 * s) :=
    div_le_div_of_nonneg_left (abs_nonneg _) h2s h4
  have h6 : |p.1 + p.2 / (2 * Real.sqrt t)| ≤ |p.1| + |p.2| / (2 * Real.sqrt t) := by
    calc _ ≤ |p.1| + |p.2 / (2 * Real.sqrt t)| := abs_add_le _ _
      _ = _ := by rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt t)]
  have ha := abs_nonneg p.1; have hb := abs_nonneg p.2
  have hc : 0 ≤ 1 / Real.sqrt (2 * s) := by positivity
  unfold P; simp only [pow_one]
  have : |p.2| / Real.sqrt (2 * s) = (1 / Real.sqrt (2 * s)) * |p.2| := by ring
  rw [this] at h5
  nlinarith [mul_nonneg ha hb, mul_nonneg hc ha, mul_nonneg hc hb, mul_nonneg hc (mul_nonneg ha hb)]
lemma eb_ball (s t : ℝ) (ht : t ∈ Set.Ioo (s / 2) (2 * s)) (m : ℕ) (x : ℝ) (p : ℝ × ℝ) :
    |x| ^ m * Real.exp (Hf t p * x - t * x ^ 2 / 2) ≤
      (m.factorial : ℝ) * Real.exp ((2 * s * |p.1| + Real.sqrt (2 * s) * |p.2| + 1) ^ 2 / s) := by
  obtain ⟨hs, ht0⟩ := Ioo_pos ht
  refine (key_bound t ht0 m x (Hf t p)).trans ?_
  gcongr
  · exact Hf_abs_le s t ht p
  · linarith [ht.1]
lemma hasDerivAt_exponent (t : ℝ) (ht : 0 < t) (x : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => Hf t p * x - t * x ^ 2 / 2)
      ((p.1 + p.2 / (2 * Real.sqrt t)) * x - x ^ 2 / 2) t := by
  have hsq := Real.hasDerivAt_sqrt (ne_of_gt ht)
  have h1 : HasDerivAt (fun t => Hf t p) (p.1 + p.2 / (2 * Real.sqrt t)) t := by
    unfold Hf
    have := ((hasDerivAt_id' t).mul_const p.1).add (hsq.mul_const p.2)
    exact this.congr_deriv (by field_simp)
  have := (h1.mul_const x).sub (((hasDerivAt_id' t).mul_const (x ^ 2)).div_const 2)
  exact this.congr_deriv (by ring)
lemma path_deriv (π : Measure ℝ) [IsProbabilityMeasure π] (t0 : ℝ) (ht0 : 0 < t0) (j : ℕ)
    (p : ℝ × ℝ) :
    HasDerivAt (fun t => Nm π t j (Hf t p))
      ((p.1 + p.2 / (2 * Real.sqrt t0)) * Nm π t0 (j + 1) (Hf t0 p) -
        Nm π t0 (j + 2) (Hf t0 p) / 2) t0 := by
  have hS : Set.Ioo (t0 / 2) (2 * t0) ∈ nhds t0 := Ioo_mem_nhds (by linarith) (by linarith)
  set K := 2 * t0 * |p.1| + Real.sqrt (2 * t0) * |p.2|
  set EE := Real.exp ((K + 1) ^ 2 / t0)
  have hEE : 0 < EE := Real.exp_pos _
  have hco : 0 ≤ (1 + 1 / Real.sqrt (2 * t0)) * P 1 p := by
    have := P_nonneg 1 p; positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π) (x₀ := t0) hS
    (F := fun t x => x ^ j * Real.exp (Hf t p * x - t * x ^ 2 / 2))
    (F' := fun t x => x ^ j * (((p.1 + p.2 / (2 * Real.sqrt t)) * x - x ^ 2 / 2) *
      Real.exp (Hf t p * x - t * x ^ 2 / 2)))
    (bound := fun _ => (1 + 1 / Real.sqrt (2 * t0)) * P 1 p * (((j + 1).factorial : ℝ) * EE) +
      ((j + 2).factorial : ℝ) * EE / 2)
    (Filter.Eventually.of_forall fun t => (meas_e t (Hf t p) j).aestronglyMeasurable)
    (integrable_e π t0 ht0 j (Hf t0 p)) (by fun_prop)
    (ae_of_all _ fun x t ht => ?_) (integrable_const _) (ae_of_all _ fun x t ht => ?_)
  · refine key.2.congr_deriv ?_
    set c := p.1 + p.2 / (2 * Real.sqrt t0)
    have e : ∀ x : ℝ, x ^ j * ((c * x - x ^ 2 / 2) * Real.exp (Hf t0 p * x - t0 * x ^ 2 / 2)) =
        c * (x ^ (j + 1) * Real.exp (Hf t0 p * x - t0 * x ^ 2 / 2)) -
          (x ^ (j + 2) * Real.exp (Hf t0 p * x - t0 * x ^ 2 / 2)) / 2 := fun x => by ring
    simp only [e]
    rw [integral_sub ((integrable_e π t0 ht0 _ _).const_mul c)
      ((integrable_e π t0 ht0 _ _).div_const 2), integral_const_mul, integral_div]
    rfl
  · 
    set c := p.1 + p.2 / (2 * Real.sqrt t)
    set e := Real.exp (Hf t p * x - t * x ^ 2 / 2)
    have he : 0 < e := Real.exp_pos _
    have hc := coef_le t0 t ht p
    have e1 := eb_ball t0 t ht (j + 1) x p
    have e2 := eb_ball t0 t ht (j + 2) x p
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos he]
    have hcx : |c * x - x ^ 2 / 2| ≤ |c| * |x| + |x| ^ 2 / 2 := by
      calc |c * x - x ^ 2 / 2| ≤ |c * x| + |x ^ 2 / 2| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_div, abs_pow]; norm_num
    have hx := abs_nonneg x
    calc |x| ^ j * (|c * x - x ^ 2 / 2| * e)
        ≤ |x| ^ j * ((|c| * |x| + |x| ^ 2 / 2) * e) := by gcongr
      _ = |c| * (|x| ^ (j + 1) * e) + (|x| ^ (j + 2) * e) / 2 := by ring
      _ ≤ (1 + 1 / Real.sqrt (2 * t0)) * P 1 p * (((j + 1).factorial : ℝ) * EE) +
          ((j + 2).factorial : ℝ) * EE / 2 := by
        gcongr
  · 
    obtain ⟨_, ht'⟩ := Ioo_pos ht
    have := ((hasDerivAt_exponent t ht' x p).exp).const_mul (x ^ j)
    exact this.congr_deriv (by ring)
def PB (φ : ℝ → ℝ) : Prop := ∃ C : ℝ, ∃ L : ℕ, ∀ h, |φ h| ≤ C * (1 + |h|) ^ L
lemma PB.add {φ ψ : ℝ → ℝ} (h1 : PB φ) (h2 : PB ψ) : PB (fun h => φ h + ψ h) := by
  obtain ⟨C1, L1, b1⟩ := h1; obtain ⟨C2, L2, b2⟩ := h2
  have hC1 : 0 ≤ C1 := le_trans (abs_nonneg _) ((b1 0).trans (by simp))
  have hC2 : 0 ≤ C2 := le_trans (abs_nonneg _) ((b2 0).trans (by simp))
  refine ⟨C1 + C2, L1 + L2, fun h => ?_⟩
  have hu : 1 ≤ 1 + |h| := by linarith [abs_nonneg h]
  have e1 : (1 + |h|) ^ L1 ≤ (1 + |h|) ^ (L1 + L2) := pow_le_pow_right₀ hu (by omega)
  have e2 : (1 + |h|) ^ L2 ≤ (1 + |h|) ^ (L1 + L2) := pow_le_pow_right₀ hu (by omega)
  calc |φ h + ψ h| ≤ |φ h| + |ψ h| := abs_add_le _ _
    _ ≤ C1 * (1 + |h|) ^ (L1 + L2) + C2 * (1 + |h|) ^ (L1 + L2) := by
        gcongr
        · exact (b1 h).trans (mul_le_mul_of_nonneg_left e1 hC1)
        · exact (b2 h).trans (mul_le_mul_of_nonneg_left e2 hC2)
    _ = _ := by ring
lemma PB.mul {φ ψ : ℝ → ℝ} (h1 : PB φ) (h2 : PB ψ) : PB (fun h => φ h * ψ h) := by
  obtain ⟨C1, L1, b1⟩ := h1; obtain ⟨C2, L2, b2⟩ := h2
  have hC1 : 0 ≤ C1 := le_trans (abs_nonneg _) ((b1 0).trans (by simp))
  refine ⟨C1 * C2, L1 + L2, fun h => ?_⟩
  rw [abs_mul, pow_add]
  calc |φ h| * |ψ h| ≤ (C1 * (1 + |h|) ^ L1) * (C2 * (1 + |h|) ^ L2) :=
        mul_le_mul (b1 h) (b2 h) (abs_nonneg _) (by positivity)
    _ = _ := by ring
lemma PB.const (c : ℝ) : PB (fun _ => c) := ⟨|c|, 0, fun h => by simp⟩
lemma PB.const_mul {φ : ℝ → ℝ} (c : ℝ) (h1 : PB φ) : PB (fun h => c * φ h) := (PB.const c).mul h1
lemma PB.sub {φ ψ : ℝ → ℝ} (h1 : PB φ) (h2 : PB ψ) : PB (fun h => φ h - ψ h) := by
  have := h1.add (PB.const_mul (-1) h2)
  simpa [sub_eq_add_neg] using this
lemma PB.common {φ ψ : ℝ → ℝ} (h1 : PB φ) (h2 : PB ψ) :
    ∃ C : ℝ, ∃ L : ℕ, (∀ h, |φ h| ≤ C * (1 + |h|) ^ L) ∧ (∀ h, |ψ h| ≤ C * (1 + |h|) ^ L) := by
  obtain ⟨C1, L1, b1⟩ := h1; obtain ⟨C2, L2, b2⟩ := h2
  have hC1 : 0 ≤ C1 := le_trans (abs_nonneg _) ((b1 0).trans (by simp))
  have hC2 : 0 ≤ C2 := le_trans (abs_nonneg _) ((b2 0).trans (by simp))
  refine ⟨C1 + C2, L1 + L2, fun h => ?_, fun h => ?_⟩
  · have hu : 1 ≤ 1 + |h| := by linarith [abs_nonneg h]
    have e1 : (1 + |h|) ^ L1 ≤ (1 + |h|) ^ (L1 + L2) := pow_le_pow_right₀ hu (by omega)
    have := pow_nonneg (show (0:ℝ) ≤ 1 + |h| by linarith) (L1 + L2)
    calc |φ h| ≤ C1 * (1 + |h|) ^ (L1 + L2) := (b1 h).trans (mul_le_mul_of_nonneg_left e1 hC1)
      _ ≤ _ := by nlinarith
  · have hu : 1 ≤ 1 + |h| := by linarith [abs_nonneg h]
    have e2 : (1 + |h|) ^ L2 ≤ (1 + |h|) ^ (L1 + L2) := pow_le_pow_right₀ hu (by omega)
    have := pow_nonneg (show (0:ℝ) ≤ 1 + |h| by linarith) (L1 + L2)
    calc |ψ h| ≤ C2 * (1 + |h|) ^ (L1 + L2) := (b2 h).trans (mul_le_mul_of_nonneg_left e2 hC2)
      _ ≤ _ := by nlinarith
lemma muPost_PB (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) (k : ℕ) : PB (muPost π s k) := by
  obtain ⟨C, _, hb⟩ := muPost_bound π hmom s s hs k
  exact ⟨C, k, fun h => hb s h le_rfl le_rfl⟩
lemma int_PB (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hb : PB φ) :
    Integrable (fun p => φ (Hf s p)) (π.prod (gaussianReal 0 1)) := by
  obtain ⟨C, L, b⟩ := hb; exact int_comp_Hf π hmom s hφ C L b
lemma int_fst_PB (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hb : PB φ) :
    Integrable (fun p : ℝ × ℝ => p.1 * φ (Hf s p)) (π.prod (gaussianReal 0 1)) := by
  obtain ⟨C, L, b⟩ := hb; exact int_fst_comp_Hf π hmom s hφ C L b
lemma int_snd_PB (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hb : PB φ) :
    Integrable (fun p : ℝ × ℝ => p.2 * φ (Hf s p)) (π.prod (gaussianReal 0 1)) := by
  obtain ⟨C, L, b⟩ := hb; exact int_snd_comp_Hf π hmom s hφ C L b
lemma nishimori_PB (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) {φ : ℝ → ℝ} (hφ : Measurable φ) (hb : PB φ) :
    ∫ p, p.1 * φ (Hf s p) ∂(π.prod (gaussianReal 0 1)) =
      ∫ p, muPost π s 1 (Hf s p) * φ (Hf s p) ∂(π.prod (gaussianReal 0 1)) := by
  obtain ⟨C, L, b⟩ := hb; exact nishimori π hmom s hs hφ C L b
lemma stein_PB (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) {g g' : ℝ → ℝ} (hd : ∀ h, HasDerivAt g (g' h) h) (hg' : Measurable g')
    (hb : PB g) (hb' : PB g') :
    ∫ p, p.2 * g (Hf s p) ∂(π.prod (gaussianReal 0 1)) =
      Real.sqrt s * ∫ p, g' (Hf s p) ∂(π.prod (gaussianReal 0 1)) := by
  obtain ⟨C, L, b, b'⟩ := hb.common hb'
  exact stein_path π hmom s hs hd hg' C L b b'
lemma integral_lin3 {μ : Measure (ℝ × ℝ)} {f g k : ℝ × ℝ → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hk : Integrable k μ) (b c : ℝ) :
    ∫ x, (f x + b * g x - c * k x) ∂μ = (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) - c * ∫ x, k x ∂μ := by
  have i1 : Integrable (fun x => f x + b * g x) μ := hf.add (hg.const_mul b)
  have i2 : Integrable (fun x => c * k x) μ := hk.const_mul c
  have i3 : Integrable (fun x => b * g x) μ := hg.const_mul b
  rw [integral_sub i1 i2, integral_add hf i3, integral_const_mul, integral_const_mul]
noncomputable def Phi (π : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ p, Real.log (Zpart π t (Hf t p)) ∂(π.prod (gaussianReal 0 1))
noncomputable def D1 (π : Measure ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 + p.2 / (2 * Real.sqrt t)) * muPost π t 1 (Hf t p) - muPost π t 2 (Hf t p) / 2
lemma logZ_path_deriv (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) (ht : 0 < t) (p : ℝ × ℝ) :
    HasDerivAt (fun t => Real.log (Zpart π t (Hf t p))) (D1 π t p) t := by
  have e : (fun t => Real.log (Zpart π t (Hf t p))) = fun t => Real.log (Nm π t 0 (Hf t p)) := by
    funext t; rw [Zpart_eq]
  rw [e]
  have h0 := Nm0_pos π t ht (Hf t p)
  have := (path_deriv π t ht 0 p).log h0.ne'
  refine this.congr_deriv ?_
  simp only [D1, muPost_eq, zero_add]
  field_simp
lemma mu_ball_bound (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioo (s / 2) (2 * s), ∀ p : ℝ × ℝ,
      |muPost π t k (Hf t p)| ≤ C * (((1 + 2 * s) * (1 + Real.sqrt (2 * s))) * P 1 p) ^ k := by
  obtain ⟨C, hC, hb⟩ := muPost_bound π hmom (s / 2) (2 * s) (by linarith) k
  refine ⟨C, hC, fun t ht p => ?_⟩
  refine (hb t _ ht.1.le ht.2.le).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have := Hf_pow_le_ball s t ht 1 p
  simp only [pow_one] at this
  exact pow_le_pow_left₀ (by positivity) this k
lemma P_pow (m : ℕ) (p : ℝ × ℝ) : P 1 p ^ m = P m p := by unfold P; rw [pow_one]
lemma c0_ge (s : ℝ) (hs : 0 < s) : 1 ≤ (1 + 2 * s) * (1 + Real.sqrt (2 * s)) := by
  have := Real.sqrt_nonneg (2 * s); nlinarith
lemma Phi_hasDerivAt (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) : HasDerivAt (Phi π) (∫ p, D1 π s p ∂(π.prod (gaussianReal 0 1))) s := by
  have hS : Set.Ioo (s / 2) (2 * s) ∈ nhds s := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨C1, hC1, b1⟩ := mu_ball_bound π hmom s hs 1
  obtain ⟨C2, hC2, b2⟩ := mu_ball_bound π hmom s hs 2
  set c0 := (1 + 2 * s) * (1 + Real.sqrt (2 * s))
  have hc0 := c0_ge s hs
  set Kc := 1 + 1 / Real.sqrt (2 * s)
  have hKc : 0 ≤ Kc := by positivity
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π.prod (gaussianReal 0 1))
    (x₀ := s) hS
    (F := fun t p => Real.log (Zpart π t (Hf t p))) (F' := fun t p => D1 π t p)
    (bound := fun p => (Kc * C1 + C2 / 2) * (c0 ^ 2 * P 2 p)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · filter_upwards [hS] with t ht
    obtain ⟨_, ht0⟩ := Ioo_pos ht
    exact (Real.measurable_log.comp ((Zpart_cont π t ht0).measurable.comp
      (measurable_Hf t))).aestronglyMeasurable
  · refine int_comp_Hf π hmom s (φ := fun h => Real.log (Zpart π s h))
      (Real.measurable_log.comp (Zpart_cont π s hs).measurable)
      (1 / (2 * s) + |mean π| + s * m2 π / 2) 2 fun h => ?_
    have hl := logZ_bound π hmom s h hs
    have hm := m2_nonneg π
    have h1 : h ^ 2 ≤ (1 + |h|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have h2 : |h| ≤ (1 + |h|) ^ 2 := by nlinarith [abs_nonneg h]
    have h3 : 1 ≤ (1 + |h|) ^ 2 := by nlinarith [abs_nonneg h]
    have e1 : h ^ 2 / (2 * s) = (1 / (2 * s)) * h ^ 2 := by ring
    rw [e1] at hl
    have : 0 ≤ 1 / (2 * s) := by positivity
    have := abs_nonneg (mean π)
    have : 0 ≤ s * m2 π / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 * s) by positivity),
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (mean π)),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ s * m2 π / 2 by positivity)]
  · have hm1 := (muPost_cont π s hs 1).measurable
    have hm2 := (muPost_cont π s hs 2).measurable
    have hH := measurable_Hf s
    unfold D1
    exact (((measurable_fst.add (measurable_snd.div_const _)).mul (hm1.comp hH)).sub
      ((hm2.comp hH).div_const 2)).aestronglyMeasurable
  · refine ae_of_all _ fun p t ht => ?_
    have hc := coef_le s t ht p
    have e1 := b1 t ht p
    have e2 := b2 t ht p
    have hP1 : P 1 p ≤ c0 * P 1 p := le_mul_of_one_le_left (P_nonneg _ _) hc0
    have hc' : |p.1 + p.2 / (2 * Real.sqrt t)| ≤ Kc * (c0 * P 1 p) :=
      hc.trans (mul_le_mul_of_nonneg_left hP1 hKc)
    rw [Real.norm_eq_abs]
    unfold D1
    have hw : 0 ≤ c0 * P 1 p := by have := P_nonneg 1 p; positivity
    calc |(p.1 + p.2 / (2 * Real.sqrt t)) * muPost π t 1 (Hf t p) - muPost π t 2 (Hf t p) / 2|
        ≤ |p.1 + p.2 / (2 * Real.sqrt t)| * |muPost π t 1 (Hf t p)| +
            |muPost π t 2 (Hf t p)| / 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_div]; norm_num
      _ ≤ (Kc * (c0 * P 1 p)) * (C1 * (c0 * P 1 p) ^ 1) + (C2 * (c0 * P 1 p) ^ 2) / 2 := by
          gcongr
      _ = (Kc * C1 + C2 / 2) * (c0 ^ 2 * P 1 p ^ 2) := by ring
      _ = _ := by rw [P_pow]
  · refine ((intP π hmom 2).const_mul ((Kc * C1 + C2 / 2) * c0 ^ 2)).congr
      (ae_of_all _ fun p => ?_)
    simp only; ring
  · refine ae_of_all _ fun p t ht => ?_
    obtain ⟨_, ht0⟩ := Ioo_pos ht
    exact logZ_path_deriv π t ht0 p
lemma int_D1 (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) : ∫ p, D1 π s p ∂(π.prod (gaussianReal 0 1)) =
      (∫ p, (muPost π s 1 (Hf s p)) ^ 2 ∂(π.prod (gaussianReal 0 1))) / 2 := by
  have m1 := (muPost_cont π s hs 1).measurable
  have m2' := (muPost_cont π s hs 2).measurable
  have p1 := muPost_PB π hmom s hs 1
  have p2 := muPost_PB π hmom s hs 2
  have e : ∀ p : ℝ × ℝ, D1 π s p = p.1 * muPost π s 1 (Hf s p) +
      (1 / (2 * Real.sqrt s)) * (p.2 * muPost π s 1 (Hf s p)) - (1 / 2) * muPost π s 2 (Hf s p) := by
    intro p; unfold D1; ring
  simp only [e]
  rw [integral_lin3 (int_fst_PB π hmom s m1 p1) (int_snd_PB π hmom s m1 p1) (int_PB π hmom s m2' p2)]
  rw [nishimori_PB π hmom s hs m1 p1]
  have hd : ∀ h, HasDerivAt (muPost π s 1)
      ((fun h => muPost π s 2 h - muPost π s 1 h * muPost π s 1 h) h) h :=
    fun h => muPost_hasDerivAt π s hs 1 h
  rw [stein_PB π hmom s hs hd (m2'.sub (m1.mul m1)) p1 (p2.sub (p1.mul p1))]
  have iA : Integrable (fun p => muPost π s 2 (Hf s p)) (π.prod (gaussianReal 0 1)) :=
    int_PB π hmom s m2' p2
  have iB : Integrable (fun p => muPost π s 1 (Hf s p) * muPost π s 1 (Hf s p))
      (π.prod (gaussianReal 0 1)) := int_PB π hmom s (m1.mul m1) (p1.mul p1)
  rw [integral_sub iA iB]
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  simp only [pow_two]
  field_simp
  ring
lemma gpdf_split1 (t : ℝ) (ht : 0 < t) (θ y : ℝ) :
    gaussianPDFReal (Real.sqrt t * θ) 1 y =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) *
        Real.exp (Real.sqrt t * y * θ - t * θ ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  rw [mul_assoc _ (Real.exp _) _, ← Real.exp_add]
  congr 2
  have h2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  linear_combination (-θ ^ 2 / 2) * h2
lemma chanJoint_eq (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) :
    chanJoint π t = (π.prod volume).withDensity (fun p => gaussianPDF (Real.sqrt t * p.1) 1 p.2) := by
  have := map_eq_withDensity π (Real.sqrt t) 1 one_ne_zero
  simp only [NNReal.coe_one, Real.sqrt_one, one_mul] at this
  exact this
noncomputable def qd (π : Measure ℝ) (t y : ℝ) : ℝ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) * Zpart π t (Real.sqrt t * y)
noncomputable def rd (π : Measure ℝ) (t : ℝ) (p : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (Real.sqrt t * p.2 * p.1 - t * p.1 ^ 2 / 2) / Zpart π t (Real.sqrt t * p.2))
lemma qd_pos (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) (ht : 0 < t) (y : ℝ) : 0 < qd π t y := by
  unfold qd
  have := Zpart_pos π t ht (Real.sqrt t * y)
  have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity
lemma meas_qd (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) (ht : 0 < t) :
    Measurable (fun y => ENNReal.ofReal (qd π t y)) := by
  unfold qd
  exact Measurable.ennreal_ofReal (Measurable.mul (by fun_prop)
    ((Zpart_cont π t ht).measurable.comp (by fun_prop)))
lemma meas_rd (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) (ht : 0 < t) :
    Measurable (rd π t) := by
  unfold rd
  exact Measurable.ennreal_ofReal (Measurable.div (by fun_prop)
    ((Zpart_cont π t ht).measurable.comp (by fun_prop)))
lemma lint_rho (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) (ht : 0 < t) (y : ℝ) :
    ∫⁻ θ, gaussianPDF (Real.sqrt t * θ) 1 y ∂π = ENNReal.ofReal (qd π t y) := by
  simp only [gaussianPDF_def, gpdf_split1 t ht]
  have hint : Integrable (fun θ => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) *
      Real.exp (Real.sqrt t * y * θ - t * θ ^ 2 / 2)) π :=
    (integrable_exp π t ht (Real.sqrt t * y)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ => by positivity),
    integral_const_mul]
  rfl
lemma marg_eq (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) (ht : 0 < t) :
    (chanJoint π t).map Prod.snd = volume.withDensity (fun y => ENNReal.ofReal (qd π t y)) := by
  ext S hS
  have hS' : MeasurableSet (Prod.snd ⁻¹' S : Set (ℝ × ℝ)) := measurable_snd hS
  have hind := (meas_rho (Real.sqrt t) 1).indicator hS'
  have hsw := lintegral_lintegral_swap (μ := π) (ν := volume)
    (f := fun x y => (Prod.snd ⁻¹' S).indicator
      (fun p : ℝ × ℝ => gaussianPDF (Real.sqrt t * p.1) 1 p.2) (x, y)) (by exact hind.aemeasurable)
  rw [Measure.map_apply measurable_snd hS, chanJoint_eq π t, withDensity_apply _ hS',
    withDensity_apply _ hS, ← lintegral_indicator hS', lintegral_prod _ hind.aemeasurable,
    hsw, ← lintegral_indicator hS]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, ← lint_rho π t ht y]
    refine lintegral_congr fun θ => ?_
    rw [Set.indicator_of_mem (show (θ, y) ∈ Prod.snd ⁻¹' S from hy)]
  · rw [Set.indicator_of_notMem hy]
    refine (lintegral_congr fun θ => ?_).trans lintegral_zero
    rw [Set.indicator_of_notMem (show (θ, y) ∉ Prod.snd ⁻¹' S from hy)]
lemma chanJoint_eq_rd (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) (ht : 0 < t) :
    chanJoint π t = (π.prod ((chanJoint π t).map Prod.snd)).withDensity (rd π t) := by
  have hf : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (qd π t z.2)) :=
    (meas_qd π t ht).comp measurable_snd
  rw [marg_eq π t ht, prod_withDensity_right (meas_qd π t ht),
    ← withDensity_mul _ hf (meas_rd π t ht), chanJoint_eq π t]
  congr 1
  funext p
  simp only [Pi.mul_apply, rd, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (qd_pos π t ht p.2).le]
  congr 1
  rw [gpdf_split1 t ht]
  unfold qd
  have := (Zpart_pos π t ht (Real.sqrt t * p.2)).ne'
  have h' : Zpart π t (p.2 * Real.sqrt t) ≠ 0 := by rw [mul_comm]; exact this
  field_simp
  try rw [div_self h']
lemma int_logZ (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (s : ℝ)
    (hs : 0 < s) : Integrable (fun p => Real.log (Zpart π s (Hf s p))) (π.prod (gaussianReal 0 1)) := by
  refine int_comp_Hf π hmom s (φ := fun h => Real.log (Zpart π s h))
    (Real.measurable_log.comp (Zpart_cont π s hs).measurable)
    (1 / (2 * s) + |mean π| + s * m2 π / 2) 2 fun h => ?_
  have hl := logZ_bound π hmom s h hs
  have hm := m2_nonneg π
  have h1 : h ^ 2 ≤ (1 + |h|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have h2 : |h| ≤ (1 + |h|) ^ 2 := by nlinarith [abs_nonneg h]
  have h3 : 1 ≤ (1 + |h|) ^ 2 := by nlinarith [abs_nonneg h]
  have e1 : h ^ 2 / (2 * s) = (1 / (2 * s)) * h ^ 2 := by ring
  rw [e1] at hl
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 * s) by positivity),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg (mean π)),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ s * m2 π / 2 by positivity)]
lemma MI_formula (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π) (t : ℝ)
    (ht : 0 < t) : MI π t = t * m2 π / 2 - Phi π t := by
  have hJ := chanJoint_eq_rd π t ht
  unfold MI
  set Q := (chanJoint π t).map Prod.snd with hQ
  have : IsProbabilityMeasure (chanJoint π t) := by
    unfold chanJoint; exact Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hac : chanJoint π t ≪ π.prod Q := by
    rw [hJ]; exact withDensity_absolutelyContinuous _ _
  have hrn : (chanJoint π t).rnDeriv (π.prod Q) =ᵐ[π.prod Q] rd π t := by
    rw [hJ]; exact Measure.rnDeriv_withDensity _ (meas_rd π t ht)
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp [measure_univ])]
  have hllr : llr (chanJoint π t) (π.prod Q) =ᵐ[chanJoint π t] fun p =>
      Real.sqrt t * p.2 * p.1 - t * p.1 ^ 2 / 2 - Real.log (Zpart π t (Real.sqrt t * p.2)) := by
    filter_upwards [hac.ae_le hrn] with p hp
    have hZ := Zpart_pos π t ht (Real.sqrt t * p.2)
    rw [llr_def]
    simp only
    rw [hp, rd, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le),
      Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  rw [integral_congr_ae hllr]
  have hfm : Measurable (fun p : ℝ × ℝ =>
      Real.sqrt t * p.2 * p.1 - t * p.1 ^ 2 / 2 - Real.log (Zpart π t (Real.sqrt t * p.2))) :=
    (by fun_prop : Measurable (fun p : ℝ × ℝ => Real.sqrt t * p.2 * p.1 - t * p.1 ^ 2 / 2)).sub
      (Real.measurable_log.comp ((Zpart_cont π t ht).measurable.comp (by fun_prop)))
  have hmap : chanJoint π t = (π.prod (gaussianReal 0 1)).map
      (fun p => (p.1, Real.sqrt t * p.1 + p.2)) := rfl
  rw [hmap, integral_map (by fun_prop) hfm.aestronglyMeasurable]
  have h2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have e : ∀ p : ℝ × ℝ, Real.sqrt t * (Real.sqrt t * p.1 + p.2) * p.1 - t * p.1 ^ 2 / 2 -
      Real.log (Zpart π t (Real.sqrt t * (Real.sqrt t * p.1 + p.2))) =
      t / 2 * p.1 ^ 2 + Real.sqrt t * (p.1 * p.2) - 1 * Real.log (Zpart π t (Hf t p)) := by
    intro p
    have : Real.sqrt t * (Real.sqrt t * p.1 + p.2) = Hf t p := by
      unfold Hf; linear_combination p.1 * h2
    rw [this]
    unfold Hf
    ring
  simp only [e]
  have i1 : Integrable (fun p : ℝ × ℝ => t / 2 * p.1 ^ 2) (π.prod (gaussianReal 0 1)) :=
    ((int_x2 π hmom).comp_fst (gaussianReal 0 1)).const_mul _
  have igz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (gauss_abs_pow 1).mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun z => by simp)
  have i2 : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (π.prod (gaussianReal 0 1)) :=
    (int_x π hmom).mul_prod igz
  rw [integral_lin3 i1 i2 (int_logZ π hmom t ht), integral_const_mul]
  have e1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(π.prod (gaussianReal 0 1)) = m2 π := by
    have := integral_prod_mul (μ := π) (ν := gaussianReal 0 1) (fun x : ℝ => x ^ 2) (fun _ => (1:ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    rw [this]; rfl
  have e2 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(π.prod (gaussianReal 0 1)) = 0 := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun z : ℝ => z), integral_id_gaussianReal, mul_zero]
  rw [e1, e2]
  unfold Phi
  ring
lemma mi_main (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s) : HasDerivAt (MI π) ((m2 π - scalarF π s) / 2) s := by
  have hev : MI π =ᶠ[nhds s] fun t => t * m2 π / 2 - Phi π t := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact MI_formula π hmom t ht
  have hd := (((hasDerivAt_id' s).mul_const (m2 π)).div_const 2).sub (Phi_hasDerivAt π hmom s hs)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [int_D1 π hmom s hs]
  unfold scalarF
  rw [if_neg hs.ne', eta_eq]
  simp only [Hf]
  ring
end AMPLD_FS1
open AMPLowDeg.RankOne AMPLD_FS1
theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s) : HasDerivAt (MI π) ((m2 π - scalarF π s) / 2) s :=
  mi_main π hmom s hs
