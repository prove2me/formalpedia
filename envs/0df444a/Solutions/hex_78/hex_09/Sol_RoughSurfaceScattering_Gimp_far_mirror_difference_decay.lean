-- Prove2me | solution 1 for RoughSurfaceScattering.Gimp_far_mirror_difference_decay
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T01:56:40.748154+00:00
-- url     : https://prove2.me/submissions/9e9e948c-8a03-4f54-acc1-0b957a363310

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay

open MeasureTheory Complex
open scoped ContDiff
open RoughSurfaceScattering

namespace GCD

/-- weight `w(t) = t^{-1/2} / (t - 2i)^{1/2}` -/
noncomputable def w (t : ℝ) : ℂ :=
  ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ))

noncomputable def F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (t : ℝ) : ℂ :=
  w t * ((t ^ n : ℝ) : ℂ) * ((Real.exp (-k * q.1 * t) : ℝ) : ℂ) * (((t : ℂ) - I * q.2)⁻¹) ^ m

noncomputable def L (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) : ℂ := ∫ t in Set.Ioi (0 : ℝ), F k n m q t

lemma ne_two (t : ℝ) : (t : ℂ) - 2 * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

lemma norm_w_le (t : ℝ) (ht : 0 < t) : ‖w t‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
  unfold w
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
    norm_cpow_of_ne_zero (ne_two t)]
  have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [him, hre, mul_zero, Real.exp_zero, div_one]
  have h2 : (2 : ℝ) ≤ ‖(t : ℂ) - 2 * I‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) - 2 * I)
    simpa using this
  have h1 : (1 : ℝ) ≤ ‖(t : ℂ) - 2 * I‖ ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  have hp : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
  nlinarith

lemma ne_a (t a : ℝ) (ha : 0 < a) : (t : ℂ) - I * a ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma norm_inv_le (t a : ℝ) (ha : 0 < a) : ‖((t : ℂ) - I * a)⁻¹‖ ≤ a⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ ha
  have := Complex.abs_im_le_norm ((t : ℂ) - I * a)
  simp at this
  rw [abs_of_pos ha] at this
  exact this

lemma norm_F_le (k : ℝ) (hk : 0 < k) (n m : ℕ) (q : ℝ × ℝ) (r1 a1 : ℝ) (ha1 : 0 < a1)
    (hq1 : r1 ≤ q.1) (hq2 : a1 ≤ q.2) (t : ℝ) (ht : 0 < t) :
    ‖F k n m q t‖ ≤ a1⁻¹ ^ m * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t)) := by
  unfold F
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht n), abs_of_pos (Real.exp_pos _)]
  have hw := norm_w_le t ht
  have hi : ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m ≤ a1⁻¹ ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_inv_le t q.2 (by linarith)).trans
      (inv_anti₀ ha1 hq2)) m
  have he : Real.exp (-k * q.1 * t) ≤ Real.exp (-(k * r1) * t) := by
    apply Real.exp_le_exp.2
    have : k * r1 * t ≤ k * q.1 * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact mul_le_mul_of_nonneg_left hq1 hk.le
    linarith
  have hpow : t ^ ((n : ℝ) - 1 / 2) = t ^ (-(1 / 2 : ℝ)) * t ^ n := by
    rw [show (n : ℝ) - 1 / 2 = -(1 / 2) + n by ring, Real.rpow_add ht, Real.rpow_natCast]
  rw [hpow]
  have h0 : 0 ≤ ‖w t‖ := norm_nonneg _
  have h3 : 0 ≤ ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m := by positivity
  have h4 : 0 ≤ t ^ n := by positivity
  calc ‖w t‖ * t ^ n * Real.exp (-k * q.1 * t) * ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m
      ≤ t ^ (-(1 / 2 : ℝ)) * t ^ n * Real.exp (-(k * r1) * t) * a1⁻¹ ^ m := by
        gcongr
    _ = _ := by ring


/-- the `q`-derivative of the integrand -/
noncomputable def F' (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(k : ℂ) * F k (n + 1) m q t) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m * F k n (m + 1) q t)

lemma hasDerivAt_exp_part (k t s : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.exp (-k * s * t) : ℝ) : ℂ))
      (((Real.exp (-k * s * t) : ℝ) : ℂ) * ((-k * t : ℝ) : ℂ)) s := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (-k * s * t)) (Real.exp (-k * s * t) * (-k * t)) s := by
    have := (((hasDerivAt_id' s).const_mul (-k)).mul_const t).exp
    simpa using this
  have := h.ofReal_comp
  simpa using this

lemma hasDerivAt_inv_part (t s : ℝ) (hs : 0 < s) (m : ℕ) :
    HasDerivAt (fun s : ℝ => (((t : ℂ) - I * s)⁻¹) ^ m)
      (I * m * (((t : ℂ) - I * s)⁻¹) ^ (m + 1)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) - I * s) (-I) s := by
    have := ((hasDerivAt_id s).ofReal_comp).const_mul I
    simpa using this.const_sub (t : ℂ)
  have hne := ne_a t s hs
  have h2 : HasDerivAt (fun s : ℝ => ((t : ℂ) - I * s)⁻¹) (- -I / ((t : ℂ) - I * s) ^ 2) s :=
    h1.inv hne
  have h3 : HasDerivAt (fun s : ℝ => (((t : ℂ) - I * s)⁻¹) ^ m)
      (m * (((t : ℂ) - I * s)⁻¹) ^ (m - 1) * (- -I / ((t : ℂ) - I * s) ^ 2)) s := h2.pow m
  convert h3 using 1
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [div_eq_mul_inv, ← inv_pow]
    push_cast
    ring

lemma hasFDerivAt_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) (t : ℝ) (ht : 0 < t) :
    HasFDerivAt (fun q => F k n m q t) (F' k n m q t) q := by
  set c : ℂ := w t * ((t ^ n : ℝ) : ℂ) with hc
  have he : HasFDerivAt (fun q : ℝ × ℝ => ((Real.exp (-k * q.1 * t) : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (((Real.exp (-k * q.1 * t) : ℝ) : ℂ) * ((-k * t : ℝ) : ℂ))) q := by
    have := (hasDerivAt_exp_part k t q.1).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))
    exact this.congr_fderiv (by ext <;> simp)
  have hi : HasFDerivAt (fun q : ℝ × ℝ => (((t : ℂ) - I * q.2)⁻¹) ^ m)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (I * m * (((t : ℂ) - I * q.2)⁻¹) ^ (m + 1))) q := by
    have := (hasDerivAt_inv_part t q.2 hq m).hasFDerivAt.comp q (hasFDerivAt_snd (p := q))
    exact this.congr_fderiv (by ext <;> simp)
  have hprod := (he.const_mul c).mul hi
  unfold F'
  refine hprod.congr_fderiv ?_
  ext
  · simp [F, hc]; push_cast; ring
  · simp [F, hc]; push_cast; ring


lemma continuousOn_w : ContinuousOn w (Set.Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  apply ContinuousAt.continuousWithinAt
  unfold w
  have h1 : ContinuousAt (fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const t _ (Or.inl ht'.ne'))
  have hsl : ((t : ℂ) - 2 * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp
  have h2 : ContinuousAt (fun t : ℝ => ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) t :=
    (continuousAt_cpow_const hsl).comp (f := fun t : ℝ => (t : ℂ) - 2 * I) (by fun_prop)
  have h3 : ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => ne_two t h.1
  exact h1.div h2 h3

lemma continuousOn_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) :
    ContinuousOn (F k n m q) (Set.Ioi 0) := by
  unfold F
  refine ((continuousOn_w.mul ?_).mul ?_).mul ?_
  · exact (Complex.continuous_ofReal.comp (continuous_pow n)).continuousOn
  · exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-k * q.1 * t))).continuousOn
  · refine ContinuousOn.pow ?_ m
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => ne_a t q.2 hq

lemma aesm_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) :
    AEStronglyMeasurable (F k n m q) (volume.restrict (Set.Ioi 0)) :=
  (continuousOn_F k n m q hq).aestronglyMeasurable measurableSet_Ioi

lemma integrable_bound (n : ℕ) (b : ℝ) (hb : 0 < b) (c : ℝ) :
    Integrable (fun t : ℝ => c * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-b * t)))
      (volume.restrict (Set.Ioi 0)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ) - 1 / 2) (b := b)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) one_pos hb
  refine Integrable.const_mul ?_ c
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

lemma integrable_F (k : ℝ) (hk : 0 < k) (n m : ℕ) (q : ℝ × ℝ) (hq1 : 0 < q.1) (hq2 : 0 < q.2) :
    Integrable (F k n m q) (volume.restrict (Set.Ioi 0)) := by
  refine Integrable.mono' (integrable_bound n (k * q.1) (by positivity) (q.2⁻¹ ^ m))
    (aesm_F k n m q hq2) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have := norm_F_le k hk n m q q.1 q.2 hq2 le_rfl le_rfl t ht
  simpa [neg_mul] using this

lemma norm_smulRight_fst (c : ℂ) : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', norm_smul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)

lemma norm_smulRight_snd (c : ℂ) : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', norm_smul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _)


noncomputable def D (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(k : ℂ) * L k (n + 1) m q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m * L k n (m + 1) q)

lemma continuous_fst_smulRight :
    Continuous fun c : ℂ => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c :=
  (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous

lemma continuous_snd_smulRight :
    Continuous fun c : ℂ => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c :=
  (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous

lemma hasFDerivAt_L (k : ℝ) (hk : 0 < k) (n m : ℕ) (q0 : ℝ × ℝ) (h1 : 0 < q0.1) (h2 : 0 < q0.2) :
    HasFDerivAt (L k n m) (D k n m q0) q0 := by
  set δ := min q0.1 q0.2 / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set r1 := q0.1 / 2
  set a1 := q0.2 / 2
  have ha1 : 0 < a1 := by positivity
  have hball : ∀ q ∈ Metric.ball q0 δ, r1 ≤ q.1 ∧ a1 ≤ q.2 := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have e1 := norm_fst_le (q - q0)
    have e2 := norm_snd_le (q - q0)
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at e1 e2
    have m1 : min q0.1 q0.2 ≤ q0.1 := min_le_left _ _
    have m2 : min q0.1 q0.2 ≤ q0.2 := min_le_right _ _
    constructor
    · have := neg_abs_le (q.1 - q0.1); simp only [r1]; linarith
    · have := neg_abs_le (q.2 - q0.2); simp only [a1]; linarith
  set bound : ℝ → ℝ := fun t =>
    k * (a1⁻¹ ^ m * (t ^ (((n + 1 : ℕ) : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t))) +
      m * (a1⁻¹ ^ (m + 1) * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t))) with hbound
  have hbi : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have hb : 0 < k * r1 := by positivity
    have i1 := integrable_bound (n + 1) (k * r1) hb (k * a1⁻¹ ^ m)
    have i2 := integrable_bound n (k * r1) hb (m * a1⁻¹ ^ (m + 1))
    refine (i1.add i2).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [hbound, Pi.add_apply, neg_mul]; ring
  have hmeasF' : AEStronglyMeasurable (F' k n m q0) (volume.restrict (Set.Ioi 0)) := by
    unfold F'
    exact (continuous_fst_smulRight.comp_aestronglyMeasurable
      ((aesm_F k (n + 1) m q0 h2).const_mul _)).add
      (continuous_snd_smulRight.comp_aestronglyMeasurable
      ((aesm_F k n (m + 1) q0 h2).const_mul _))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume.restrict (Set.Ioi 0)) (F := fun q t => F k n m q t) (F' := fun q t => F' k n m q t)
    (bound := bound) (Metric.ball_mem_nhds q0 hδpos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds q0 hδpos) fun q hq =>
      aesm_F k n m q (lt_of_lt_of_le ha1 (hball q hq).2))
    (integrable_F k hk n m q0 h1 h2) hmeasF' ?_ hbi ?_
  · -- identify the derivative
    have hA : Integrable (fun t => -(k : ℂ) * F k (n + 1) m q0 t) (volume.restrict (Set.Ioi 0)) :=
      (integrable_F k hk (n + 1) m q0 h1 h2).const_mul _
    have hB : Integrable (fun t => I * m * F k n (m + 1) q0 t) (volume.restrict (Set.Ioi 0)) :=
      (integrable_F k hk n (m + 1) q0 h1 h2).const_mul _
    have hint1 : Integrable (F' k n m q0) (volume.restrict (Set.Ioi 0)) := by
      have i1 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_comp hA
      have i2 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_comp hB
      exact (i1.add i2).congr (Filter.Eventually.of_forall fun t => by simp [F'])
    have heq : ∫ t, F' k n m q0 t ∂(volume.restrict (Set.Ioi 0)) = D k n m q0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.integral_apply hint1]
      simp only [F', D, L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      have hA' : Integrable (fun t => v.1 • (-(k : ℂ) * F k (n + 1) m q0 t))
          (volume.restrict (Set.Ioi 0)) := hA.smul v.1
      have hB' : Integrable (fun t => v.2 • (I * m * F k n (m + 1) q0 t))
          (volume.restrict (Set.Ioi 0)) := hB.smul v.2
      rw [integral_add hA' hB', integral_smul, integral_smul,
        integral_const_mul, integral_const_mul]
    rw [← heq]
    exact key
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht q hq => ?_)
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨hq1, hq2⟩ := hball q hq
    have b1 := norm_F_le k hk (n + 1) m q r1 a1 ha1 hq1 hq2 t ht'
    have b2 := norm_F_le k hk n (m + 1) q r1 a1 ha1 hq1 hq2 t ht'
    unfold F'
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_smulRight_fst _).trans ?_) ((norm_smulRight_snd _).trans ?_)
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left b1 hk.le
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg m)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht q hq => ?_)
    exact hasFDerivAt_F k n m q (lt_of_lt_of_le ha1 (hball q hq).2) t ht


def Ω : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2}

lemma isOpen_Ω : IsOpen Ω :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

lemma contDiffOn_L (k : ℝ) (hk : 0 < k) (N : ℕ) :
    ∀ n m : ℕ, ContDiffOn ℝ N (L k n m) Ω := by
  induction N with
  | zero =>
    intro n m
    rw [Nat.cast_zero, contDiffOn_zero]
    intro q hq
    exact (hasFDerivAt_L k hk n m q hq.1 hq.2).continuousAt.continuousWithinAt
  | succ N ih =>
    intro n m
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ω]
    refine ⟨fun q hq => (hasFDerivAt_L k hk n m q hq.1 hq.2).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have hD : ContDiffOn ℝ N (D k n m) Ω := by
      unfold D
      refine ContDiffOn.add ?_ ?_
      · exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn
          (contDiffOn_const.mul (ih (n + 1) m))
      · exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn
          (contDiffOn_const.mul (ih n (m + 1)))
    exact hD.congr fun q hq => (hasFDerivAt_L k hk n m q hq.1 hq.2).fderiv


lemma integrand_eq (k : ℝ) (z : R2) (hr : 0 < ‖z‖) (ha : 0 < ‖z‖ + z 1) (t : ℝ) :
    ((t ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖z‖ * t) : ℝ) : ℂ) *
        ((‖z‖ : ℂ) + (1 : ℝ) * z 1 * (1 + I * t)) /
        ((((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) *
          ((‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1)) ^ 2) =
      (‖z‖ : ℂ)⁻¹ * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * F k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) t +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * F k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) t) := by
  have hapos : 0 < (‖z‖ + z 1) / ‖z‖ := div_pos ha hr
  have h1 := ne_a t _ hapos
  have h2 : ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => ne_two t h.1
  have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : (‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1) =
      (‖z‖ : ℂ) * ((t : ℂ) - I * (((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ)) := by
    push_cast; field_simp
  rw [h3]
  unfold F w
  push_cast
  field_simp
  ring


lemma Pimp_eq (k : ℝ) (hk : 0 < k) (z : R2) (hr : 0 < ‖z‖) (ha : 0 < ‖z‖ + z 1) :
    Pimp k 1 z = Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖)) := by
  set q : ℝ × ℝ := (‖z‖, (‖z‖ + z 1) / ‖z‖) with hq
  have hq1 : 0 < q.1 := hr
  have hq2 : 0 < q.2 := div_pos ha hr
  have i0 := integrable_F k hk 0 2 q hq1 hq2
  have i1 := integrable_F k hk 1 2 q hq1 hq2
  unfold Pimp
  have hint : (∫ t in Set.Ioi (0 : ℝ),
      ((t ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖z‖ * t) : ℝ) : ℂ) *
        ((‖z‖ : ℂ) + (1 : ℝ) * z 1 * (1 + I * t)) /
        ((((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) *
          ((‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1)) ^ 2)) =
      (‖z‖ : ℂ)⁻¹ * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 q +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 q) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun t => integrand_eq k z hr ha t)]
    rw [integral_const_mul, integral_add (i0.const_mul _) (i1.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  convert congrArg (fun X => (‖z‖ : ℂ) * Complex.exp (I * k * ‖z‖) / Real.pi * X) hint using 1
  field_simp


lemma contDiffAt_Pimp (k : ℝ) (hk : 0 < k) (z0 : R2) (hz : 0 < z0 1) :
    ContDiffAt ℝ ∞ (Pimp k 1) z0 := by
  have hle : |z0 1| ≤ ‖z0‖ := by
    have := EuclideanSpace.norm_eq z0
    rw [this, Fin.sum_univ_two]
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z0 0)]
  have hr0 : 0 < ‖z0‖ := lt_of_lt_of_le (abs_pos.2 hz.ne') hle
  have hz0 : z0 ≠ 0 := norm_pos_iff.1 hr0
  have hc1 : Continuous fun z : R2 => z 1 := by fun_prop
  set V : Set R2 := {z | 0 < ‖z‖ ∧ 0 < ‖z‖ + z 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_norm.add hc1))
  have hz0V : z0 ∈ V := ⟨hr0, by linarith⟩
  have hn : ContDiffAt ℝ ∞ (fun z : R2 => ‖z‖) z0 := contDiffAt_norm ℝ hz0
  have hc : ContDiffAt ℝ ∞ (fun z : R2 => z 1) z0 := by
    have : ContDiff ℝ ∞ (fun z : R2 => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact this.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖ + z 1) / ‖z‖) z0 :=
    (hn.add hc).div hn hr0.ne'
  have hq : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := hn.prodMk ha
  have hqΩ : (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) ∈ Ω := ⟨hr0, div_pos (by linarith) hr0⟩
  have hL : ∀ n m : ℕ, ContDiffAt ℝ ∞ (fun z : R2 => L k n m (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := by
    intro n m
    have h : ContDiffOn ℝ ∞ (L k n m) Ω := contDiffOn_infty.2 fun N => contDiffOn_L k hk N n m
    have h' : ContDiffAt ℝ ∞ (L k n m) (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) :=
      h.contDiffAt (isOpen_Ω.mem_nhds hqΩ)
    exact ContDiffAt.comp (g := L k n m) (f := fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 h' hq
  have hof : ∀ g : R2 → ℝ, ContDiffAt ℝ ∞ g z0 → ContDiffAt ℝ ∞ (fun z => ((g z : ℝ) : ℂ)) z0 :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp z0 hg
  have hexp : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖)) z0 := by
    have h1 : ContDiffAt ℝ ∞ (fun z : R2 => I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)) z0 :=
      contDiffAt_const.mul (hof _ hn)
    exact h1.cexp
  have hH : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖))) z0 :=
    (hexp.div_const _).mul (((hof _ ha).mul (hL 0 2)).add
      ((contDiffAt_const.mul ((hof _ ha).sub contDiffAt_const)).mul (hL 1 2)))
  refine hH.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz0V] with z hzV
  exact Pimp_eq k hk z hzV.1 hzV.2

lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) :
    ContDiff ℝ ∞ (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff

lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m

lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma contDiff_PJ : ContDiff ℝ ∞ PJ := by
  refine contDiff_powerSeries cJ fun r hr => ?_
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS : ContDiff ℝ ∞ PS := by
  refine contDiff_powerSeries cS fun r hr => ?_
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring

/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)

lemma contDiff_tq (k : ℝ) : ContDiff ℝ ∞ (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_aF (k : ℝ) : ContDiff ℝ ∞ (aF k) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))

lemma contDiff_bF (k : ℝ) : ContDiff ℝ ∞ (bF k) := by
  have h1 : ContDiff ℝ ∞ (fun y : R2 => (PJ (tq k y) : ℂ)) := contDiff_aF k
  have h2 : ContDiff ℝ ∞ (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


noncomputable def PhiZ (k : ℝ) (z : R2) : ℂ :=
  aF k z * (((1 / (2 * Real.pi) * Real.log (1 / ‖z‖)) : ℝ) : ℂ) + bF k z

lemma Phi_eq_PhiZ (k : ℝ) (hk : 0 < k) (x y : R2) (h : x ≠ y) : Phi k x y = PhiZ k (x - y) := by
  rw [phi_decomp k hk x y h]
  simp [PhiZ, Phi]

lemma contDiffAt_PhiZ (k : ℝ) (z : R2) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (PhiZ k) z := by
  have hn : ContDiffAt ℝ ∞ (fun z : R2 => ‖z‖) z := contDiffAt_norm ℝ hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : ContDiffAt ℝ ∞ (fun z : R2 => 1 / ‖z‖) z := contDiffAt_const.div hn hpos.ne'
  have hlog : ContDiffAt ℝ ∞ (fun z : R2 => Real.log (1 / ‖z‖)) z :=
    (Real.contDiffAt_log.mpr (by positivity)).comp z hinv
  have hreal : ContDiffAt ℝ ∞ (fun z : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖z‖)) z :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ ∞
      (fun z : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖z‖) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hreal
  exact ((contDiff_aF k).contDiffAt.mul hc).add (contDiff_bF k).contDiffAt


lemma contDiff_refl (a : ℝ) : ContDiff ℝ ∞ (RoughSurfaceScattering.refl a) := by
  unfold RoughSurfaceScattering.refl pt
  have e : (fun y : R2 => !₂[y 0, 2 * a - y 1]) =
      fun y => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![y 0, 2 * a - y 1] := rfl
  rw [e]
  refine (LinearEquiv.toContinuousLinearEquiv
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).contDiff.comp ?_
  refine contDiff_pi.2 fun i => ?_
  have h0 : ContDiff ℝ ∞ (fun y : R2 => y 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : R2 => y 1) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  fin_cases i
  · simpa using h0
  · simpa using contDiff_const.sub h1

lemma refl_one (a : ℝ) (y : R2) : RoughSurfaceScattering.refl a y 1 = 2 * a - y 1 := by simp [RoughSurfaceScattering.refl, pt]

end GCD

open GCD in
theorem GCD.Gimp_smooth_pos (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y)
    (hx : a < x 1) (hy : a < y 1) :
    ContDiffAt ℝ ∞ (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (x, y) := by
  have hsub : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hsubr : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    contDiff_fst.sub ((contDiff_refl a).comp contDiff_snd)
  have hxr : x ≠ RoughSurfaceScattering.refl a y := by
    intro h
    have := congrArg (fun v : R2 => v 1) h
    simp only [refl_one] at this
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2) (x, y) (contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)) hsub.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y) (contDiffAt_PhiZ k (x - RoughSurfaceScattering.refl a y) (sub_ne_zero.2 hxr)) hsubr.contDiffAt
  have hpos : 0 < (x - RoughSurfaceScattering.refl a y) 1 := by
    simp only [PiLp.sub_apply, refl_one]; linarith
  have h3 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => Pimp k 1 (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := Pimp k 1) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y) (contDiffAt_Pimp k hk (x - RoughSurfaceScattering.refl a y) hpos) hsubr.contDiffAt
  refine ((h1.add h2).add h3).congr_of_eventuallyEq ?_
  have hc1 : Continuous (fun p : R2 × R2 => p.1 - p.2) := hsub.continuous
  have hc2 : Continuous (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) := hsubr.continuous
  have o1 : IsOpen {p : R2 × R2 | p.1 - p.2 ≠ 0} := isOpen_ne_fun hc1 continuous_const
  have o2 : IsOpen {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} := isOpen_ne_fun hc2 continuous_const
  filter_upwards [o1.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - p.2 ≠ 0} from
      sub_ne_zero.2 hxy),
    o2.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} from sub_ne_zero.2 hxr)]
    with p hp1 hp2
  simp only [Gimp]
  rw [Phi_eq_PhiZ k hk p.1 p.2 (sub_ne_zero.1 hp1),
    Phi_eq_PhiZ k hk p.1 (RoughSurfaceScattering.refl a p.2) (sub_ne_zero.1 hp2)]

namespace GCD

noncomputable def flipv (z : R2) : R2 := pt (z 0) (-(z 1))

lemma flipv_one (z : R2) : flipv z 1 = -(z 1) := by simp [flipv, pt]

lemma norm_flipv (z : R2) : ‖flipv z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [flipv, pt]

lemma Pimp_neg (k : ℝ) (z : R2) : Pimp k (-1) z = Pimp k 1 (flipv z) := by
  unfold Pimp
  rw [norm_flipv, flipv_one]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  push_cast
  ring_nf

lemma contDiff_flipv : ContDiff ℝ ∞ flipv := by
  unfold flipv pt
  have e : (fun y : R2 => !₂[y 0, -(y 1)]) =
      fun y => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![y 0, -(y 1)] := rfl
  rw [e]
  refine (LinearEquiv.toContinuousLinearEquiv
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).contDiff.comp ?_
  refine contDiff_pi.2 fun i => ?_
  have h0 : ContDiff ℝ ∞ (fun y : R2 => y 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : R2 => y 1) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  fin_cases i
  · simpa using h0
  · simpa using h1.neg

end GCD

open GCD in
theorem GCD.Gimp_smooth_neg (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y)
    (hx : x 1 < a) (hy : y 1 < a) :
    ContDiffAt ℝ ∞ (fun p : R2 × R2 => Gimp k a (-1) p.1 p.2) (x, y) := by
  have hsub : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hsubr : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    contDiff_fst.sub ((contDiff_refl a).comp contDiff_snd)
  have hxr : x ≠ RoughSurfaceScattering.refl a y := by
    intro h
    have := congrArg (fun v : R2 => v 1) h
    simp only [refl_one] at this
    linarith
  have h1 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2) (x, y)
      (contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)) hsub.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y)
      (contDiffAt_PhiZ k (x - RoughSurfaceScattering.refl a y) (sub_ne_zero.2 hxr)) hsubr.contDiffAt
  have hpos : 0 < flipv (x - RoughSurfaceScattering.refl a y) 1 := by
    rw [flipv_one]; simp only [PiLp.sub_apply, refl_one]; linarith
  have h3 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => Pimp k 1 (flipv (p.1 - RoughSurfaceScattering.refl a p.2))) (x, y) :=
    ContDiffAt.comp (g := Pimp k 1)
      (f := fun p : R2 × R2 => flipv (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y)
      (contDiffAt_Pimp k hk _ hpos) (contDiff_flipv.comp hsubr).contDiffAt
  refine ((h1.add h2).add h3).congr_of_eventuallyEq ?_
  have hc1 : Continuous (fun p : R2 × R2 => p.1 - p.2) := hsub.continuous
  have hc2 : Continuous (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) := hsubr.continuous
  have o1 : IsOpen {p : R2 × R2 | p.1 - p.2 ≠ 0} := isOpen_ne_fun hc1 continuous_const
  have o2 : IsOpen {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} :=
    isOpen_ne_fun hc2 continuous_const
  filter_upwards [o1.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - p.2 ≠ 0} from
      sub_ne_zero.2 hxy),
    o2.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} from
      sub_ne_zero.2 hxr)]
    with p hp1 hp2
  simp only [Gimp]
  rw [Phi_eq_PhiZ k hk p.1 p.2 (sub_ne_zero.1 hp1),
    Phi_eq_PhiZ k hk p.1 (RoughSurfaceScattering.refl a p.2) (sub_ne_zero.1 hp2), Pimp_neg]


open MeasureTheory Complex Filter Topology
open scoped ContDiff
open RoughSurfaceScattering

namespace GND
open GCD

lemma contDiffAt_Pimp' (k : ℝ) (hk : 0 < k) (z0 : R2) (hz0' : z0 ≠ 0) (hpos : 0 < ‖z0‖ + z0 1) :
    ContDiffAt ℝ ∞ (Pimp k 1) z0 := by
  have hr0 : 0 < ‖z0‖ := norm_pos_iff.2 hz0'
  have hz0 : z0 ≠ 0 := hz0'
  have hc1 : Continuous fun z : R2 => z 1 := by fun_prop
  set V : Set R2 := {z | 0 < ‖z‖ ∧ 0 < ‖z‖ + z 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_norm.add hc1))
  have hz0V : z0 ∈ V := ⟨hr0, hpos⟩
  have hn : ContDiffAt ℝ ∞ (fun z : R2 => ‖z‖) z0 := contDiffAt_norm ℝ hz0
  have hc : ContDiffAt ℝ ∞ (fun z : R2 => z 1) z0 := by
    have : ContDiff ℝ ∞ (fun z : R2 => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact this.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖ + z 1) / ‖z‖) z0 :=
    (hn.add hc).div hn hr0.ne'
  have hq : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := hn.prodMk ha
  have hqΩ : (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) ∈ Ω := ⟨hr0, div_pos hpos hr0⟩
  have hL : ∀ n m : ℕ, ContDiffAt ℝ ∞ (fun z : R2 => L k n m (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := by
    intro n m
    have h : ContDiffOn ℝ ∞ (L k n m) Ω := contDiffOn_infty.2 fun N => contDiffOn_L k hk N n m
    have h' : ContDiffAt ℝ ∞ (L k n m) (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) :=
      h.contDiffAt (isOpen_Ω.mem_nhds hqΩ)
    exact ContDiffAt.comp (g := L k n m) (f := fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 h' hq
  have hof : ∀ g : R2 → ℝ, ContDiffAt ℝ ∞ g z0 → ContDiffAt ℝ ∞ (fun z => ((g z : ℝ) : ℂ)) z0 :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp z0 hg
  have hexp : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖)) z0 := by
    have h1 : ContDiffAt ℝ ∞ (fun z : R2 => I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)) z0 :=
      contDiffAt_const.mul (hof _ hn)
    exact h1.cexp
  have hH : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖))) z0 :=
    (hexp.div_const _).mul (((hof _ ha).mul (hL 0 2)).add
      ((contDiffAt_const.mul ((hof _ ha).sub contDiffAt_const)).mul (hL 1 2)))
  refine hH.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz0V] with z hzV
  exact Pimp_eq k hk z hzV.1 hzV.2


theorem Gimp_smooth' (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y)
    (hxr : x ≠ RoughSurfaceScattering.refl a y)
    (hpos : 0 < ‖x - RoughSurfaceScattering.refl a y‖ + (x - RoughSurfaceScattering.refl a y) 1) :
    ContDiffAt ℝ ∞ (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (x, y) := by
  have hsub : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hsubr : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    contDiff_fst.sub ((contDiff_refl a).comp contDiff_snd)
  have h1 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2) (x, y) (contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)) hsub.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => PhiZ k (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y) (contDiffAt_PhiZ k (x - RoughSurfaceScattering.refl a y) (sub_ne_zero.2 hxr)) hsubr.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => Pimp k 1 (p.1 - RoughSurfaceScattering.refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := Pimp k 1) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) (x, y) (contDiffAt_Pimp' k hk (x - RoughSurfaceScattering.refl a y) (sub_ne_zero.2 hxr) hpos) hsubr.contDiffAt
  refine ((h1.add h2).add h3).congr_of_eventuallyEq ?_
  have hc1 : Continuous (fun p : R2 × R2 => p.1 - p.2) := hsub.continuous
  have hc2 : Continuous (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) := hsubr.continuous
  have o1 : IsOpen {p : R2 × R2 | p.1 - p.2 ≠ 0} := isOpen_ne_fun hc1 continuous_const
  have o2 : IsOpen {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} := isOpen_ne_fun hc2 continuous_const
  filter_upwards [o1.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - p.2 ≠ 0} from
      sub_ne_zero.2 hxy),
    o2.mem_nhds (show (x, y) ∈ {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} from sub_ne_zero.2 hxr)]
    with p hp1 hp2
  simp only [Gimp]
  rw [Phi_eq_PhiZ k hk p.1 p.2 (sub_ne_zero.1 hp1),
    Phi_eq_PhiZ k hk p.1 (RoughSurfaceScattering.refl a p.2) (sub_ne_zero.1 hp2)]


section Gen
set_option linter.unusedSectionVars false

variable {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- partial derivative in the first (`R2`) variable -/
noncomputable def D1 (g : R2 × W → F) (p : R2 × W) : R2 →L[ℝ] F :=
  (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ R2 W)

lemma slice_open {O : Set (R2 × W)} (hO : IsOpen O) (w : W) :
    IsOpen {x' : R2 | (x', w) ∈ O} :=
  hO.preimage (continuous_id.prodMk continuous_const)

lemma D1_slice {g : R2 × W → F} {O : Set (R2 × W)} (hO : IsOpen O) (hg : ContDiffOn ℝ 1 g O)
    {p : R2 × W} (hp : p ∈ O) : HasFDerivAt (fun x' => g (x', p.2)) (D1 g p) p.1 := by
  obtain ⟨x, w⟩ := p
  have hd : DifferentiableAt ℝ g (x, w) :=
    (hg.differentiableOn one_ne_zero _ hp).differentiableAt (hO.mem_nhds hp)
  have := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x w)
  exact this

lemma D1_slice_ev {g : R2 × W → F} {O : Set (R2 × W)} (hO : IsOpen O) (hg : ContDiffOn ℝ 1 g O)
    {p : R2 × W} (hp : p ∈ O) :
    (fun x' => fderiv ℝ (fun x'' => g (x'', p.2)) x') =ᶠ[𝓝 p.1] fun x' => D1 g (x', p.2) := by
  filter_upwards [(slice_open hO p.2).mem_nhds (show p.1 ∈ {x' | (x', p.2) ∈ O} from by simpa using hp)]
    with x' hx'
  exact (D1_slice hO hg (p := (x', p.2)) hx').fderiv

lemma D1_contDiffOn {g : R2 × W → F} {O : Set (R2 × W)} (hO : IsOpen O) {m : ℕ}
    (hg : ContDiffOn ℝ (m + 1) g O) : ContDiffOn ℝ m (D1 g) O :=
  (hg.fderiv_of_isOpen hO (by norm_cast)).clm_comp contDiffOn_const

lemma D1_transl {g : R2 × W → F} (c : R2 × W) (hinv : ∀ p, g (p + c) = g p) (p : R2 × W) :
    D1 g (p + c) = D1 g p := by
  unfold D1
  congr 1
  rw [← fderiv_comp_add_right (f := g) c]
  congr 1
  funext q; exact hinv q

lemma bound_on_compact {g : R2 × W → F} {O K : Set (R2 × W)} (hK : IsCompact K) (hKO : K ⊆ O)
    (hg : ContinuousOn g O) : ∃ C, ∀ p ∈ K, ‖g p‖ ≤ C :=
  hK.exists_bound_of_continuousOn (hg.mono hKO)

end Gen

noncomputable def Φ (k a : ℝ) : R2 × R2 → ℂ := fun p => Gimp k a 1 p.1 p.2

def O (a : ℝ) : Set (R2 × R2) :=
  {p | p.1 ≠ p.2 ∧ p.1 ≠ RoughSurfaceScattering.refl a p.2 ∧
    0 < ‖p.1 - RoughSurfaceScattering.refl a p.2‖ + (p.1 - RoughSurfaceScattering.refl a p.2) 1}

lemma isOpen_O (a : ℝ) : IsOpen (O a) := by
  have hr : Continuous (fun p : R2 × R2 => RoughSurfaceScattering.refl a p.2) :=
    (contDiff_refl a).continuous.comp continuous_snd
  have hz : Continuous (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    continuous_fst.sub hr
  have := ((isOpen_ne_fun continuous_fst continuous_snd).inter
    (isOpen_ne_fun continuous_fst hr)).inter (isOpen_lt (continuous_const (y := (0 : ℝ))) (hz.norm.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp hz)))
  convert this using 1
  ext p; simp [O, and_assoc]

lemma Φ_smooth (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ 3 (Φ k a) (O a) := by
  intro p hp
  have h := Gimp_smooth' k hk a p.1 p.2 hp.1 hp.2.1 hp.2.2
  exact (h.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt

noncomputable def Ψ (k a : ℝ) : R2 × (R2 × R2) → ℂ :=
  fun q => fderiv ℝ (Φ k a) (q.1, q.2.1) ((0 : R2), q.2.2)

def O' (a : ℝ) : Set (R2 × (R2 × R2)) := {q | (q.1, q.2.1) ∈ O a}

lemma isOpen_O' (a : ℝ) : IsOpen (O' a) :=
  (isOpen_O a).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

lemma Ψ_smooth (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ 2 (Ψ k a) (O' a) := by
  have h1 : ContDiffOn ℝ 2 (fderiv ℝ (Φ k a)) (O a) :=
    (Φ_smooth k hk a).fderiv_of_isOpen (isOpen_O a) (by norm_num)
  have hπ : ContDiff ℝ 2 (fun q : R2 × (R2 × R2) => (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h2 : ContDiffOn ℝ 2 (fun q : R2 × (R2 × R2) => fderiv ℝ (Φ k a) (q.1, q.2.1)) (O' a) :=
    h1.comp hπ.contDiffOn (fun q hq => hq)
  have h3 : ContDiffOn ℝ 2 (fun q : R2 × (R2 × R2) => ((0 : R2), q.2.2)) (O' a) :=
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  exact h2.clm_apply h3

lemma refl_add (a s : ℝ) (y : R2) :
    RoughSurfaceScattering.refl a (y + pt s 0) = RoughSurfaceScattering.refl a y + pt s 0 := by
  ext i; fin_cases i <;> simp [RoughSurfaceScattering.refl, pt] <;> ring

lemma Φ_transl (k a s : ℝ) (p : R2 × R2) : Φ k a (p + (pt s 0, pt s 0)) = Φ k a p := by
  obtain ⟨x, y⟩ := p
  simp only [Φ, Prod.mk_add_mk, Gimp, refl_add]
  simp only [Phi, add_sub_add_right_eq_sub]

lemma fderivΦ_transl (k a s : ℝ) (p : R2 × R2) :
    fderiv ℝ (Φ k a) (p + (pt s 0, pt s 0)) = fderiv ℝ (Φ k a) p := by
  rw [← fderiv_comp_add_right (f := Φ k a) (pt s 0, pt s 0)]
  congr 1; funext q; exact Φ_transl k a s q

lemma Ψ_transl (k a s : ℝ) (q : R2 × (R2 × R2)) :
    Ψ k a (q + (pt s 0, (pt s 0, 0))) = Ψ k a q := by
  obtain ⟨x, y, v⟩ := q
  simp only [Ψ, Prod.mk_add_mk, add_zero]
  have := fderivΦ_transl k a s (x, y)
  simp only [Prod.mk_add_mk] at this
  rw [this]

lemma norm_le_sum (x : R2) : ‖x‖ ≤ |x 0| + |x 1| := by
  have h := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]

def K (a B ε R : ℝ) : Set (R2 × R2) :=
  {p | p.1 0 = 0 ∧ a ≤ p.1 1 ∧ p.1 1 ≤ B ∧ -R ≤ p.2 0 ∧ p.2 0 ≤ R ∧ a ≤ p.2 1 ∧ p.2 1 ≤ B ∧
    ε ≤ ‖p.1 - p.2‖}

lemma isClosed_K (a B ε R : ℝ) : IsClosed (K a B ε R) := by
  have c0 : Continuous fun x : R2 => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have c1 : Continuous fun x : R2 => x 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  refine (isClosed_eq (c0.comp continuous_fst) continuous_const).inter ?_
  refine (isClosed_le continuous_const (c1.comp continuous_fst)).inter ?_
  refine (isClosed_le (c1.comp continuous_fst) continuous_const).inter ?_
  refine (isClosed_le continuous_const (c0.comp continuous_snd)).inter ?_
  refine (isClosed_le (c0.comp continuous_snd) continuous_const).inter ?_
  refine (isClosed_le continuous_const (c1.comp continuous_snd)).inter ?_
  refine (isClosed_le (c1.comp continuous_snd) continuous_const).inter ?_
  exact isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm

lemma K_bdd (a B ε R : ℝ) {p : R2 × R2} (hp : p ∈ K a B ε R) :
    ‖p‖ ≤ |R| + |a| + |B| := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
  have hb1 : |p.1 1| ≤ |a| + |B| := by
    rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases B <;> linarith
  have hb2 : |p.2 1| ≤ |a| + |B| := by
    rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases B <;> linarith
  have hb3 : |p.2 0| ≤ |R| := by
    rw [abs_le]; constructor <;> cases abs_cases R <;> linarith
  have n1 := norm_le_sum p.1
  have n2 := norm_le_sum p.2
  rw [h1, abs_zero] at n1
  rw [Prod.norm_def, max_le_iff]
  constructor <;> linarith [abs_nonneg R]

lemma isCompact_K (a B ε R : ℝ) : IsCompact (K a B ε R) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_K a B ε R) ?_
  refine (Metric.isBounded_closedBall (x := (0 : R2 × R2)) (r := |R| + |a| + |B|)).subset ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact K_bdd a B ε R hp

def K' (a B ε R : ℝ) : Set (R2 × (R2 × R2)) := {q | (q.1, q.2.1) ∈ K a B ε R ∧ ‖q.2.2‖ ≤ 1}

lemma isCompact_K' (a B ε R : ℝ) : IsCompact (K' a B ε R) := by
  have hc : IsClosed (K' a B ε R) :=
    ((isClosed_K a B ε R).preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
      (isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_closedBall (x := (0 : R2 × (R2 × R2))) (r := |R| + |a| + |B| + 1)).subset ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := K_bdd a B ε R hq.1
  rw [Prod.norm_def, max_le_iff] at h1
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  refine ⟨by linarith, by linarith, by linarith [hq.2, abs_nonneg R, abs_nonneg a, abs_nonneg B]⟩

lemma refl_apply0 (a : ℝ) (y : R2) : RoughSurfaceScattering.refl a y 0 = y 0 := by
  simp [RoughSurfaceScattering.refl, pt]

lemma mem_O_of (a ε : ℝ) (hε : 0 < ε) (x y : R2) (hx : a ≤ x 1) (hy : a ≤ y 1)
    (hxy : ε ≤ ‖x - y‖) : (x, y) ∈ O a := by
  have hne : x ≠ y := by
    intro h; rw [h, sub_self, norm_zero] at hxy; linarith
  have hz1 : (x - RoughSurfaceScattering.refl a y) 1 = x 1 + y 1 - 2 * a := by
    simp [refl_one]; ring
  have hz0 : (x - RoughSurfaceScattering.refl a y) 0 = x 0 - y 0 := by
    simp [refl_apply0]
  have hxr : x ≠ RoughSurfaceScattering.refl a y := by
    intro h
    have e1 : (x - RoughSurfaceScattering.refl a y) 1 = 0 := by rw [h, sub_self]; rfl
    have e0 : (x - RoughSurfaceScattering.refl a y) 0 = 0 := by rw [h, sub_self]; rfl
    rw [hz1] at e1; rw [hz0] at e0
    apply hne
    ext i; fin_cases i
    · simp; linarith
    · simp; linarith
  refine ⟨hne, hxr, ?_⟩
  have hpos : 0 < ‖x - RoughSurfaceScattering.refl a y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxr)
  rw [hz1]; linarith

lemma K_sub_O (a B ε R : ℝ) (hε : 0 < ε) : K a B ε R ⊆ O a := fun p hp =>
  mem_O_of a ε hε p.1 p.2 hp.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.2

lemma K'_sub_O' (a B ε R : ℝ) (hε : 0 < ε) : K' a B ε R ⊆ O' a := fun q hq =>
  K_sub_O a B ε R hε hq.1

lemma Φ1 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ (2 + 1) (Φ k a) (O a) := Φ_smooth k hk a
lemma DΦ2 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ (1 + 1) (D1 (Φ k a)) (O a) :=
  D1_contDiffOn (m := 2) (isOpen_O a) (Φ1 k hk a)
lemma DDΦ1 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ 1 (D1 (D1 (Φ k a))) (O a) :=
  D1_contDiffOn (m := 1) (isOpen_O a) (DΦ2 k hk a)
lemma Ψ2 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ (1 + 1) (Ψ k a) (O' a) := Ψ_smooth k hk a
lemma DΨ1 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ (0 + 1) (D1 (Ψ k a)) (O' a) :=
  D1_contDiffOn (m := 1) (isOpen_O' a) (Ψ2 k hk a)
lemma DDΨ0 (k : ℝ) (hk : 0 < k) (a : ℝ) : ContDiffOn ℝ 0 (D1 (D1 (Ψ k a))) (O' a) :=
  D1_contDiffOn (m := 0) (isOpen_O' a) (DΨ1 k hk a)

lemma q4_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) (v : R2) :
    fderiv ℝ (fun y' => Gimp k a 1 x y') y v = Ψ k a (x, (y, v)) := by
  have hd : DifferentiableAt ℝ (Φ k a) (x, y) :=
    ((Φ_smooth k hk a).differentiableOn (by norm_num) _ hp).differentiableAt
      ((isOpen_O a).mem_nhds hp)
  have h := hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  have h' : HasFDerivAt (fun y' => Gimp k a 1 x y')
      ((fderiv ℝ (Φ k a) (x, y)).comp (ContinuousLinearMap.inr ℝ R2 R2)) y := h
  rw [h'.fderiv]; rfl

lemma q5_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) (v : R2) :
    fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x = D1 (Ψ k a) (x, (y, v)) := by
  have ev : (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) =ᶠ[𝓝 x]
      fun x' => Ψ k a (x', (y, v)) := by
    filter_upwards [(slice_open (isOpen_O a) y).mem_nhds (show x ∈ {x' | (x', y) ∈ O a} from hp)]
      with x' hx'
    exact q4_eq k hk a hx' v
  rw [ev.fderiv_eq]
  exact (D1_slice (isOpen_O' a) ((Ψ_smooth k hk a).of_le (by norm_num))
    (p := (x, (y, v))) hp).fderiv

lemma q6_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) (v : R2) :
    fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x'') x =
      D1 (D1 (Ψ k a)) (x, (y, v)) := by
  have ev : (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x'')
      =ᶠ[𝓝 x] fun x'' => D1 (Ψ k a) (x'', (y, v)) := by
    filter_upwards [(slice_open (isOpen_O a) y).mem_nhds (show x ∈ {x' | (x', y) ∈ O a} from hp)]
      with x' hx'
    exact q5_eq k hk a hx' v
  rw [ev.fderiv_eq]
  exact (D1_slice (isOpen_O' a) (DΨ1 k hk a) (p := (x, (y, v))) hp).fderiv

lemma q2_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) :
    fderiv ℝ (fun x' => Gimp k a 1 x' y) x = D1 (Φ k a) (x, y) :=
  (D1_slice (isOpen_O a) ((Φ_smooth k hk a).of_le (by norm_num)) (p := (x, y)) hp).fderiv

lemma q3_eq (k : ℝ) (hk : 0 < k) (a : ℝ) {x y : R2} (hp : (x, y) ∈ O a) :
    fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' y) x'') x = D1 (D1 (Φ k a)) (x, y) := by
  have ev : (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' y) x'') =ᶠ[𝓝 x]
      fun x'' => D1 (Φ k a) (x'', y) :=
    D1_slice_ev (isOpen_O a) ((Φ_smooth k hk a).of_le (by norm_num)) (p := (x, y)) hp
  rw [ev.fderiv_eq]
  exact (D1_slice (isOpen_O a) ((DΦ2 k hk a).of_le (by norm_num)) (p := (x, y)) hp).fderiv

end GND

namespace GFS
open GND

variable {U : Set (R2 × R2)}

lemma coord_le' (z : R2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using this

lemma add_on {S : Set R2} (hS : IsOpen S) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h1 h2 hs : R2 → F} (heq : ∀ z ∈ S, hs z = h1 z + h2 z)
    (hd1 : DifferentiableOn ℝ h1 S) (hd2 : DifferentiableOn ℝ h2 S) :
    ∀ z ∈ S, fderiv ℝ hs z = fderiv ℝ h1 z + fderiv ℝ h2 z := by
  intro z hz
  have hev : hs =ᶠ[𝓝 z] fun w => h1 w + h2 w := by
    filter_upwards [hS.mem_nhds hz] with w hw using heq w hw
  rw [hev.fderiv_eq]
  exact fderiv_add ((hd1 z hz).differentiableAt (hS.mem_nhds hz))
    ((hd2 z hz).differentiableAt (hS.mem_nhds hz))

lemma sliceY_open (hU : IsOpen U) (x : R2) : IsOpen {y' : R2 | (x, y') ∈ U} :=
  hU.preimage (continuous_const.prodMk continuous_id)

lemma sliceX_smooth {J : R2 × R2 → ℂ} {m : ℕ∞} (hJ : ContDiffOn ℝ m J U) (y : R2) :
    ContDiffOn ℝ m (fun x' => J (x', y)) {x' | (x', y) ∈ U} :=
  hJ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => h)

lemma sliceY_smooth {J : R2 × R2 → ℂ} {m : ℕ∞} (hJ : ContDiffOn ℝ m J U) (x : R2) :
    ContDiffOn ℝ m (fun y' => J (x, y')) {y' | (x, y') ∈ U} :=
  hJ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)

lemma D2_slice {J : R2 × R2 → ℂ} (hU : IsOpen U) (hJ : ContDiffOn ℝ 1 J U) {x y : R2}
    (hp : (x, y) ∈ U) :
    HasFDerivAt (fun y' => J (x, y'))
      ((fderiv ℝ J (x, y)).comp (ContinuousLinearMap.inr ℝ R2 R2)) y := by
  have hd : DifferentiableAt ℝ J (x, y) :=
    (hJ.differentiableOn one_ne_zero _ hp).differentiableAt (hU.mem_nhds hp)
  exact hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)

lemma inner_smooth {J : R2 × R2 → ℂ} (hU : IsOpen U) (hJ : ContDiffOn ℝ 3 J U) (y v : R2) :
    ContDiffOn ℝ 2 (fun x' => fderiv ℝ (fun y' => J (x', y')) y v) {x' | (x', y) ∈ U} := by
  have h1 : ContDiffOn ℝ 2 (fderiv ℝ J) U := hJ.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContDiffOn ℝ 2 (fun x' => fderiv ℝ J (x', y)) {x' | (x', y) ∈ U} :=
    h1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ h => h)
  have h3 : ContDiffOn ℝ 2 (fun x' => fderiv ℝ J (x', y) ((0 : R2), v)) {x' | (x', y) ∈ U} :=
    h2.clm_apply contDiffOn_const
  refine h3.congr fun x' hx' => ?_
  rw [(D2_slice hU (hJ.of_le (by norm_num)) hx').fderiv]
  simp

/-- the six derivative quantities are additive for jointly `C³` kernels -/
lemma six_add {J1 J2 : R2 × R2 → ℂ} (hU : IsOpen U) (h1 : ContDiffOn ℝ 3 J1 U)
    (h2 : ContDiffOn ℝ 3 J2 U) {x y : R2} (hp : (x, y) ∈ U) (v : R2) :
    fderiv ℝ (fun x' => J1 (x', y) + J2 (x', y)) x =
        fderiv ℝ (fun x' => J1 (x', y)) x + fderiv ℝ (fun x' => J2 (x', y)) x ∧
    fderiv ℝ (fun x'' => fderiv ℝ (fun x' => J1 (x', y) + J2 (x', y)) x'') x =
        fderiv ℝ (fun x'' => fderiv ℝ (fun x' => J1 (x', y)) x'') x +
          fderiv ℝ (fun x'' => fderiv ℝ (fun x' => J2 (x', y)) x'') x ∧
    fderiv ℝ (fun y' => J1 (x, y') + J2 (x, y')) y v =
        fderiv ℝ (fun y' => J1 (x, y')) y v + fderiv ℝ (fun y' => J2 (x, y')) y v ∧
    fderiv ℝ (fun x' => fderiv ℝ (fun y' => J1 (x', y') + J2 (x', y')) y v) x =
        fderiv ℝ (fun x' => fderiv ℝ (fun y' => J1 (x', y')) y v) x +
          fderiv ℝ (fun x' => fderiv ℝ (fun y' => J2 (x', y')) y v) x ∧
    fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => J1 (x', y') + J2 (x', y')) y v) x'') x =
        fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => J1 (x', y')) y v) x'') x +
          fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => J2 (x', y')) y v) x'') x := by
  set Sx := {x' : R2 | (x', y) ∈ U}
  have hSx : IsOpen Sx := slice_open hU y
  have hx : x ∈ Sx := hp
  -- x-slices
  have s1 := sliceX_smooth h1 y
  have s2 := sliceX_smooth h2 y
  have Q2 : ∀ z ∈ Sx, fderiv ℝ (fun x' => J1 (x', y) + J2 (x', y)) z =
      fderiv ℝ (fun x' => J1 (x', y)) z + fderiv ℝ (fun x' => J2 (x', y)) z :=
    add_on hSx (fun _ _ => rfl) (s1.differentiableOn (by norm_num))
      (s2.differentiableOn (by norm_num))
  have Q3 := add_on hSx Q2
    ((s1.fderiv_of_isOpen hSx (m := 2) (by norm_num)).differentiableOn (by norm_num))
    ((s2.fderiv_of_isOpen hSx (m := 2) (by norm_num)).differentiableOn (by norm_num))
  -- y-slices
  have Q4 : ∀ x' ∈ Sx, fderiv ℝ (fun y' => J1 (x', y') + J2 (x', y')) y v =
      fderiv ℝ (fun y' => J1 (x', y')) y v + fderiv ℝ (fun y' => J2 (x', y')) y v := by
    intro x' hx'
    have := add_on (sliceY_open hU x') (fun _ _ => rfl)
      ((sliceY_smooth h1 x').differentiableOn (by norm_num))
      ((sliceY_smooth h2 x').differentiableOn (by norm_num)) y hx'
    rw [this]; rfl
  have i1 := inner_smooth hU h1 y v
  have i2 := inner_smooth hU h2 y v
  have Q5 := add_on hSx Q4 (i1.differentiableOn (by norm_num)) (i2.differentiableOn (by norm_num))
  have Q6 := add_on hSx Q5
    ((i1.fderiv_of_isOpen hSx (m := 1) (by norm_num)).differentiableOn (by norm_num))
    ((i2.fderiv_of_isOpen hSx (m := 1) (by norm_num)).differentiableOn (by norm_num))
  exact ⟨Q2 x hx, Q3 x hx, Q4 x hx, Q5 x hx, Q6 x hx⟩

lemma J1_smooth (k : ℝ) (hk : 0 < k) (a : ℝ) :
    ContDiffOn ℝ 3 (fun p : R2 × R2 => Phi k p.1 p.2 - Phi k p.1 (RoughSurfaceScattering.refl a p.2))
      (O a) := by
  intro p hp
  obtain ⟨hxy, hxr, -⟩ := hp
  have hsub : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have hsubr : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) :=
    contDiff_fst.sub ((GCD.contDiff_refl a).comp contDiff_snd)
  have e1 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => GCD.PhiZ k (p.1 - p.2)) p :=
    ContDiffAt.comp (g := GCD.PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2) p
      (GCD.contDiffAt_PhiZ k (p.1 - p.2) (sub_ne_zero.2 hxy)) hsub.contDiffAt
  have e2 : ContDiffAt ℝ ∞ (fun p : R2 × R2 => GCD.PhiZ k (p.1 - RoughSurfaceScattering.refl a p.2)) p :=
    ContDiffAt.comp (g := GCD.PhiZ k) (f := fun p : R2 × R2 => p.1 - RoughSurfaceScattering.refl a p.2) p
      (GCD.contDiffAt_PhiZ k (p.1 - RoughSurfaceScattering.refl a p.2) (sub_ne_zero.2 hxr)) hsubr.contDiffAt
  have h : ContDiffAt ℝ ∞ (fun p : R2 × R2 => Phi k p.1 p.2 - Phi k p.1 (RoughSurfaceScattering.refl a p.2)) p := by
    refine (e1.sub e2).congr_of_eventuallyEq ?_
    have o1 : IsOpen {p : R2 × R2 | p.1 - p.2 ≠ 0} := isOpen_ne_fun hsub.continuous continuous_const
    have o2 : IsOpen {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} :=
      isOpen_ne_fun hsubr.continuous continuous_const
    filter_upwards [o1.mem_nhds (show p ∈ {p : R2 × R2 | p.1 - p.2 ≠ 0} from sub_ne_zero.2 hxy),
      o2.mem_nhds (show p ∈ {p : R2 × R2 | p.1 - RoughSurfaceScattering.refl a p.2 ≠ 0} from
        sub_ne_zero.2 hxr)] with q hq1 hq2
    rw [GCD.Phi_eq_PhiZ k hk q.1 q.2 (sub_ne_zero.1 hq1),
      GCD.Phi_eq_PhiZ k hk q.1 (RoughSurfaceScattering.refl a q.2) (sub_ne_zero.1 hq2)]
  exact (h.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt

lemma J2_smooth (k : ℝ) (hk : 0 < k) (a : ℝ) :
    ContDiffOn ℝ 3 (fun p : R2 × R2 => 2 * Phi k p.1 (RoughSurfaceScattering.refl a p.2) +
      Pimp k 1 (p.1 - RoughSurfaceScattering.refl a p.2)) (O a) := by
  have hG := Φ_smooth k hk a
  have h1 := J1_smooth k hk a
  refine (hG.sub h1).congr fun p _ => ?_
  simp only [Φ, Gimp]; ring

end GFS

namespace GFA
open GND

lemma tr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : R2 → E) (d x : R2) :
    fderiv ℝ (fun x' => h (x' - d)) x = fderiv ℝ h (x - d) := by
  simp only [sub_eq_add_neg]; exact fderiv_comp_add_right (f := h) (-d)

lemma tr2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : R2 → E) (d x : R2) :
    fderiv ℝ (fun x'' => fderiv ℝ (fun x' => h (x' - d)) x'') x =
      fderiv ℝ (fun z => fderiv ℝ h z) (x - d) := by
  have : (fun x'' => fderiv ℝ (fun x' => h (x' - d)) x'') = fun x'' => fderiv ℝ h (x'' - d) :=
    funext fun x'' => tr h d x''
  rw [this, tr (fun z => fderiv ℝ h z) d x]

noncomputable def Rlin : R2 →ₗ[ℝ] R2 where
  toFun v := pt (v 0) (-(v 1))
  map_add' u v := by ext i; fin_cases i <;> simp [pt] <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp [pt]

noncomputable def Rl : R2 →L[ℝ] R2 := LinearMap.toContinuousLinearMap Rlin

lemma Rl_apply (v : R2) : Rl v = pt (v 0) (-(v 1)) := rfl

lemma norm_Rl (v : R2) : ‖Rl v‖ = ‖v‖ := by
  rw [Rl_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [pt]

lemma refl_eq (a : ℝ) (y : R2) :
    RoughSurfaceScattering.refl a y = pt 0 (2 * a) + Rl y := by
  ext i; fin_cases i <;> simp [RoughSurfaceScattering.refl, pt, Rl_apply] <;> ring

lemma Phi_shift (k : ℝ) (x y : R2) : Phi k x y = Phi k (x - y) 0 := by
  simp [Phi]

section Aff
variable {g : R2 → ℂ} {V : Set R2} (hV : IsOpen V) (hg : ∀ z ∈ V, ContDiffAt ℝ ∞ g z)
  (c : R2) (L : R2 →L[ℝ] R2) (y v : R2)
include hV hg

lemma ydir (x' : R2) (hx' : x' - (c + L y) ∈ V) :
    fderiv ℝ (fun y' => g (x' - (c + L y'))) y v = -(fderiv ℝ g (x' - (c + L y)) (L v)) := by
  have hd : DifferentiableAt ℝ g (x' - (c + L y)) :=
    (hg _ hx').differentiableAt (by simp)
  have hi : HasFDerivAt (fun y' => x' - (c + L y')) (-L) y := by
    have := ((L.hasFDerivAt (x := y)).const_add c).const_sub x'
    simpa using this
  rw [show (fun y' => g (x' - (c + L y'))) = g ∘ (fun y' => x' - (c + L y')) from rfl,
    (hd.hasFDerivAt.comp y hi).fderiv]
  simp

lemma aff5 (x : R2) (hw : x - (c + L y) ∈ V) :
    fderiv ℝ (fun x' => fderiv ℝ (fun y' => g (x' - (c + L y'))) y v) x =
      -fderiv ℝ (fun z => fderiv ℝ g z (L v)) (x - (c + L y)) := by
  have hS : IsOpen {x' : R2 | x' - (c + L y) ∈ V} :=
    hV.preimage (continuous_id.sub continuous_const)
  have hev : (fun x' => fderiv ℝ (fun y' => g (x' - (c + L y'))) y v) =ᶠ[𝓝 x]
      fun x' => -(fun z => fderiv ℝ g z (L v)) (x' - (c + L y)) := by
    filter_upwards [hS.mem_nhds hw] with x' hx' using ydir hV hg c L y v x' hx'
  rw [hev.fderiv_eq]
  have := fderiv_neg (𝕜 := ℝ) (f := fun x' => (fun z => fderiv ℝ g z (L v)) (x' - (c + L y)))
    (x := x)
  simp only [Pi.neg_def] at this
  rw [this, tr (fun z => fderiv ℝ g z (L v))]

lemma aff6 (x : R2) (hw : x - (c + L y) ∈ V) :
    fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => g (x' - (c + L y'))) y v) x'') x =
      -fderiv ℝ (fun z' => fderiv ℝ (fun z => fderiv ℝ g z (L v)) z') (x - (c + L y)) := by
  have hS : IsOpen {x' : R2 | x' - (c + L y) ∈ V} :=
    hV.preimage (continuous_id.sub continuous_const)
  have hev : (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => g (x' - (c + L y'))) y v) x'')
      =ᶠ[𝓝 x] fun x'' => -(fun z' => fderiv ℝ (fun z => fderiv ℝ g z (L v)) z') (x'' - (c + L y)) := by
    filter_upwards [hS.mem_nhds hw] with x'' hx'' using aff5 hV hg c L y v x'' hx''
  rw [hev.fderiv_eq]
  have := fderiv_neg (𝕜 := ℝ)
    (f := fun x'' => (fun z' => fderiv ℝ (fun z => fderiv ℝ g z (L v)) z') (x'' - (c + L y)))
    (x := x)
  simp only [Pi.neg_def] at this
  rw [this, tr (fun z' => fderiv ℝ (fun z => fderiv ℝ g z (L v)) z')]

end Aff

lemma Phi0_smooth (k : ℝ) (hk : 0 < k) (z : R2) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => Phi k z 0) z := by
  refine (GCD.contDiffAt_PhiZ k z hz).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with z' hz'
  rw [GCD.Phi_eq_PhiZ k hk z' 0 hz', sub_zero]

def VI : Set R2 := {z | z ≠ 0 ∧ 0 < ‖z‖ + z 1}

lemma isOpen_VI : IsOpen VI :=
  isOpen_ne.inter (isOpen_lt continuous_const
    (continuous_norm.add ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)))

lemma H_smooth (k : ℝ) (hk : 0 < k) :
    ∀ z ∈ VI, ContDiffAt ℝ ∞ (fun z => 2 * Phi k z 0 + Pimp k 1 z) z := by
  intro z hz
  exact (contDiffAt_const.mul (Phi0_smooth k hk z hz.1)).add (contDiffAt_Pimp' k hk z hz.1 hz.2)

end GFA

namespace GFM
open GND GFA GFS

lemma Rl_eq (v : R2) : Rl v = v - (2 * v 1) • pt 0 1 := by
  ext i; fin_cases i <;> simp [Rl_apply, pt] <;> ring

lemma Gsm {F : R2 → ℂ} {z : R2} (hF : ContDiffAt ℝ ∞ F z) (u : R2) :
    ContDiffAt ℝ 2 (fun z => fderiv ℝ F z u) z :=
  (hF.fderiv_right (m := 2) (WithTop.coe_le_coe.2 le_top)).clm_apply
    contDiffAt_const

lemma fneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : R2 → E) :
    (fun z => fderiv ℝ (fun z => -h z) z) = fun z => -fderiv ℝ h z := by
  funext z; exact fderiv_neg (f := h) (x := z)

lemma key {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B D : E) (c Cr : ℝ)
    (h1 : ‖A - B‖ ≤ Cr) (h2 : ‖D‖ ≤ Cr) (hc : |c| ≤ 2) :
    ‖-(A - B) + c • D‖ ≤ 3 * Cr := by
  have h0 : 0 ≤ Cr := (norm_nonneg _).trans h2
  calc ‖-(A - B) + c • D‖ ≤ ‖A - B‖ + |c| * ‖D‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ Cr + 2 * Cr := add_le_add h1 (mul_le_mul hc h2 (norm_nonneg _) (by norm_num))
    _ = 3 * Cr := by ring

end GFM

open GFA GND GFS GFM

set_option maxHeartbeats 2000000 in
theorem solution (k : ℝ) (hk : 0 < k) (a B : ℝ) :
    ∃ R C : ℝ, ∀ x y : R2, a < x 1 → x 1 ≤ B → a < y 1 → y 1 ≤ B → R ≤ |x 0 - y 0| →
      ∀ v : R2, ‖v‖ ≤ 1 →
      ‖(Phi k x y - Phi k x (refl a y))‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => (Phi k x' y - Phi k x' (refl a y))) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => (Phi k x' y - Phi k x' (refl a y))) x'') x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y' => (Phi k x y' - Phi k x (refl a y'))) y v‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => fderiv ℝ (fun y' => (Phi k x' y' - Phi k x' (refl a y'))) y v) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => (Phi k x' y' - Phi k x' (refl a y'))) y v) x'')
          x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨R, C, hL⟩ := Phi_vertical_difference_decay k hk (2 * (B - a))
  refine ⟨max R 1, 3 * C, fun x y hx1 hxB hy1 hyB hR v hv => ?_⟩
  set F : R2 → ℂ := fun z => Phi k z 0 with hFdef
  set g2 : R2 → ℂ := fun z => -F z with hg2
  set c : R2 := pt 0 (2 * a)
  set I : R2 →L[ℝ] R2 := ContinuousLinearMap.id ℝ R2
  have e : ∀ x' y' : R2, Phi k x' y' - Phi k x' (RoughSurfaceScattering.refl a y') =
      F (x' - ((0 : R2) + I y')) + g2 (x' - (c + Rl y')) := by
    intro x' y'
    rw [Phi_shift k x' y', Phi_shift k x' (RoughSurfaceScattering.refl a y'), refl_eq]
    simp only [hFdef, hg2, I, ContinuousLinearMap.id_apply, zero_add]; ring
  simp only [e]
  set w := x - ((0 : R2) + I y) with hw
  set w' := x - (c + Rl y) with hw'
  have hw0 : w 0 = x 0 - y 0 := by simp [hw, I]
  have hw'0 : w' 0 = x 0 - y 0 := by
    rw [hw', ← refl_eq]; simp [RoughSurfaceScattering.refl, pt]
  have hw1 : w 1 = x 1 - y 1 := by simp [hw, I]
  have hw'1 : w' 1 = x 1 + y 1 - 2 * a := by
    rw [hw', ← refl_eq]; simp [RoughSurfaceScattering.refl, pt]; ring
  have hR' : R ≤ |x 0 - y 0| := (le_max_left _ _).trans hR
  have hd1 : 1 ≤ |x 0 - y 0| := (le_max_right _ _).trans hR
  have hm1 : |w 1| ≤ 2 * (B - a) := by rw [hw1, abs_le]; constructor <;> linarith
  have hm2 : |w' 1| ≤ 2 * (B - a) := by rw [hw'1, abs_le]; constructor <;> linarith
  have hne : ∀ z : R2, z 0 = x 0 - y 0 → z ≠ 0 := by
    intro z hz h; rw [h] at hz; simp at hz; rw [← hz] at hd1; simp at hd1; linarith
  have hwV : w ≠ 0 := hne w hw0
  have hw'V : w' ≠ 0 := hne w' hw'0
  obtain ⟨l1, l2, l3, l4, l5, -, -, -⟩ := hL w w' (by rw [hw0, hw'0]) (by rw [hw0]; exact hR')
    hm1 hm2 v hv
  obtain ⟨-, -, -, -, -, m6, m7, m8⟩ := hL w' w (by rw [hw0, hw'0]) (by rw [hw'0]; exact hR')
    hm2 hm1 v hv
  rw [hw0] at l1 l2 l3 l4 l5; rw [hw'0] at m6 m7 m8
  have hv1 : |2 * v 1| ≤ 2 := by
    rw [abs_mul, abs_two]; have := coord_le' v 1; linarith
  -- smoothness
  have V0 : IsOpen {z : R2 | z ≠ 0} := isOpen_ne
  have hF : ∀ z ∈ {z : R2 | z ≠ 0}, ContDiffAt ℝ ∞ F z := fun z hz => Phi0_smooth k hk z hz
  have hg : ∀ z ∈ {z : R2 | z ≠ 0}, ContDiffAt ℝ ∞ g2 z := fun z hz => (hF z hz).neg
  -- joint smoothness
  set U : Set (R2 × R2) := {p | p.1 - ((0 : R2) + I p.2) ≠ 0 ∧ p.1 - (c + Rl p.2) ≠ 0}
  have hA1 : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - ((0 : R2) + I p.2)) :=
    contDiff_fst.sub (contDiff_const.add (I.contDiff.comp contDiff_snd))
  have hA2 : ContDiff ℝ ∞ (fun p : R2 × R2 => p.1 - (c + Rl p.2)) :=
    contDiff_fst.sub (contDiff_const.add (Rl.contDiff.comp contDiff_snd))
  have hU : IsOpen U :=
    (isOpen_ne_fun hA1.continuous continuous_const).inter (isOpen_ne_fun hA2.continuous continuous_const)
  have hJ1 : ContDiffOn ℝ 3 (fun p : R2 × R2 => F (p.1 - ((0 : R2) + I p.2))) U := by
    intro p hp
    exact ((ContDiffAt.comp (g := F) (f := fun p : R2 × R2 => p.1 - ((0 : R2) + I p.2)) p
      (hF _ hp.1) hA1.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  have hJ2 : ContDiffOn ℝ 3 (fun p : R2 × R2 => g2 (p.1 - (c + Rl p.2))) U := by
    intro p hp
    exact ((ContDiffAt.comp (g := g2) (f := fun p : R2 × R2 => p.1 - (c + Rl p.2)) p
      (hg _ hp.2) hA2.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
  have hp : (x, y) ∈ U := ⟨hwV, hw'V⟩
  obtain ⟨e2, e3, e4, e5, e6⟩ := six_add hU hJ1 hJ2 hp v
  simp only at e2 e3 e4 e5 e6
  rw [e2, e3, e4, e5, e6]
  -- the individual terms
  have t2 := tr F ((0 : R2) + I y) x
  have t2' := tr g2 (c + Rl y) x
  have t3 := tr2 F ((0 : R2) + I y) x
  have t3' := tr2 g2 (c + Rl y) x
  rw [t2, t2', t3, t3', ydir V0 hF 0 I y v x hwV, ydir V0 hg c Rl y v x hw'V,
    aff5 V0 hF 0 I y v x hwV, aff5 V0 hg c Rl y v x hw'V,
    aff6 V0 hF 0 I y v x hwV, aff6 V0 hg c Rl y v x hw'V]
  rw [← hw, ← hw']
  have ng1 : fderiv ℝ g2 = fun z => -fderiv ℝ F z := fneg F
  have ng2 : (fun z => fderiv ℝ g2 z) = fun z => -fderiv ℝ F z := fneg F
  simp only [ng1, I, ContinuousLinearMap.id_apply]
  set ρ := (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ))
  have hC0 : 0 ≤ C * ρ := (norm_nonneg _).trans l1
  have h3 : ∀ t : ℝ, t ≤ C * ρ → t ≤ 3 * C * ρ := fun t ht => by nlinarith
  set Gv : R2 → ℂ := fun z => fderiv ℝ F z v
  set Ge : R2 → ℂ := fun z => fderiv ℝ F z (pt 0 1)
  set cc : ℝ := 2 * v 1
  have hcc : |cc| ≤ 2 := hv1
  have hcc' : |-cc| ≤ 2 := by rw [abs_neg]; exact hv1
  have hfun : (fun z => (-fderiv ℝ F z) (Rl v)) = fun z => -(Gv z) + cc • Ge z := by
    funext z; rw [Rl_eq]
    simp only [Gv, Ge, cc, ContinuousLinearMap.neg_apply, map_sub, map_smul]; module
  have hFw' := hF w' hw'V
  have dGv : DifferentiableAt ℝ Gv w' := (Gsm hFw' v).differentiableAt (by norm_num)
  have dGe : DifferentiableAt ℝ Ge w' := (Gsm hFw' (pt 0 1)).differentiableAt (by norm_num)
  have q5 : fderiv ℝ (fun z => -(Gv z) + cc • Ge z) w' = -fderiv ℝ Gv w' + cc • fderiv ℝ Ge w' := by
    exact ((dGv.hasFDerivAt.neg).add (dGe.hasFDerivAt.const_smul cc)).fderiv
  have q6 : fderiv ℝ (fun z' => fderiv ℝ (fun z => -(Gv z) + cc • Ge z) z') w' =
      -fderiv ℝ (fun z => fderiv ℝ Gv z) w' + cc • fderiv ℝ (fun z => fderiv ℝ Ge z) w' := by
    have hev : (fun z' => fderiv ℝ (fun z => -(Gv z) + cc • Ge z) z') =ᶠ[𝓝 w']
        fun z' => -fderiv ℝ Gv z' + cc • fderiv ℝ Ge z' := by
      filter_upwards [V0.mem_nhds hw'V] with z hz
      have a1 : DifferentiableAt ℝ Gv z := (Gsm (hF z hz) v).differentiableAt (by norm_num)
      have a2 : DifferentiableAt ℝ Ge z := (Gsm (hF z hz) (pt 0 1)).differentiableAt (by norm_num)
      exact ((a1.hasFDerivAt.neg).add (a2.hasFDerivAt.const_smul cc)).fderiv
    have b1 : DifferentiableAt ℝ (fun z => fderiv ℝ Gv z) w' :=
      ((Gsm hFw' v).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have b2 : DifferentiableAt ℝ (fun z => fderiv ℝ Ge z) w' :=
      ((Gsm hFw' (pt 0 1)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [hev.fderiv_eq]
    exact ((b1.hasFDerivAt.neg).add (b2.hasFDerivAt.const_smul cc)).fderiv
  have n3 : fderiv ℝ (fun z => -fderiv ℝ F z) w' = -fderiv ℝ (fun z => fderiv ℝ F z) w' :=
    fderiv_neg (f := fun z => fderiv ℝ F z) (x := w')
  rw [hfun, q5, q6, n3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply h3; simpa [hg2, ← sub_eq_add_neg] using l1
  · apply h3; rw [← sub_eq_add_neg]; exact l2
  · apply h3; convert l3 using 2; first | exact (sub_eq_add_neg _ _).symm | module | abel
  · have ev : -(fderiv ℝ F w) v + -(-fderiv ℝ F w') (Rl v) =
        -(fderiv ℝ F w v - fderiv ℝ F w' v) + (-cc) • fderiv ℝ F w' (pt 0 1) := by
      rw [Rl_eq]; simp only [cc, ContinuousLinearMap.neg_apply, map_sub, map_smul, neg_neg]
      module
    rw [ev, mul_assoc]
    refine key _ _ _ (-cc) _ ?_ m6 hcc'
    rw [← ContinuousLinearMap.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc ‖fderiv ℝ F w - fderiv ℝ F w'‖ * ‖v‖ ≤ ‖fderiv ℝ F w - fderiv ℝ F w'‖ * 1 :=
          mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ C * ρ := by rw [mul_one]; exact l2
  · have ev : -fderiv ℝ Gv w + -(-fderiv ℝ Gv w' + cc • fderiv ℝ Ge w') =
        -(fderiv ℝ Gv w - fderiv ℝ Gv w') + (-cc) • fderiv ℝ Ge w' := by module
    rw [ev, mul_assoc]; exact key _ _ _ (-cc) _ l4 m7 hcc'
  · have ev : -fderiv ℝ (fun z' => fderiv ℝ Gv z') w + -(-fderiv ℝ (fun z => fderiv ℝ Gv z) w' +
        cc • fderiv ℝ (fun z => fderiv ℝ Ge z) w') =
        -(fderiv ℝ (fun z => fderiv ℝ Gv z) w - fderiv ℝ (fun z => fderiv ℝ Gv z) w') +
          (-cc) • fderiv ℝ (fun z => fderiv ℝ Ge z) w' := by
      module
    rw [ev, mul_assoc]
    have h0 : 0 ≤ C * ρ := hC0
    calc _ ≤ ‖-(fderiv ℝ (fun z => fderiv ℝ Gv z) w - fderiv ℝ (fun z => fderiv ℝ Gv z) w')‖ +
          ‖(-cc) • fderiv ℝ (fun z => fderiv ℝ Ge z) w'‖ := ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ C * ρ + 2 * (C * ρ) := by
          rw [ContinuousLinearMap.opNorm_neg]
          refine add_le_add l5 ((ContinuousLinearMap.opNorm_smul_le _ _).trans ?_)
          rw [Real.norm_eq_abs]
          exact mul_le_mul hcc' m8 (norm_nonneg _) (by norm_num)
      _ = 3 * (C * ρ) := by ring
