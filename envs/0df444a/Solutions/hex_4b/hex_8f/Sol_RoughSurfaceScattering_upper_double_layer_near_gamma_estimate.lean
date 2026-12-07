-- Prove2me | solution 1 for RoughSurfaceScattering.upper_double_layer_near_gamma_estimate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T13:47:06.845453+00:00
-- url     : https://prove2.me/submissions/b2bcf629-d746-44f9-ac16-ea5f62e2d731

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d0.hex_7e.Thm_RoughSurfaceScattering_impedance_kernel_bounds
import Theorems.hex_55.hex_b8.Thm_RoughSurfaceScattering_impedance_kernel_regularity_upper
import Theorems.hex_f8.hex_c5.Thm_RoughSurfaceScattering_Gimp_offdiag_decay

open MeasureTheory Complex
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
      rw [integral_add hA' hB', MeasureTheory.integral_smul, MeasureTheory.integral_smul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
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
    rw [MeasureTheory.integral_const_mul, integral_add (i0.const_mul _) (i1.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rfl
  have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  convert congrArg (fun X => (‖z‖ : ℂ) * Complex.exp (I * k * ‖z‖) / Real.pi * X) hint using 1
  field_simp


lemma contDiffAt_Pimp (k : ℝ) (hk : 0 < k) (z0 : R2) (hz : 0 < z0 1) :
    ContDiffAt ℝ 2 (Pimp k 1) z0 := by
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
  have hn : ContDiffAt ℝ 2 (fun z : R2 => ‖z‖) z0 := contDiffAt_norm ℝ hz0
  have hc : ContDiffAt ℝ 2 (fun z : R2 => z 1) z0 := by
    have : ContDiff ℝ 2 (fun z : R2 => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact this.contDiffAt
  have ha : ContDiffAt ℝ 2 (fun z : R2 => (‖z‖ + z 1) / ‖z‖) z0 :=
    (hn.add hc).div hn hr0.ne'
  have hq : ContDiffAt ℝ 2 (fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := hn.prodMk ha
  have hqΩ : (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) ∈ Ω := ⟨hr0, div_pos (by linarith) hr0⟩
  have hL : ∀ n m : ℕ, ContDiffAt ℝ 2 (fun z : R2 => L k n m (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := by
    intro n m
    have h := contDiffOn_L k hk 2 n m
    have h' : ContDiffAt ℝ 2 (L k n m) (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) := by
      have := h.contDiffAt (isOpen_Ω.mem_nhds hqΩ)
      exact_mod_cast this
    exact ContDiffAt.comp (g := L k n m) (f := fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 h' hq
  have hof : ∀ g : R2 → ℝ, ContDiffAt ℝ 2 g z0 → ContDiffAt ℝ 2 (fun z => ((g z : ℝ) : ℂ)) z0 :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp z0 hg
  have hexp : ContDiffAt ℝ 2 (fun z : R2 => Complex.exp (I * k * ‖z‖)) z0 := by
    have h1 : ContDiffAt ℝ 2 (fun z : R2 => I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)) z0 :=
      contDiffAt_const.mul (hof _ hn)
    exact h1.cexp
  have hH : ContDiffAt ℝ 2 (fun z : R2 => Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖))) z0 :=
    (hexp.div_const _).mul (((hof _ ha).mul (hL 0 2)).add
      ((contDiffAt_const.mul ((hof _ ha).sub contDiffAt_const)).mul (hL 1 2)))
  refine hH.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz0V] with z hzV
  exact Pimp_eq k hk z hzV.1 hzV.2

lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) :
    ContDiff ℝ 2 (fun t : ℝ => ∑' n, c n * t ^ n) := by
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

lemma contDiff_PJ : ContDiff ℝ 2 PJ := by
  refine contDiff_powerSeries cJ fun r hr => ?_
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS : ContDiff ℝ 2 PS := by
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

lemma contDiff_tq (k : ℝ) : ContDiff ℝ 2 (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_aF (k : ℝ) : ContDiff ℝ 2 (aF k) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))

lemma contDiff_bF (k : ℝ) : ContDiff ℝ 2 (bF k) := by
  have h1 : ContDiff ℝ 2 (fun y : R2 => (PJ (tq k y) : ℂ)) := contDiff_aF k
  have h2 : ContDiff ℝ 2 (fun y : R2 =>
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

lemma contDiffAt_PhiZ (k : ℝ) (z : R2) (hz : z ≠ 0) : ContDiffAt ℝ 2 (PhiZ k) z := by
  have hn : ContDiffAt ℝ 2 (fun z : R2 => ‖z‖) z := contDiffAt_norm ℝ hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : ContDiffAt ℝ 2 (fun z : R2 => 1 / ‖z‖) z := contDiffAt_const.div hn hpos.ne'
  have hlog : ContDiffAt ℝ 2 (fun z : R2 => Real.log (1 / ‖z‖)) z :=
    (Real.contDiffAt_log.mpr (by positivity)).comp z hinv
  have hreal : ContDiffAt ℝ 2 (fun z : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖z‖)) z :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 2
      (fun z : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖z‖) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hreal
  exact ((contDiff_aF k).contDiffAt.mul hc).add (contDiff_bF k).contDiffAt


lemma contDiff_refl (a : ℝ) : ContDiff ℝ 2 (RoughSurfaceScattering.refl a) := by
  unfold RoughSurfaceScattering.refl pt
  have e : (fun y : R2 => !₂[y 0, 2 * a - y 1]) =
      fun y => (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![y 0, 2 * a - y 1] := rfl
  rw [e]
  refine (LinearEquiv.toContinuousLinearEquiv
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).contDiff.comp ?_
  refine contDiff_pi.2 fun i => ?_
  have h0 : ContDiff ℝ 2 (fun y : R2 => y 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ 2 (fun y : R2 => y 1) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  fin_cases i
  · simpa using h0
  · simpa using contDiff_const.sub h1

lemma refl_one (a : ℝ) (y : R2) : RoughSurfaceScattering.refl a y 1 = 2 * a - y 1 := by simp [RoughSurfaceScattering.refl, pt]

end GCD

open MeasureTheory Set intervalIntegral

namespace SLN

lemma ii_abs_rpow (r : ℝ) (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => |s| ^ r) volume a b := by
  have h1 : IntervalIntegrable (fun s : ℝ => |s| ^ r) volume 0 (max |a| |b|) := by
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := max |a| |b|) hr).congr ?_
    intro s hs
    rw [uIoc_of_le (le_max_of_le_left (abs_nonneg a))] at hs
    simp [abs_of_pos hs.1]
  have h2 : IntervalIntegrable (fun s : ℝ => |s| ^ r) volume (-max |a| |b|) 0 := by
    have := h1.comp_sub_left 0
    simpa using this.symm
  have h3 := h2.trans h1
  refine h3.mono_set ?_
  have m0 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
  rw [uIcc_of_le (by linarith : -max |a| |b| ≤ max |a| |b|)]
  intro s hs
  rw [mem_uIcc] at hs
  have ha := neg_abs_le a; have ha' := le_abs_self a
  have hb := neg_abs_le b; have hb' := le_abs_self b
  have m1 := le_max_left |a| |b|; have m2 := le_max_right |a| |b|
  constructor <;> rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith

lemma int_abs_rpow (r : ℝ) (hr : -1 < r) (A : ℝ) (hA : 0 ≤ A) :
    ∫ s in (-A)..A, |s| ^ r = 2 * A ^ (r + 1) / (r + 1) := by
  have h0 : ∫ s in (0:ℝ)..A, |s| ^ r = A ^ (r + 1) / (r + 1) := by
    have := integral_rpow (a := 0) (b := A) (Or.inl hr)
    rw [Real.zero_rpow (by linarith), sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hA] at hs
    simp [abs_of_pos hs.1]
  have hn : ∫ s in (-A)..0, |s| ^ r = A ^ (r + 1) / (r + 1) := by
    rw [← h0]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := A) (fun s : ℝ => |s| ^ r)
    simp only [abs_neg, neg_zero] at this
    rw [this]
  rw [← integral_add_adjacent_intervals (ii_abs_rpow r hr _ _) (ii_abs_rpow r hr _ _), hn, h0]
  ring

/-- `∫_a^b |t - c|^r ≤ 2 A^(r+1)/(r+1)` with `A = |a-c| + |b-c|`. -/
lemma int_abs_sub_rpow_le (r : ℝ) (hr : -1 < r) (a b c : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, |t - c| ^ r ≤ 2 * (|a - c| + |b - c|) ^ (r + 1) / (r + 1) := by
  set A := |a - c| + |b - c|
  have hA : 0 ≤ A := by positivity
  rw [intervalIntegral.integral_comp_sub_right (fun s => |s| ^ r), ← int_abs_rpow r hr A hA]
  refine intervalIntegral.integral_mono_interval ?_ (by linarith) ?_ ?_
    (ii_abs_rpow r hr _ _)
  · have := neg_abs_le (a - c); have : 0 ≤ |b - c| := abs_nonneg _; linarith
  · have := le_abs_self (b - c); have : 0 ≤ |a - c| := abs_nonneg _; linarith
  · exact Filter.Eventually.of_forall fun s => Real.rpow_nonneg (abs_nonneg s) _

/-- `∫_a^b d/(d² + (t-c)²/4) ≤ 2π`. -/
lemma int_cauchy_le (d c a b : ℝ) (hd : 0 < d) (hab : a ≤ b) :
    ∫ t in a..b, d / (d ^ 2 + (t - c) ^ 2 / 4) ≤ 2 * Real.pi := by
  have key : ∀ t, d / (d ^ 2 + (t - c) ^ 2 / 4) = (2 * d)⁻¹ * 2 * (1 + ((2 * d)⁻¹ * t - (2 * d)⁻¹ * c) ^ 2)⁻¹ := by
    intro t; field_simp; ring
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_comp_mul_sub (fun s => (1 + s ^ 2)⁻¹) (c := (2 * d)⁻¹)
    (by positivity) ((2 * d)⁻¹ * c) (a := a) (b := b)
  rw [this, integral_inv_one_add_sq, smul_eq_mul]
  have h1 := Real.arctan_lt_pi_div_two ((2 * d)⁻¹ * b - (2 * d)⁻¹ * c)
  have h2 := Real.neg_pi_div_two_lt_arctan ((2 * d)⁻¹ * a - (2 * d)⁻¹ * c)
  rw [inv_inv]
  set X := Real.arctan ((2 * d)⁻¹ * b - (2 * d)⁻¹ * c) - Real.arctan ((2 * d)⁻¹ * a - (2 * d)⁻¹ * c)
  have : (2 * d)⁻¹ * 2 * ((2 * d) * X) = 2 * X := by field_simp
  rw [this]; linarith

end SLN

open MeasureTheory Set intervalIntegral

namespace SLN

def gg (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (p - t) ^ 2 + (q - f t) ^ 2

lemma gg_nonneg (f : ℝ → ℝ) (p q t : ℝ) : 0 ≤ gg f p q t := by unfold gg; positivity

lemma near_min (f : ℝ → ℝ) (hf : Continuous f) (p q : ℝ) :
    ∃ c, ∀ t, gg f p q c ≤ gg f p q t := by
  set M := gg f p q p
  have hM : 0 ≤ M := gg_nonneg f p q p
  have hgc : Continuous (gg f p q) := by unfold gg; fun_prop
  obtain ⟨c, hcK, hc⟩ := (isCompact_Icc (a := p - (M + 1)) (b := p + (M + 1))).exists_isMinOn
    ⟨p, by constructor <;> linarith⟩ hgc.continuousOn
  refine ⟨c, fun t => ?_⟩
  by_cases ht : t ∈ Icc (p - (M + 1)) (p + (M + 1))
  · exact hc ht
  · have hpK : p ∈ Icc (p - (M + 1)) (p + (M + 1)) := ⟨by linarith, by linarith⟩
    have h1 := hc hpK
    simp only [mem_Icc, not_and_or, not_le] at ht
    have : (M + 1) ^ 2 < (p - t) ^ 2 := by
      rcases ht with h | h <;> nlinarith
    have : M < gg f p q t := by unfold gg; nlinarith [sq_nonneg (q - f t)]
    exact le_trans h1 (by simp only [M] at *; linarith)

lemma gg_hasDeriv (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (p q t : ℝ) :
    HasDerivAt (gg f p q) (-2 * ((p - t) + (q - f t) * deriv f t)) t := by
  unfold gg
  have h1 := (hasDerivAt_pow 2 (p - t)).comp t ((hasDerivAt_id t).const_sub p)
  have h2 := (hasDerivAt_pow 2 (q - f t)).comp t ((hfd t).hasDerivAt.const_sub q)
  refine (h1.add h2).congr_deriv ?_
  simp only [id, Nat.cast_ofNat]; ring

lemma near_orth (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (p q c : ℝ)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) :
    (p - c) + (q - f c) * deriv f c = 0 := by
  have hmin : IsLocalMin (gg f p q) c := Filter.Eventually.of_forall hc
  have := hmin.hasDerivAt_eq_zero (gg_hasDeriv f hfd p q c)
  linarith

lemma near_sep (f : ℝ → ℝ) (p q c : ℝ) (hc : ∀ t, gg f p q c ≤ gg f p q t) (t : ℝ) :
    (t - c) ^ 2 ≤ 4 * gg f p q t := by
  have h := hc t
  unfold gg at *
  nlinarith [sq_nonneg (p - t + (p - c)), sq_nonneg (q - f t + (q - f c)),
    sq_nonneg (f t - f c)]

lemma taylor1 (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (Lf : ℝ)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (c t : ℝ) :
    |f t - f c - (t - c) * deriv f t| ≤ Lf * (t - c) ^ 2 := by
  rcases lt_trichotomy c t with h | h | h
  · obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope f h (hfd.continuous.continuousOn)
      (fun x _ => (hfd x).differentiableWithinAt)
    have : f t - f c = deriv f ξ * (t - c) := by
      rw [hξ']; field_simp [sub_ne_zero.2 h.ne']
    rw [this, show deriv f ξ * (t - c) - (t - c) * deriv f t = (deriv f ξ - deriv f t) * (t - c) by ring,
      abs_mul]
    have h1 := hL ξ t
    have h2 : |ξ - t| ≤ |t - c| := by
      rw [abs_of_neg (by linarith [hξ.2]), abs_of_pos (by linarith)]; linarith [hξ.1]
    have hLf : 0 ≤ Lf := by
      have h3 := hL 0 1; have h4 := abs_nonneg (deriv f 0 - deriv f 1); norm_num at h3; linarith
    calc |deriv f ξ - deriv f t| * |t - c| ≤ Lf * |t - c| * |t - c| :=
          mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_left h2 hLf)) (abs_nonneg _)
      _ = Lf * (t - c) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · subst h; simp
  · obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope f h (hfd.continuous.continuousOn)
      (fun x _ => (hfd x).differentiableWithinAt)
    have : f t - f c = deriv f ξ * (t - c) := by
      rw [hξ']; field_simp [sub_ne_zero.2 h.ne]
      ring
    rw [this, show deriv f ξ * (t - c) - (t - c) * deriv f t = (deriv f ξ - deriv f t) * (t - c) by ring,
      abs_mul]
    have h1 := hL ξ t
    have h2 : |ξ - t| ≤ |t - c| := by
      rw [abs_of_pos (by linarith [hξ.1]), abs_of_neg (by linarith)]; linarith [hξ.2]
    have hLf : 0 ≤ Lf := by
      have h3 := hL 0 1; have h4 := abs_nonneg (deriv f 0 - deriv f 1); norm_num at h3; linarith
    calc |deriv f ξ - deriv f t| * |t - c| ≤ Lf * |t - c| * |t - c| :=
          mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_left h2 hLf)) (abs_nonneg _)
      _ = Lf * (t - c) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end SLN

open MeasureTheory Set intervalIntegral

namespace SLN

section
variable (f : ℝ → ℝ) (p q : ℝ)

noncomputable def EE (t : ℝ) : ℝ := ((p - t) + (q - f t) * deriv f t) / gg f p q t
noncomputable def FF (t : ℝ) : ℝ := ((q - f t) - (p - t) * deriv f t) / gg f p q t

lemma gg_cont (hf : Continuous f) : Continuous (gg f p q) := by unfold gg; fun_prop

lemma EE_cont (hf : Continuous f) (hfc : Continuous (deriv f)) (hpos : ∀ t, 0 < gg f p q t) :
    Continuous (EE f p q) := by
  unfold EE
  exact (by fun_prop : Continuous fun t => (p - t) + (q - f t) * deriv f t).div (gg_cont f p q hf)
    fun t => (hpos t).ne'

lemma FF_cont (hf : Continuous f) (hfc : Continuous (deriv f)) (hpos : ∀ t, 0 < gg f p q t) :
    Continuous (FF f p q) := by
  unfold FF
  exact (by fun_prop : Continuous fun t => (q - f t) - (p - t) * deriv f t).div (gg_cont f p q hf)
    fun t => (hpos t).ne'

lemma int_EE (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (hpos : ∀ t, 0 < gg f p q t)
    (a b : ℝ) :
    ∫ t in a..b, EE f p q t = -(1 / 2) * (Real.log (gg f p q b) - Real.log (gg f p q a)) := by
  have hd : ∀ t, HasDerivAt (fun t => -(1 / 2) * Real.log (gg f p q t)) (EE f p q t) t := by
    intro t
    have := ((gg_hasDeriv f hfd p q t).log (hpos t).ne').const_mul (-(1 / 2))
    refine this.congr_deriv ?_
    unfold EE; field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((EE_cont f p q hfd.continuous hfc hpos).intervalIntegrable _ _)]
  ring

variable {f p q}

lemma FF_abs_le (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (c : ℝ)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) (hpos : 0 < gg f p q c) (t : ℝ) :
    |FF f p q t| ≤ (1 + B ^ 2) * (2 * (Real.sqrt (gg f p q c) /
      (Real.sqrt (gg f p q c) ^ 2 + (t - c) ^ 2 / 4))) + 4 * Lf := by
  set d := Real.sqrt (gg f p q c)
  have hd2 : d ^ 2 = gg f p q c := Real.sq_sqrt (gg_nonneg _ _ _ _)
  have hd0 : 0 < d := Real.sqrt_pos.2 hpos
  have horth := near_orth f hfd p q c hc
  have hsep := near_sep f p q c hc t
  have hgt := hc t
  have hg : 0 < gg f p q t := lt_of_lt_of_le hpos hgt
  have hLf : 0 ≤ Lf := by
    have h3 := hL 0 1; have h4 := abs_nonneg (deriv f 0 - deriv f 1); norm_num at h3; linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have htay := taylor1 f hfd Lf hL c t
  have hnum : (q - f t) - (p - t) * deriv f t = (q - f c) * (1 + deriv f c * deriv f t) -
      (f t - f c - (t - c) * deriv f t) := by
    have : p - c = -((q - f c) * deriv f c) := by linarith
    have hp : p = c - (q - f c) * deriv f c := by linarith
    rw [hp]; ring
  have hd1 : |q - f c| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; unfold gg; nlinarith [sq_nonneg (p - c)]
  have hfc1 : |1 + deriv f c * deriv f t| ≤ 1 + B ^ 2 := by
    have := abs_add_le 1 (deriv f c * deriv f t)
    rw [abs_mul] at this
    have := mul_le_mul (hB c) (hB t) (abs_nonneg _) hB0
    rw [abs_one] at *; nlinarith
  have hnb : |(q - f t) - (p - t) * deriv f t| ≤ d * (1 + B ^ 2) + Lf * (t - c) ^ 2 := by
    rw [hnum]
    refine le_trans (abs_sub _ _) (add_le_add ?_ htay)
    rw [abs_mul]; exact mul_le_mul hd1 hfc1 (abs_nonneg _) hd0.le
  unfold FF
  rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
  have hden : 0 < d ^ 2 + (t - c) ^ 2 / 4 := by positivity
  have hg2 : d ^ 2 + (t - c) ^ 2 / 4 ≤ 2 * gg f p q t := by rw [hd2]; linarith
  have key : d * (1 + B ^ 2) ≤ (1 + B ^ 2) * (2 * (d / (d ^ 2 + (t - c) ^ 2 / 4))) * gg f p q t := by
    rw [show (1 + B ^ 2) * (2 * (d / (d ^ 2 + (t - c) ^ 2 / 4))) * gg f p q t =
      (1 + B ^ 2) * d * (2 * gg f p q t / (d ^ 2 + (t - c) ^ 2 / 4)) by ring]
    rw [mul_comm d]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_div_iff₀ hden]; linarith
  have key2 : Lf * (t - c) ^ 2 ≤ 4 * Lf * gg f p q t := by nlinarith
  linarith

end

lemma Lf_nonneg {f : ℝ → ℝ} {Lf : ℝ} (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) :
    0 ≤ Lf := by
  have h3 := hL 0 1; have h4 := abs_nonneg (deriv f 0 - deriv f 1); norm_num at h3; linarith

lemma err_core (u w g fs ft B Lf tc : ℝ) (hg : 0 < g) (hu : u ^ 2 ≤ g) (hw : w ^ 2 ≤ g)
    (htc : tc ^ 2 ≤ 4 * g) (hfs : |fs| ≤ B) (hft : |fs - ft| ≤ Lf * |tc|) (hLf : 0 ≤ Lf) :
    |(fs - ft) * (u * fs + w)| ≤ 2 * (1 + B) * Lf * g := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hfs
  have hsg := Real.sq_sqrt hg.le
  have hs0 := Real.sqrt_nonneg g
  have hu' : |u| ≤ Real.sqrt g := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu
  have hw' : |w| ≤ Real.sqrt g := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hw
  have ht' : |tc| ≤ 2 * Real.sqrt g := by
    rw [← Real.sqrt_sq_eq_abs, show 2 * Real.sqrt g = Real.sqrt (4 * g) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt htc
  rw [abs_mul]
  have h1 : |u * fs + w| ≤ (B + 1) * Real.sqrt g := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg fs]
  calc |fs - ft| * |u * fs + w| ≤ (Lf * (2 * Real.sqrt g)) * ((B + 1) * Real.sqrt g) :=
        mul_le_mul (le_trans hft (mul_le_mul_of_nonneg_left ht' hLf)) h1 (abs_nonneg _)
          (by positivity)
    _ = 2 * (1 + B) * Lf * Real.sqrt g ^ 2 := by ring
    _ = 2 * (1 + B) * Lf * g := by rw [hsg]

section
variable {f : ℝ → ℝ} {p q : ℝ}

lemma err_u (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (c : ℝ)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) (hpos : 0 < gg f p q c) (t : ℝ) :
    |(p - t) / gg f p q t * (1 + deriv f c ^ 2) - EE f p q t + deriv f c * FF f p q t| ≤
      2 * (1 + B) * Lf := by
  have hg : 0 < gg f p q t := lt_of_lt_of_le hpos (hc t)
  have e : (p - t) / gg f p q t * (1 + deriv f c ^ 2) - EE f p q t + deriv f c * FF f p q t =
      ((deriv f c - deriv f t) * ((p - t) * deriv f c + (q - f t))) / gg f p q t := by
    unfold EE FF; field_simp; ring
  rw [e, abs_div, abs_of_pos hg, div_le_iff₀ hg]
  refine err_core _ _ _ _ _ B Lf (t - c) hg (by unfold gg; nlinarith [sq_nonneg (q - f t)])
    (by unfold gg; nlinarith [sq_nonneg (p - t)]) (near_sep f p q c hc t) (hB c) ?_ (Lf_nonneg hL)
  rw [abs_sub_comm t c]; exact hL c t

lemma err_w (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (c : ℝ)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) (hpos : 0 < gg f p q c) (t : ℝ) :
    |(q - f t) / gg f p q t * (1 + deriv f c ^ 2) - FF f p q t - deriv f c * EE f p q t| ≤
      2 * (1 + B) * Lf := by
  have hg : 0 < gg f p q t := lt_of_lt_of_le hpos (hc t)
  have e : (q - f t) / gg f p q t * (1 + deriv f c ^ 2) - FF f p q t - deriv f c * EE f p q t =
      ((deriv f c - deriv f t) * ((q - f t) * deriv f c + -(p - t))) / gg f p q t := by
    unfold EE FF; field_simp; ring
  rw [e, abs_div, abs_of_pos hg, div_le_iff₀ hg]
  refine err_core _ _ _ _ _ B Lf (t - c) hg (by unfold gg; nlinarith [sq_nonneg (p - t)])
    (by unfold gg; nlinarith [sq_nonneg (q - f t)]) (near_sep f p q c hc t) (hB c) ?_ (Lf_nonneg hL)
  rw [abs_sub_comm t c]; exact hL c t

lemma int_FF_le (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (c : ℝ)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) (hpos : 0 < gg f p q c) (a b : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, |FF f p q t| ≤ (1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (b - a) := by
  have hpos' : ∀ t, 0 < gg f p q t := fun t => lt_of_lt_of_le hpos (hc t)
  set d := Real.sqrt (gg f p q c)
  have hd0 : 0 < d := Real.sqrt_pos.2 hpos
  have hcc : Continuous fun t => d / (d ^ 2 + (t - c) ^ 2 / 4) :=
    continuous_const.div (by fun_prop) fun t => by positivity
  have hbi : IntervalIntegrable (fun t => (1 + B ^ 2) * (2 * (d / (d ^ 2 + (t - c) ^ 2 / 4))) + 4 * Lf)
      volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  refine le_trans (intervalIntegral.integral_mono_on hab
    ((FF_cont f p q hfd.continuous hfc hpos').abs.intervalIntegrable _ _) hbi
    fun t _ => FF_abs_le hfd B Lf hB hL c hc hpos t) ?_
  rw [intervalIntegral.integral_add ((hcc.const_mul 2).const_mul _ |>.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have := int_cauchy_le d c a b hd0 hab
  have hB2 : 0 ≤ 1 + B ^ 2 := by positivity
  nlinarith

/-- Bound for the flat kernel components. -/
lemma int_uw_le (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (c : ℝ)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) (hpos : 0 < gg f p q c) (a b : ℝ) (hab : a ≤ b) :
    |∫ t in a..b, (p - t) / gg f p q t| ≤
      (1 + B) * ((|Real.log (gg f p q b)| + |Real.log (gg f p q a)|) / 2 +
        ((1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (b - a))) + 2 * (1 + B) * Lf * (b - a) ∧
    |∫ t in a..b, (q - f t) / gg f p q t| ≤
      (1 + B) * ((|Real.log (gg f p q b)| + |Real.log (gg f p q a)|) / 2 +
        ((1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (b - a))) + 2 * (1 + B) * Lf * (b - a) := by
  have hpos' : ∀ t, 0 < gg f p q t := fun t => lt_of_lt_of_le hpos (hc t)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set fs := deriv f c
  have hfs : |fs| ≤ B := hB c
  have hk : 0 < 1 + fs ^ 2 := by positivity
  have hgc := gg_cont f p q hfd.continuous
  have hf0 : Continuous f := hfd.continuous
  have hE := EE_cont f p q hfd.continuous hfc hpos'
  have hF := FF_cont f p q hfd.continuous hfc hpos'
  have hu : Continuous fun t => (p - t) / gg f p q t :=
    (by fun_prop : Continuous fun t => p - t).div hgc fun t => (hpos' t).ne'
  have hw : Continuous fun t => (q - f t) / gg f p q t :=
    (by fun_prop : Continuous fun t => q - f t).div hgc fun t => (hpos' t).ne'
  have hiE := int_EE f p q hfd hfc hpos' a b
  have hEb : |∫ t in a..b, EE f p q t| ≤ (|Real.log (gg f p q b)| + |Real.log (gg f p q a)|) / 2 := by
    rw [hiE, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := abs_sub (Real.log (gg f p q b)) (Real.log (gg f p q a)); linarith
  have hFb : |∫ t in a..b, FF f p q t| ≤ (1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (b - a) :=
    le_trans (intervalIntegral.abs_integral_le_integral_abs hab)
      (int_FF_le hfd hfc B Lf hB hL c hc hpos a b hab)
  have hfsF : |fs * ∫ t in a..b, FF f p q t| ≤ B * ((1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (b - a)) := by
    rw [abs_mul]; exact mul_le_mul hfs hFb (abs_nonneg _) hB0
  have herr : ∀ (R : ℝ → ℝ), Continuous R → (∀ t, |R t| ≤ 2 * (1 + B) * Lf) →
      |∫ t in a..b, R t| ≤ 2 * (1 + B) * Lf * (b - a) := by
    intro R _ hR
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := 2 * (1 + B) * Lf) (f := R) fun t _ => by rw [Real.norm_eq_abs]; exact hR t
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
    exact this
  have hX0 : 0 ≤ (1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (b - a) := by
    have := Lf_nonneg hL; have := Real.pi_pos; have : 0 ≤ b - a := by linarith
    positivity
  have hlg : 0 ≤ (|Real.log (gg f p q b)| + |Real.log (gg f p q a)|) / 2 := by positivity
  have hdiv : ∀ X Y : ℝ, X * (1 + fs ^ 2) = Y → |X| ≤ |Y| := by
    intro X Y h
    rw [← h, abs_mul, abs_of_pos hk]
    exact le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg fs])
  constructor
  · set R := fun t => (p - t) / gg f p q t * (1 + fs ^ 2) - EE f p q t + fs * FF f p q t
    have hR : Continuous R := by fun_prop
    have hRb := herr R hR (err_u hfd B Lf hB hL c hc hpos)
    have hsplit : (∫ t in a..b, (p - t) / gg f p q t) * (1 + fs ^ 2) =
        (∫ t in a..b, EE f p q t) - fs * (∫ t in a..b, FF f p q t) + ∫ t in a..b, R t := by
      rw [← intervalIntegral.integral_mul_const]
      have : ∀ t, (p - t) / gg f p q t * (1 + fs ^ 2) = (EE f p q t - fs * FF f p q t) + R t := by
        intro t; simp only [R]; ring
      simp_rw [this]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t => EE f p q t - fs * FF f p q t).intervalIntegrable _ _)
          (hR.intervalIntegrable _ _), intervalIntegral.integral_sub (hE.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t => fs * FF f p q t).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    refine le_trans (hdiv _ _ hsplit) ?_
    have h1 := le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_sub _ _) (add_le_add hEb hfsF)) hRb)
    refine le_trans h1 ?_
    nlinarith [hX0, hlg]
  · set R := fun t => (q - f t) / gg f p q t * (1 + fs ^ 2) - FF f p q t - fs * EE f p q t
    have hR : Continuous R := by fun_prop
    have hRb := herr R hR (err_w hfd B Lf hB hL c hc hpos)
    have hfsE : |fs * ∫ t in a..b, EE f p q t| ≤ B * ((|Real.log (gg f p q b)| + |Real.log (gg f p q a)|) / 2) := by
      rw [abs_mul]; exact mul_le_mul hfs hEb (abs_nonneg _) hB0
    have hsplit : (∫ t in a..b, (q - f t) / gg f p q t) * (1 + fs ^ 2) =
        (∫ t in a..b, FF f p q t) + fs * (∫ t in a..b, EE f p q t) + ∫ t in a..b, R t := by
      rw [← intervalIntegral.integral_mul_const]
      have : ∀ t, (q - f t) / gg f p q t * (1 + fs ^ 2) = (FF f p q t + fs * EE f p q t) + R t := by
        intro t; simp only [R]; ring
      simp_rw [this]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t => FF f p q t + fs * EE f p q t).intervalIntegrable _ _)
          (hR.intervalIntegrable _ _), intervalIntegral.integral_add (hF.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t => fs * EE f p q t).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    refine le_trans (hdiv _ _ hsplit) ?_
    have h1 := le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hFb hfsE)) hRb)
    refine le_trans h1 ?_
    nlinarith [hX0, hlg]
end

end SLN

open MeasureTheory Set intervalIntegral

namespace SLN

lemma pw_holder (α H1 H2 s tc : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (htc : tc ^ 2 ≤ 4 * s ^ 2) (htc0 : tc ≠ 0) (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) :
    (H1 * s ^ α + H2 * |tc|) * (2 * s / s ^ 2) ≤ 4 * H1 * |tc| ^ (α - 1) + 4 * H2 := by
  have hta : 0 < |tc| := abs_pos.2 htc0
  have hts : |tc| ≤ 2 * s := by
    rw [← Real.sqrt_sq_eq_abs, show 2 * s = Real.sqrt ((2 * s) ^ 2) by
      rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have e1 : H1 * s ^ α * (2 * s / s ^ 2) = 2 * H1 * s ^ (α - 1) := by
    rw [Real.rpow_sub hs, Real.rpow_one]; field_simp
  have h2 : s ^ (α - 1) ≤ (|tc| / 2) ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h3 : (|tc| / 2) ^ (α - 1) ≤ 2 * |tc| ^ (α - 1) := by
    rw [Real.div_rpow hta.le (by norm_num)]
    rw [div_le_iff₀ (by positivity)]
    have : (1:ℝ) ≤ 2 * 2 ^ (α - 1) := by
      rw [← Real.rpow_one_add' (by norm_num) (by linarith)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    have hp : 0 < |tc| ^ (α - 1) := Real.rpow_pos_of_pos hta _
    nlinarith
  have e2 : H2 * |tc| * (2 * s / s ^ 2) ≤ 4 * H2 := by
    rw [show H2 * |tc| * (2 * s / s ^ 2) = 2 * H2 * (|tc| / s) by field_simp]
    have : |tc| / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
    nlinarith
  rw [add_mul, e1]
  nlinarith [mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity : 0 ≤ 2 * H1)]

section
variable {f : ℝ → ℝ} {p q : ℝ}

/-- Main weighted-kernel estimate on a window `[a,b]`. -/
lemma weighted_le (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (c : ℝ)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) (hpos : 0 < gg f p q c) (a b : ℝ) (hab : a ≤ b)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (W : ℝ → ℂ) (hW : Continuous W) (M0 H1 H2 : ℝ) (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2)
    (hM0 : ‖W c‖ ≤ M0)
    (hWd : ∀ t, ‖W t - W c‖ ≤ H1 * Real.sqrt (gg f p q t) ^ α + H2 * |t - c|)
    (v0 v1 : ℝ) (hv0 : |v0| ≤ 1) (hv1 : |v1| ≤ 1) :
    ‖∫ t in a..b, W t * ((((p - t) * v0 + (q - f t) * v1) / gg f p q t : ℝ) : ℂ)‖ ≤
      M0 * (2 * ((1 + B) * ((|Real.log (gg f p q b)| + |Real.log (gg f p q a)|) / 2 +
        ((1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (b - a))) + 2 * (1 + B) * Lf * (b - a))) +
      (4 * H1 * (2 * (|a - c| + |b - c|) ^ α / α) + 4 * H2 * (b - a)) := by
  have hpos' : ∀ t, 0 < gg f p q t := fun t => lt_of_lt_of_le hpos (hc t)
  have hf0 : Continuous f := hfd.continuous
  have hgc := gg_cont f p q hf0
  set k : ℝ → ℝ := fun t => ((p - t) * v0 + (q - f t) * v1) / gg f p q t with hk
  have hkc : Continuous k := (by fun_prop : Continuous fun t => (p - t) * v0 + (q - f t) * v1).div
    hgc fun t => (hpos' t).ne'
  obtain ⟨hu, hw⟩ := int_uw_le hfd hfc B Lf hB hL c hc hpos a b hab
  set K := (1 + B) * ((|Real.log (gg f p q b)| + |Real.log (gg f p q a)|) / 2 +
        ((1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (b - a))) + 2 * (1 + B) * Lf * (b - a)
  have hgu : Continuous fun t => (p - t) / gg f p q t :=
    (by fun_prop : Continuous fun t => p - t).div hgc fun t => (hpos' t).ne'
  have hgw : Continuous fun t => (q - f t) / gg f p q t :=
    (by fun_prop : Continuous fun t => q - f t).div hgc fun t => (hpos' t).ne'
  have hkint : ∫ t in a..b, k t = v0 * (∫ t in a..b, (p - t) / gg f p q t) +
      v1 * ∫ t in a..b, (q - f t) / gg f p q t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hgu.const_mul v0).intervalIntegrable _ _)
        ((hgw.const_mul v1).intervalIntegrable _ _)]
    congr 1; ext t; simp only [k]; ring
  have hkb : |∫ t in a..b, k t| ≤ 2 * K := by
    rw [hkint]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul hv0 hu (abs_nonneg _) zero_le_one
    have := mul_le_mul hv1 hw (abs_nonneg _) zero_le_one
    linarith
  -- split
  have hsplit : ∀ t, W t * ((k t : ℝ) : ℂ) = W c * ((k t : ℝ) : ℂ) + (W t - W c) * ((k t : ℝ) : ℂ) := by
    intro t; ring
  have hkC : Continuous fun t => ((k t : ℝ) : ℂ) := Complex.continuous_ofReal.comp hkc
  show ‖∫ t in a..b, W t * ((k t : ℝ) : ℂ)‖ ≤ _
  simp_rw [hsplit]
  have hc1 : Continuous fun t => W c * ((k t : ℝ) : ℂ) := by fun_prop
  have hc2 : Continuous fun t => (W t - W c) * ((k t : ℝ) : ℂ) := by fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hM0 hkb (abs_nonneg _) (le_trans (norm_nonneg _) hM0)
  · refine le_trans (intervalIntegral.norm_integral_le_integral_norm hab) ?_
    have hbi : IntervalIntegrable (fun t => 4 * H1 * |t - c| ^ (α - 1) + 4 * H2) volume a b := by
      refine IntervalIntegrable.add ?_ intervalIntegrable_const
      refine IntervalIntegrable.const_mul ?_ _
      have := (ii_abs_rpow (α - 1) (by linarith) (a - c) (b - c))
      have := this.comp_sub_right c
      simpa using this
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := by
      simp [ae_iff, measure_singleton]
    refine le_trans (intervalIntegral.integral_mono_ae_restrict hab
      ((hc2.norm).intervalIntegrable _ _) hbi
      (ae_restrict_of_ae (hne.mono fun t htc => ?_))) ?_
    · dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hg := hpos' t
      set s := Real.sqrt (gg f p q t)
      have hs : 0 < s := Real.sqrt_pos.2 hg
      have hs2 : s ^ 2 = gg f p q t := Real.sq_sqrt hg.le
      have hkt : |k t| ≤ 2 * s / s ^ 2 := by
        simp only [k]
        rw [abs_div, abs_of_pos hg, ← hs2]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : |p - t| ≤ s := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold gg; nlinarith [sq_nonneg (q - f t)])
        have h2 : |q - f t| ≤ s := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by unfold gg; nlinarith [sq_nonneg (p - t)])
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg (p - t), abs_nonneg (q - f t), abs_nonneg v0, abs_nonneg v1]
      have := pw_holder α H1 H2 s (t - c) hα0 hα1 hs (by rw [hs2]; exact near_sep f p q c hc t)
        (sub_ne_zero.2 htc) hH1 hH2
      calc ‖W t - W c‖ * |k t| ≤ (H1 * s ^ α + H2 * |t - c|) * (2 * s / s ^ 2) :=
            mul_le_mul (hWd t) hkt (abs_nonneg _) (by positivity)
        _ ≤ _ := this
    · rw [intervalIntegral.integral_add ((IntervalIntegrable.const_mul (by
          have := (ii_abs_rpow (α - 1) (by linarith) (a - c) (b - c)).comp_sub_right c
          simpa using this) _)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have := int_abs_sub_rpow_le (α - 1) (by linarith) a b c hab
      rw [show α - 1 + 1 = α by ring] at this
      nlinarith
end

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

noncomputable def L0 (z : R2) : ℂ := (((1 / (2 * Real.pi)) * Real.log (1 / ‖z‖) : ℝ) : ℂ)

noncomputable def L0' (z : R2) : R2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((-(1 / (2 * Real.pi)) / ‖z‖ ^ 2) • innerSL ℝ z)

lemma phi0_eq (x y : R2) : Phi 0 x y = L0 (x - y) := by simp [Phi, L0]

lemma L0_hasF (z : R2) (hz : z ≠ 0) : HasFDerivAt L0 (L0' z) z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz)
  have h1 := ((hasFDerivAt_id z).norm_sq.log hn).const_mul (-(1 / (4 * Real.pi)))
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp z h1
  have heq : L0 = Complex.ofRealCLM ∘ fun z : R2 => -(1 / (4 * Real.pi)) * Real.log (‖id z‖ ^ 2) := by
    funext w
    simp only [L0, Function.comp, Complex.ofRealCLM_apply, id, one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [heq]
  refine h2.congr_fderiv ?_
  ext v
  simp only [L0', ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.ofRealCLM_apply, innerSL_apply_apply, id, ContinuousLinearMap.id_apply, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma L0'_norm (z : R2) (hz : z ≠ 0) : ‖L0' z‖ ≤ 1 / (2 * Real.pi) / ‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold L0'
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  rw [Complex.ofRealCLM_norm, one_mul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi)),
    abs_of_pos (by positivity : (0:ℝ) < ‖z‖ ^ 2)]
  rw [show 1 / (2 * Real.pi) / ‖z‖ ^ 2 * ‖z‖ = 1 / (2 * Real.pi) / ‖z‖ by field_simp]

lemma L0_norm (z : R2) : ‖L0 z‖ = 1 / (2 * Real.pi) * |Real.log ‖z‖| := by
  rw [L0, Complex.norm_real, Real.norm_eq_abs, abs_mul, one_div ‖z‖, Real.log_inv, abs_neg,
    abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]

noncomputable def aF' (k : ℝ) (z : R2) : R2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (deriv PJ (tq k z) • (((k / 2) ^ 2 * 2 : ℝ) • innerSL ℝ z))

lemma aF_hasF (k : ℝ) (z : R2) : HasFDerivAt (aF k) (aF' k z) z := by
  have ht : HasFDerivAt (tq k) (((k / 2) ^ 2 * 2 : ℝ) • innerSL ℝ z) z := by
    have := (hasFDerivAt_id z).norm_sq.const_mul ((k / 2) ^ 2)
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)).congr_fderiv ?_
    · simp only [tq, id]; ring
    · ext v; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, id,
        nsmul_eq_mul, ContinuousLinearMap.coe_comp, Function.comp, ContinuousLinearMap.id_apply]; push_cast; ring
  have hP : HasDerivAt PJ (deriv PJ (tq k z)) (tq k z) :=
    (contDiff_PJ.differentiable (by norm_num) _).hasDerivAt
  exact Complex.ofRealCLM.hasFDerivAt.comp z (hP.comp_hasFDerivAt z ht)

lemma aF'_norm (k : ℝ) (z : R2) (M1 : ℝ) (hM : |deriv PJ (tq k z)| ≤ M1) :
    ‖aF' k z‖ ≤ M1 * ((k / 2) ^ 2 * (2 * ‖z‖)) := by
  unfold aF'
  refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
  rw [Complex.ofRealCLM_norm, one_mul, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k / 2) ^ 2 * 2)]
  rw [show (k / 2) ^ 2 * 2 * ‖z‖ = (k / 2) ^ 2 * (2 * ‖z‖) by ring]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma PJ_zero : PJ 0 = 1 := by
  have h := aF_zero 1
  simp only [aF, tq, norm_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  exact_mod_cast h

lemma rlog_le (Z r : ℝ) (hr : 0 < r) (hZ : r ≤ Z) : |Real.log r| * r ≤ 1 + Z ^ 2 := by
  rcases le_or_gt r 1 with h | h
  · have := Real.abs_log_mul_self_lt r hr h
    rw [abs_mul, abs_of_pos hr] at this; nlinarith
  · have h1 : 0 ≤ Real.log r := Real.log_nonneg h.le
    have h2 : Real.log r ≤ r := le_trans (Real.log_le_sub_one_of_pos hr) (by linarith)
    rw [abs_of_nonneg h1]; nlinarith

lemma smul_norm' (c : ℂ) (T : R2 →L[ℝ] ℂ) : ‖c • T‖ ≤ ‖c‖ * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)

noncomputable def QQ (k : ℝ) (w : R2) : ℂ := PhiZ k w + Pimp k 1 w

lemma H_bound (k : ℝ) (hk : 0 < k) (a δ Z : ℝ) (hδ : 0 < δ) (hZ : 0 ≤ Z) :
    ∃ CH, ∀ x y : R2, x ≠ y → ‖x - y‖ ≤ Z → ‖x - refl a y‖ ≤ Z → δ ≤ (x - refl a y) 1 →
      ‖fderiv ℝ (fun z => Gimp k a 1 z y) x - fderiv ℝ (fun z => Phi 0 z y) x‖ ≤ CH := by
  -- bound on deriv PJ
  set Tq := (k * Z / 2) ^ 2
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Tq)).exists_bound_of_continuousOn
    ((contDiff_PJ.continuous_deriv (by norm_num)).continuousOn)
  have hM10 : 0 ≤ M1 := le_trans (norm_nonneg _) (hM1 0 ⟨le_rfl, by positivity⟩)
  have htq : ∀ z : R2, ‖z‖ ≤ Z → tq k z ∈ Icc 0 Tq := fun z hz => by
    refine ⟨by unfold tq; positivity, ?_⟩
    unfold tq
    have : k * ‖z‖ / 2 ≤ k * Z / 2 := by gcongr
    exact pow_le_pow_left₀ (by positivity) this 2
  -- bF
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    ((contDiff_bF k).continuous_fderiv (by norm_num)).continuousOn
  -- QQ
  set Kw := closedBall (0 : R2) Z ∩ {w : R2 | δ ≤ w 1}
  have hKw : IsCompact Kw := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hQd : ∀ w : R2, 0 < w 1 → ContDiffAt ℝ 2 (QQ k) w := fun w hw =>
    (contDiffAt_PhiZ k w (fun h => by rw [h] at hw; simp at hw)).add (contDiffAt_Pimp k hk w hw)
  obtain ⟨CQ, hCQ⟩ := hKw.exists_bound_of_continuousOn (f := fderiv ℝ (QQ k)) (fun w hw =>
    ((hQd w (by linarith [hw.2.out])).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt)
  refine ⟨M1 * (k / 2) ^ 2 * Z / (2 * Real.pi) +
    1 / (2 * Real.pi) * (M1 * ((k / 2) ^ 2 * 2)) * (1 + Z ^ 2) + Cb + CQ, ?_⟩
  intro x y hxy hz hw hw1
  set z := x - y with hzdef
  set w := x - refl a y with hwdef
  have hz0 : z ≠ 0 := sub_ne_zero.2 hxy
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hwp : 0 < w 1 := lt_of_lt_of_le hδ hw1
  have hxr : x ≠ refl a y := fun h => by
    have : (x - refl a y) 1 = 0 := by rw [h, sub_self]; rfl
    rw [← hwdef] at this; linarith
  -- derivative of PhiZ at z
  have hPZf : PhiZ k = fun z => aF k z * L0 z + bF k z := rfl
  have hPZ : HasFDerivAt (PhiZ k) (aF k z • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z) z := by
    rw [hPZf]
    exact ((aF_hasF k z).mul (L0_hasF z hz0)).add
      ((contDiff_bF k).differentiable (by norm_num) z).hasFDerivAt
  have hQ : HasFDerivAt (QQ k) (fderiv ℝ (QQ k) w) w :=
    ((hQd w hwp).differentiableAt (by norm_num)).hasFDerivAt
  have hPZ' := hPZ.comp x ((hasFDerivAt_id x).sub_const y)
  have hQ' := hQ.comp x ((hasFDerivAt_id x).sub_const (refl a y))
  simp only [ContinuousLinearMap.comp_id] at hPZ' hQ'
  have hsum := hPZ'.add hQ'
  have hG : HasFDerivAt (fun z' => Gimp k a 1 z' y)
      ((aF k z • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z) + fderiv ℝ (QQ k) w) x := by
    refine hsum.congr_of_eventuallyEq ?_
    have o1 : {z' : R2 | z' ≠ y} ∈ nhds x := isOpen_ne.mem_nhds hxy
    have o2 : {z' : R2 | z' ≠ refl a y} ∈ nhds x := isOpen_ne.mem_nhds hxr
    filter_upwards [o1, o2] with z' h1 h2
    show Gimp k a 1 z' y = PhiZ k (z' - y) + QQ k (z' - refl a y)
    simp only [Gimp, QQ]
    rw [Phi_eq_PhiZ k hk z' y h1, Phi_eq_PhiZ k hk z' (refl a y) h2]
    ring
  have hP0 : HasFDerivAt (fun z' => Phi 0 z' y) (L0' z) x := by
    have := (L0_hasF z hz0).comp x ((hasFDerivAt_id x).sub_const y)
    simp only [ContinuousLinearMap.comp_id] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => ?_)
    simp [phi0_eq]
  rw [hG.fderiv, hP0.fderiv]
  have hrw : aF k z • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z + fderiv ℝ (QQ k) w - L0' z =
      (aF k z - 1) • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z + fderiv ℝ (QQ k) w := by
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  rw [hrw]
  -- bounds
  have hzi := htq z hz
  have hM1z : |deriv PJ (tq k z)| ≤ M1 := by
    have := hM1 _ hzi; rwa [Real.norm_eq_abs] at this
  have haF1 : ‖aF k z - 1‖ ≤ M1 * tq k z := by
    have := (convex_Icc (0:ℝ) Tq).norm_image_sub_le_of_norm_deriv_le (f := PJ)
      (fun s _ => contDiff_PJ.differentiable (by norm_num) s)
      (fun s hs => hM1 s hs) ⟨le_rfl, by positivity⟩ hzi
    rw [PJ_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hzi.1] at this
    rw [aF, show ((PJ (tq k z) : ℝ) : ℂ) - 1 = ((PJ (tq k z) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact this
  have t1 : ‖(aF k z - 1) • L0' z‖ ≤ M1 * (k / 2) ^ 2 * Z / (2 * Real.pi) := by
    refine le_trans (smul_norm' _ _) ?_
    refine le_trans (mul_le_mul haF1 (L0'_norm z hz0) (norm_nonneg _) (mul_nonneg hM10 hzi.1)) ?_
    have e : M1 * tq k z * (1 / (2 * Real.pi) / ‖z‖) = M1 * (k / 2) ^ 2 * ‖z‖ / (2 * Real.pi) := by
      unfold tq; field_simp
    rw [e]; gcongr
  have t2 : ‖L0 z • aF' k z‖ ≤ 1 / (2 * Real.pi) * (M1 * ((k / 2) ^ 2 * 2)) * (1 + Z ^ 2) := by
    refine le_trans (smul_norm' _ _) ?_
    rw [L0_norm]
    refine le_trans (mul_le_mul_of_nonneg_left (aF'_norm k z M1 hM1z) (by positivity)) ?_
    have := rlog_le Z ‖z‖ hzp hz
    have e : 1 / (2 * Real.pi) * |Real.log ‖z‖| * (M1 * ((k / 2) ^ 2 * (2 * ‖z‖))) =
        1 / (2 * Real.pi) * (M1 * ((k / 2) ^ 2 * 2)) * (|Real.log ‖z‖| * ‖z‖) := by ring
    rw [e]; gcongr
  have t3 : ‖fderiv ℝ (bF k) z‖ ≤ Cb := hCb z (by rw [mem_closedBall, dist_zero_right]; exact hz)
  have t4 : ‖fderiv ℝ (QQ k) w‖ ≤ CQ :=
    hCQ w ⟨by rw [mem_closedBall, dist_zero_right]; exact hw, hw1⟩
  calc _ ≤ ‖(aF k z - 1) • L0' z‖ + ‖L0 z • aF' k z‖ + ‖fderiv ℝ (bF k) z‖ +
        ‖fderiv ℝ (QQ k) w‖ := norm_add₄_le
    _ ≤ _ := by gcongr

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma nsq (z : R2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

lemma comp_le (z : R2) : |z 0| ≤ ‖z‖ ∧ |z 1| ≤ ‖z‖ := by
  have h := nsq z
  constructor
  · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 1)])
  · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 0)])

lemma gpt0 (f : ℝ → ℝ) (t : ℝ) : gpt f t 0 = t := by simp [gpt, pt]
lemma gpt1 (f : ℝ → ℝ) (t : ℝ) : gpt f t 1 = f t := by simp [gpt, pt]

lemma gg_eq (f : ℝ → ℝ) (x : R2) (t : ℝ) : ‖x - gpt f t‖ ^ 2 = gg f (x 0) (x 1) t := by
  rw [nsq]; simp [gg, gpt, pt]

lemma fderiv_phi0 (x y : R2) (hxy : x ≠ y) :
    fderiv ℝ (fun z => Phi 0 z y) x = L0' (x - y) := by
  have := (L0_hasF (x - y) (sub_ne_zero.2 hxy)).comp x ((hasFDerivAt_id x).sub_const y)
  simp only [ContinuousLinearMap.comp_id] at this
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => ?_)).fderiv
  simp [phi0_eq]

lemma L0'_apply (z v : R2) :
    L0' z v = ((-(1 / (2 * Real.pi)) * ((z 0 * v 0 + z 1 * v 1) / ‖z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [L0', ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  congr 1
  rw [show @inner ℝ R2 _ z v = z 0 * v 0 + z 1 * v 1 by
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring]
  ring

lemma arcDen_lip (f : ℝ → ℝ) (s t : ℝ) : |arcDen f s - arcDen f t| ≤ |deriv f s - deriv f t| := by
  have h : ∀ u : ℝ, arcDen f u = ‖(!₂[1, deriv f u] : R2)‖ := fun u => by
    rw [EuclideanSpace.norm_eq]; simp [arcDen, Fin.sum_univ_two]
  rw [h, h]
  refine le_trans (abs_norm_sub_norm_le _ _) (le_of_eq ?_)
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

lemma arcDen_le (f : ℝ → ℝ) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (t : ℝ) :
    0 ≤ arcDen f t ∧ arcDen f t ≤ 1 + B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold arcDen
  rw [Real.sqrt_le_left (by linarith)]
  have := hB t
  nlinarith [sq_abs (deriv f t), abs_nonneg (deriv f t)]

lemma gpt_dist (f : ℝ → ℝ) (p q c : ℝ) (hc : ∀ t, gg f p q c ≤ gg f p q t) (t : ℝ) :
    ‖gpt f t - gpt f c‖ ≤ 2 * Real.sqrt (gg f p q t) := by
  have h := hc t
  have hsq : ‖gpt f t - gpt f c‖ ^ 2 ≤ (2 * Real.sqrt (gg f p q t)) ^ 2 := by
    rw [nsq, mul_pow, Real.sq_sqrt (gg_nonneg _ _ _ _)]
    simp only [PiLp.sub_apply, gpt0, gpt1]
    unfold gg at *
    nlinarith [sq_nonneg (p - t + (p - c)), sq_nonneg (q - f t + (q - f c))]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 hsq

lemma hn_sup {f : ℝ → ℝ} {α : ℝ} {ψ : ℝ → ℂ} (hψ : IsBC0AlphaGam f α ψ) (t : ℝ) :
    ‖ψ t‖ ≤ holderNorm0 f α ψ := by
  obtain ⟨M, hM⟩ := hψ.2.1
  obtain ⟨H, hH⟩ := hψ.2.2
  have hb : BddAbove (Set.range fun s => ‖ψ s‖) := ⟨M, by rintro _ ⟨s, rfl⟩; exact hM s⟩
  have h1 : ‖ψ t‖ ≤ supNormGam ψ := le_ciSup hb t
  have h2 : 0 ≤ ⨆ p : {p : ℝ × ℝ // p.1 ≠ p.2},
      ‖ψ p.1.1 - ψ p.1.2‖ / ‖gpt f p.1.1 - gpt f p.1.2‖ ^ α :=
    Real.iSup_nonneg fun _ => by positivity
  unfold holderNorm0; linarith

lemma hn_hol {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) {ψ : ℝ → ℂ} (hψ : IsBC0AlphaGam f α ψ) (s t : ℝ) :
    ‖ψ s - ψ t‖ ≤ holderNorm0 f α ψ * ‖gpt f s - gpt f t‖ ^ α := by
  obtain ⟨M, hM⟩ := hψ.2.1
  obtain ⟨H, hH⟩ := hψ.2.2
  by_cases hst : s = t
  · subst hst; simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  have hne : gpt f s - gpt f t ≠ 0 := by
    intro h; apply hst
    have := congrArg (fun v : R2 => v 0) h; simpa [gpt0] using sub_eq_zero.1 this
  have hp : 0 < ‖gpt f s - gpt f t‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) _
  have hb : BddAbove (Set.range fun p : {p : ℝ × ℝ // p.1 ≠ p.2} =>
      ‖ψ p.1.1 - ψ p.1.2‖ / ‖gpt f p.1.1 - gpt f p.1.2‖ ^ α) := by
    refine ⟨max H 0, ?_⟩
    rintro _ ⟨⟨⟨s', t'⟩, h'⟩, rfl⟩
    simp only
    rcases eq_or_ne ‖gpt f s' - gpt f t'‖ 0 with h0 | h0
    · rw [h0, Real.zero_rpow hα.ne', div_zero]; exact le_max_right _ _
    · rw [div_le_iff₀ (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _)]
      exact le_trans (hH s' t') (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h1 := le_ciSup hb ⟨(s, t), hst⟩
  simp only at h1
  have h0 : 0 ≤ supNormGam ψ := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [div_le_iff₀ hp] at h1
  unfold holderNorm0
  nlinarith

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

noncomputable def TT (R Bf : ℝ) : ℝ := 2 * R + Bf + 2
noncomputable def MG (R Bf : ℝ) : ℝ := (R + TT R Bf) ^ 2 + (R + Bf) ^ 2

noncomputable def KW (B Lf Bf R α : ℝ) : ℝ :=
  (1 + B) * (2 * ((1 + B) * (MG R Bf + ((1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (2 * TT R Bf))) +
      2 * (1 + B) * Lf * (2 * TT R Bf))) +
    4 * ((1 + B) * 2) * (2 * (1 + (2 * TT R Bf + 2 * (2 * R + Bf))) / α) + 4 * Lf * (2 * TT R Bf)

lemma rpow_le_one_add (X α : ℝ) (hX : 0 ≤ X) (hα0 : 0 < α) (hα1 : α < 1) : X ^ α ≤ 1 + X := by
  rcases le_or_gt X 1 with h | h
  · have := Real.rpow_le_one hX h hα0.le; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le hα1.le
    rw [Real.rpow_one] at this; linarith

lemma log_gg_le (f : ℝ → ℝ) (R Bf p q s : ℝ) (hR : 0 ≤ R) (hBf : ∀ t, |f t| ≤ Bf)
    (hp : |p| ≤ R) (hq : |q| ≤ R) (hs : |s| = TT R Bf) :
    |Real.log (gg f p q s)| ≤ MG R Bf := by
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have h1 : 1 ≤ (p - s) ^ 2 := by
    have : 1 ≤ |p - s| := by
      have := abs_sub_abs_le_abs_sub s p
      rw [abs_sub_comm] at this; unfold TT at hs; linarith
    nlinarith [abs_nonneg (p - s), sq_abs (p - s)]
  have hg1 : 1 ≤ gg f p q s := by unfold gg; nlinarith [sq_nonneg (q - f s)]
  have hgM : gg f p q s ≤ MG R Bf := by
    unfold gg MG
    have e1 : (p - s) ^ 2 ≤ (R + TT R Bf) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine le_trans (abs_sub _ _) ?_; rw [hs]; linarith
    have e2 : (q - f s) ^ 2 ≤ (R + Bf) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine le_trans (abs_sub _ _) ?_; linarith [hBf s]
    linarith
  rw [abs_of_nonneg (Real.log_nonneg hg1)]
  exact le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)

lemma c_bound (f : ℝ → ℝ) (R Bf p q c : ℝ) (hBf : ∀ t, |f t| ≤ Bf) (hp : |p| ≤ R) (hq : |q| ≤ R)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) : |c| ≤ 2 * R + Bf := by
  have h := hc p
  unfold gg at h
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  have h2 : (p - c) ^ 2 ≤ (R + Bf) ^ 2 := by
    have : (q - f p) ^ 2 ≤ (R + Bf) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine le_trans (abs_sub _ _) ?_; linarith [hBf p]
    nlinarith [sq_nonneg (q - f c)]
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have h3 : |p - c| ≤ R + Bf := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by linarith [abs_nonneg p] : 0 ≤ R + Bf)]
    exact Real.sqrt_le_sqrt h2
  have := abs_sub_abs_le_abs_sub c p
  rw [abs_sub_comm] at this
  linarith

lemma window (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f))
    (B Lf Bf R : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (hBf : ∀ t, |f t| ≤ Bf) (hR : 0 ≤ R)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (p q : ℝ) (hp : |p| ≤ R) (hq : |q| ≤ R)
    (c : ℝ) (hc : ∀ t, gg f p q c ≤ gg f p q t) (hpos : 0 < gg f p q c)
    (W : ℝ → ℂ) (hW : Continuous W) (h : ℝ) (hh : 0 ≤ h)
    (hM0 : ‖W c‖ ≤ (1 + B) * h)
    (hWd : ∀ t, ‖W t - W c‖ ≤ (1 + B) * 2 ^ α * h * Real.sqrt (gg f p q t) ^ α + Lf * h * |t - c|)
    (v0 v1 : ℝ) (hv0 : |v0| ≤ 1) (hv1 : |v1| ≤ 1) :
    ‖∫ t in (-TT R Bf)..(TT R Bf), W t * ((((p - t) * v0 + (q - f t) * v1) / gg f p q t : ℝ) : ℂ)‖ ≤
      KW B Lf Bf R α * h := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hLf := Lf_nonneg hL
  have hT : 0 < TT R Bf := by unfold TT; linarith
  have hab : -TT R Bf ≤ TT R Bf := by linarith
  have H := weighted_le hfd hfc B Lf hB hL c hc hpos (-TT R Bf) (TT R Bf) hab α hα0 hα1 W hW
    ((1 + B) * h) ((1 + B) * 2 ^ α * h) (Lf * h) (by positivity) (by positivity) hM0 hWd v0 v1 hv0 hv1
  refine le_trans H ?_
  have l1 := log_gg_le f R Bf p q (TT R Bf) hR hBf hp hq (abs_of_pos hT)
  have l2 := log_gg_le f R Bf p q (-TT R Bf) hR hBf hp hq (by rw [abs_neg, abs_of_pos hT])
  have hcb := c_bound f R Bf p q c hBf hp hq hc
  have hX : (|-TT R Bf - c| + |TT R Bf - c|) ≤ 2 * TT R Bf + 2 * (2 * R + Bf) := by
    have := abs_sub (-TT R Bf) c; have := abs_sub (TT R Bf) c
    rw [abs_neg, abs_of_pos hT] at *; linarith
  have hXa : (|-TT R Bf - c| + |TT R Bf - c|) ^ α ≤ 1 + (2 * TT R Bf + 2 * (2 * R + Bf)) :=
    le_trans (rpow_le_one_add _ α (by positivity) hα0 hα1) (by linarith)
  have h2a : (2:ℝ) ^ α ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hα1.le
    rwa [Real.rpow_one] at this
  set X := (1 + B) * ((|Real.log (gg f p q (TT R Bf))| + |Real.log (gg f p q (-TT R Bf))|) / 2 +
        ((1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (TT R Bf - -TT R Bf))) +
        2 * (1 + B) * Lf * (TT R Bf - -TT R Bf)
  have hXb : X ≤ (1 + B) * (MG R Bf + ((1 + B ^ 2) * (4 * Real.pi) + 4 * Lf * (2 * TT R Bf))) +
      2 * (1 + B) * Lf * (2 * TT R Bf) := by
    simp only [X, sub_neg_eq_add, show TT R Bf + TT R Bf = 2 * TT R Bf by ring]
    gcongr
    linarith
  have hX0 : 0 ≤ X := by
    simp only [X]; have := Real.pi_pos; positivity
  unfold KW
  have e1 : (1 + B) * h * (2 * X) ≤ (1 + B) * (2 * ((1 + B) * (MG R Bf + ((1 + B ^ 2) * (4 * Real.pi) +
      4 * Lf * (2 * TT R Bf))) + 2 * (1 + B) * Lf * (2 * TT R Bf))) * h := by
    rw [show (1 + B) * h * (2 * X) = (1 + B) * (2 * X) * h by ring]; gcongr
  have e2 : 4 * ((1 + B) * 2 ^ α * h) * (2 * (|-TT R Bf - c| + |TT R Bf - c|) ^ α / α) ≤
      4 * ((1 + B) * 2) * (2 * (1 + (2 * TT R Bf + 2 * (2 * R + Bf))) / α) * h := by
    rw [show 4 * ((1 + B) * 2 ^ α * h) * (2 * (|-TT R Bf - c| + |TT R Bf - c|) ^ α / α) =
      4 * ((1 + B) * 2 ^ α) * (2 * (|-TT R Bf - c| + |TT R Bf - c|) ^ α / α) * h by ring]
    gcongr
  have e3 : 4 * (Lf * h) * (TT R Bf - -TT R Bf) = 4 * Lf * (2 * TT R Bf) * h := by ring
  linarith

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma lpf_hasFDeriv (K : R2 → ℝ → ℂ) (ρ : ℝ → ℂ) (A : ℝ → ℝ) (x : R2) (r : ℝ) (hr : 0 < r)
    (w : ℝ → ℝ) (hw : Integrable w) (C M L : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hρ : ∀ t, ‖ρ t‖ ≤ M) (hA : ∀ t, 0 ≤ A t ∧ A t ≤ L) (hρc : Continuous ρ) (hAc : Continuous A)
    (hKc : ∀ z ∈ Metric.ball x r, Continuous (K z))
    (hK'c : Continuous (fun t => fderiv ℝ (fun z => K z t) x))
    (hKb : ∀ z ∈ Metric.ball x r, ∀ t, ‖K z t‖ ≤ C * w t)
    (hK'b : ∀ z ∈ Metric.ball x r, ∀ t, ‖fderiv ℝ (fun z => K z t) z‖ ≤ C * w t)
    (hKd : ∀ z ∈ Metric.ball x r, ∀ t, DifferentiableAt ℝ (fun z => K z t) z) :
    HasFDerivAt (fun z => ∫ t, K z t * ρ t * (A t : ℂ))
      (∫ t, (ρ t * (A t : ℂ)) • fderiv ℝ (fun z => K z t) x) x := by
  have hL : 0 ≤ L := le_trans (hA 0).1 (hA 0).2
  have hAn : ∀ t, ‖ρ t * (A t : ℂ)‖ ≤ M * L := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]
    exact mul_le_mul (hρ t) (hA t).2 (hA t).1 hM
  have hρA : Continuous fun t => ρ t * (A t : ℂ) := hρc.mul (Complex.continuous_ofReal.comp hAc)
  have hfun : ∀ z, (fun t => K z t * ρ t * (A t : ℂ)) = fun t => K z t * (ρ t * (A t : ℂ)) :=
    fun z => funext fun t => mul_assoc _ _ _
  simp_rw [hfun]
  have hball : Metric.ball x r ∈ nhds x := Metric.ball_mem_nhds x hr
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun z t => K z t * (ρ t * (A t : ℂ)))
    (F' := fun z t => (ρ t * (A t : ℂ)) • fderiv ℝ (fun z => K z t) z)
    (bound := fun t => M * L * (C * w t))
    hball ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hball] with z hz
    exact ((hKc z hz).mul hρA).aestronglyMeasurable
  · refine Integrable.mono' ((hw.const_mul C).const_mul (M * L))
      (((hKc x hxb).mul hρA).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hAn t) (hKb x hxb t) (norm_nonneg _) (by positivity)
  · exact (hρA.smul hK'c).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t z hz => ?_
    refine le_trans (smul_norm' _ _) ?_
    exact mul_le_mul (hAn t) (hK'b z hz t) (norm_nonneg _) (by positivity)
  · exact (hw.const_mul C).const_mul (M * L)
  · refine Filter.Eventually.of_forall fun t z hz => ?_
    exact (hKd z hz t).hasFDerivAt.mul_const (ρ t * (A t : ℂ))

lemma arcDen_cont (f : ℝ → ℝ) (hf : Continuous (deriv f)) : Continuous (arcDen f) := by
  unfold arcDen; exact Real.continuous_sqrt.comp (continuous_const.add (hf.pow 2))

/-- Differentiability of the single layer potential and integrability of the derivative density. -/
lemma sl_hasF (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α a : ℝ) (ha : a < finf f)
    (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (x : R2) (hx : x ∈ Dplus f) :
    HasFDerivAt (singleLayer f k a 1 ψ)
      (∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) x ∧
    Integrable (fun t => (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) := by
  obtain ⟨r, hr, hball, C, hK⟩ := impedance_kernel_bounds f hf k hk a ha x hx
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  set w : ℝ → ℝ := fun t => (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hw_def
  have hw0 : ∀ t, 0 ≤ w t := fun t => Real.rpow_nonneg (by positivity) _
  have hwi : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left (x 0)
    simpa [w, Function.comp_def, Real.norm_eq_abs] using h2
  have hA := arcDen_le f B hB
  have hAc := arcDen_cont f hf.2.1
  set C0 := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hCw : ∀ {v : ℝ} (t : ℝ), v ≤ C * w t → v ≤ C0 * w t := fun t h =>
    le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 t))
  obtain ⟨Mψ, hMψ⟩ := hψ.2.1
  set Mψ' := max Mψ 0
  have hMψ' : ∀ t, ‖ψ t‖ ≤ Mψ' := fun t => le_trans (hMψ t) (le_max_left _ _)
  have hzD : ∀ z ∈ Metric.ball x r, z ∈ Dplus f := fun z hz => hball (Metric.ball_subset_closedBall hz)
  have hreg := fun z hz => impedance_kernel_regularity_upper f hf k hk a ha z (hzD z hz)
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let KS : R2 → ℝ → ℂ := fun z t => Gimp k a 1 z (gpt f t)
  have hS := lpf_hasFDeriv KS ψ (arcDen f) x r hr w hwi C0 Mψ' (1 + B) hC0 (le_max_right _ _) hMψ' hA
    hψ.1 hAc (fun z hz => (hreg z hz).2.1) (hreg x hxb).2.2.2.1
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).1)
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).2.2.1)
    (fun z hz t => ((hreg z hz).1 t).1)
  refine ⟨hS, ?_⟩
  have hcS : Continuous fun t => fderiv ℝ (fun z => KS z t) x := (hreg x hxb).2.2.2.1
  have hρAψ : Continuous fun t => ψ t * (arcDen f t : ℂ) :=
    hψ.1.mul (Complex.continuous_ofReal.comp hAc)
  refine Integrable.mono' ((hwi.const_mul C0).const_mul (Mψ' * (1 + B)))
    ((hρAψ.smul hcS).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  refine le_trans (smul_norm' _ _) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]
  exact mul_le_mul (mul_le_mul (hMψ' t) (hA t).2 (hA t).1 (le_max_right _ _))
    (hCw t (hK x (Metric.ball_subset_closedBall hxb) t).2.2.1) (norm_nonneg _)
    (mul_nonneg (le_max_right _ _) (by linarith [(hA t).1, (hA t).2]))

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma pt_norm_le (a b : ℝ) : ‖pt a b‖ ≤ |a| + |b| := by
  have h := nsq (pt a b)
  simp only [pt] at h
  have h' : ‖(!₂[a, b] : R2)‖ ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [h]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      PiLp.toLp_apply]; nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h'

lemma refl_gpt (f : ℝ → ℝ) (a t : ℝ) : refl a (gpt f t) = pt t (2 * a - f t) := by
  simp only [RoughSurfaceScattering.refl, gpt0, gpt1]

lemma Wdiff (f : ℝ → ℝ) (α B Lf h : ℝ) (hα : 0 < α) (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ)
    (hh : h = holderNorm0 f α ψ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (p q c : ℝ)
    (hc : ∀ t, gg f p q c ≤ gg f p q t) (t : ℝ) :
    ‖ψ t * (arcDen f t : ℂ) - ψ c * (arcDen f c : ℂ)‖ ≤
      (1 + B) * 2 ^ α * h * Real.sqrt (gg f p q t) ^ α + Lf * h * |t - c| := by
  have e : ψ t * (arcDen f t : ℂ) - ψ c * (arcDen f c : ℂ) =
      (ψ t - ψ c) * (arcDen f t : ℂ) + ψ c * ((arcDen f t - arcDen f c : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (arcDen_le f B hB t).1]
    have h1 := hn_hol hα hψ t c
    rw [← hh] at h1
    have h2 : ‖gpt f t - gpt f c‖ ^ α ≤ 2 ^ α * Real.sqrt (gg f p q t) ^ α := by
      rw [← Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (gpt_dist f p q c hc t) hα.le
    have hh0 : 0 ≤ h := hh ▸ le_trans (norm_nonneg _) (hn_sup hψ 0)
    calc ‖ψ t - ψ c‖ * arcDen f t ≤ (h * (2 ^ α * Real.sqrt (gg f p q t) ^ α)) * (1 + B) :=
          mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_left h2 hh0)) (arcDen_le f B hB t).2
            (arcDen_le f B hB t).1 (by positivity)
      _ = _ := by ring
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hn_sup hψ c
    rw [← hh] at h1
    have h2 := le_trans (arcDen_lip f t c) (hL t c)
    calc ‖ψ c‖ * |arcDen f t - arcDen f c| ≤ h * (Lf * |t - c|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_trans (norm_nonneg _) h1)
      _ = _ := by ring

lemma rem_pt (f : ℝ → ℝ) (a R T Bf : ℝ) (x : R2) (t : ℝ) (hxR : ‖x‖ ≤ R) (ht : |t| ≤ T)
    (hBf : |f t| ≤ Bf) :
    ‖x - gpt f t‖ ≤ R + T + Bf ∧ ‖x - refl a (gpt f t)‖ ≤ R + T + 2 * |a| + Bf ∧
      (x - refl a (gpt f t)) 1 = x 1 + f t - 2 * a := by
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (norm_sub_le _ _) ?_
    have := pt_norm_le t (f t)
    have e : gpt f t = pt t (f t) := rfl
    rw [e]; linarith
  · refine le_trans (norm_sub_le _ _) ?_
    rw [refl_gpt]
    have h1 := pt_norm_le t (2 * a - f t)
    have h2 := abs_sub (2 * a) (f t)
    rw [abs_mul, abs_two] at h2
    linarith
  · rw [refl_gpt]; simp [pt]; ring

set_option maxHeartbeats 1000000 in
theorem grad_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : a < finf f) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C, ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ Dplus f, ‖x‖ ≤ R →
      HasFDerivAt (singleLayer f k a 1 ψ) (fderiv ℝ (singleLayer f k a 1 ψ) x) x ∧
      ‖fderiv ℝ (singleLayer f k a 1 ψ) x‖ ≤ C * holderNorm0 f α ψ := by
  have hfd := hf.1
  have hfc := hf.2.1
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hfinf : ∀ t, finf f ≤ f t := fun t =>
    ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t
  set T := TT R Bf with hTdef
  have hT : 2 * R + Bf + 2 = T := rfl
  set δ := 2 * (finf f - a) with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  set Z := 2 * R + 2 * T + 2 * Bf + 2 * |a| + 1 with hZdef
  have hZ : 0 ≤ Z := by simp only [Z]; have := abs_nonneg a; linarith
  obtain ⟨CH, hCH⟩ := H_bound k hk a δ Z hδ hZ
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (max R Bf) 1 one_pos
  set wI := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hwI : Integrable fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  refine ⟨1 / (2 * Real.pi) * KW B Lf Bf R α + (1 + B) * max CH 0 * (2 * T) +
    (1 + B) * max Cd 0 * wI, ?_⟩
  intro ψ hψ x hx hxR
  set h := holderNorm0 f α ψ with hhdef
  have hh : 0 ≤ h := le_trans (norm_nonneg _) (hn_sup hψ 0)
  obtain ⟨hF, hFi⟩ := sl_hasF f hf k hk α a ha ψ hψ x hx
  refine ⟨hF.fderiv ▸ hF, ?_⟩
  rw [hF.fderiv]
  set N : ℝ → (R2 →L[ℝ] ℂ) := fun t => fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x with hN
  set Wt : ℝ → ℂ := fun t => ψ t * (arcDen f t : ℂ) with hWt
  have hWb : ∀ t, ‖Wt t‖ ≤ (1 + B) * h := fun t => by
    simp only [Wt]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (arcDen_le f B hB t).1]
    rw [mul_comm (1 + B)]
    exact mul_le_mul (hn_sup hψ t) (arcDen_le f B hB t).2 (arcDen_le f B hB t).1 hh
  have hp : |x 0| ≤ R := le_trans (comp_le x).1 hxR
  have hq : |x 1| ≤ R := le_trans (comp_le x).2 hxR
  have hxq : f (x 0) < x 1 := hx
  have hx1a : a < x 1 := by linarith [hfinf (x 0)]
  rw [← integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hFi]
  refine le_trans (norm_add_le _ _) ?_
  rw [add_mul, add_mul]
  refine add_le_add ?_ ?_
  · -- window part
    have hLf := Lf_nonneg hL
    have hKW : 0 ≤ KW B Lf Bf R α := by unfold KW TT MG; have := Real.pi_pos; positivity
    have hT0 : 0 < T := by rw [← hT]; linarith
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    have hv0 : |v 0| ≤ 1 := hv ▸ (comp_le v).1
    have hv1 : |v 1| ≤ 1 := hv ▸ (comp_le v).2
    have hFiv := hFi.integrableOn (s := Ioc (-T) T)
    rw [ContinuousLinearMap.integral_apply hFiv v]
    have hne : ∀ t, x ≠ gpt f t := fun t heq => by
      have h0 : x 0 = t := by rw [heq, gpt0]
      have h1 : x 1 = f t := by rw [heq, gpt1]
      rw [h0, h1] at hxq; exact lt_irrefl _ hxq
    have hgpos : ∀ t, 0 < gg f (x 0) (x 1) t := fun t => by
      rw [← gg_eq]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne t))) 2
    obtain ⟨c, hc⟩ := near_min f hfd.continuous (x 0) (x 1)
    have hf0 : Continuous f := hfd.continuous
    set kk : ℝ → ℝ := fun t => ((x 0 - t) * v 0 + (x 1 - f t) * v 1) / gg f (x 0) (x 1) t
    have hkc : Continuous kk := (by fun_prop : Continuous fun t =>
      (x 0 - t) * v 0 + (x 1 - f t) * v 1).div (gg_cont f _ _ hfd.continuous) fun t => (hgpos t).ne'
    have hWc : Continuous Wt := hψ.1.mul (Complex.continuous_ofReal.comp (arcDen_cont f hfc))
    have hPc : Continuous fun t => Wt t * ((kk t : ℝ) : ℂ) :=
      hWc.mul (Complex.continuous_ofReal.comp hkc)
    have hPeq : ∀ t, Wt t * L0' (x - gpt f t) v =
        (-(1 / (2 * Real.pi)) : ℂ) * (Wt t * ((kk t : ℝ) : ℂ)) := fun t => by
      rw [L0'_apply, gg_eq]
      simp only [PiLp.sub_apply, gpt0, gpt1, kk]
      push_cast; ring
    have happly : ∀ t, ((Wt t) • N t) v = Wt t * L0' (x - gpt f t) v +
        Wt t * (N t v - L0' (x - gpt f t) v) := fun t => by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    show ‖∫ t in Ioc (-T) T, (Wt t • N t) v‖ ≤ _
    simp_rw [happly]
    have hPi : IntegrableOn (fun t => Wt t * L0' (x - gpt f t) v) (Ioc (-T) T) := by
      simp_rw [hPeq]
      exact ((hPc.const_mul _).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hNi : IntegrableOn (fun t => Wt t * N t v) (Ioc (-T) T) := by
      exact (hFiv.apply_continuousLinearMap v).congr
        (Filter.Eventually.of_forall fun t => ContinuousLinearMap.smul_apply _ _ _)
    have hDi : IntegrableOn (fun t => Wt t * (N t v - L0' (x - gpt f t) v)) (Ioc (-T) T) := by
      have := hNi.sub hPi
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioc
      simp only [Pi.sub_apply]; ring
    rw [integral_add hPi hDi]
    refine le_trans (norm_add_le _ _) ?_
    refine add_le_add ?_ ?_
    · -- principal part
      simp_rw [hPeq]
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by linarith), norm_mul]
      have hw := window f hfd hfc B Lf Bf R hB hL hBf hR α hα0 hα1 (x 0) (x 1) hp hq c hc (hgpos c)
        Wt hWc h hh (hWb c) (fun t => Wdiff f α B Lf h hα0 ψ hψ hhdef hB hL (x 0) (x 1) c hc t)
        (v 0) (v 1) hv0 hv1
      have : ‖(-(1 / (2 * Real.pi)) : ℂ)‖ = 1 / (2 * Real.pi) := by
        rw [norm_neg, show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    · -- smooth remainder
      have hvol : volume (Ioc (-T) T) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      refine le_trans (norm_setIntegral_le_of_norm_le_const hvol (C := (1 + B) * h * max CH 0)
        fun t ht => ?_) (le_of_eq ?_)
      · have htT : |t| ≤ T := abs_le.2 ⟨ht.1.le, ht.2⟩
        obtain ⟨r1, r2, r3⟩ := rem_pt f a R T Bf x t hxR htT (hBf t)
        have hZ1 : ‖x - gpt f t‖ ≤ Z := le_trans r1 (by rw [hZdef]; have := abs_nonneg a; linarith)
        have hZ2 : ‖x - refl a (gpt f t)‖ ≤ Z :=
          le_trans r2 (by rw [hZdef]; have := abs_nonneg a; linarith)
        have hZ3 : δ ≤ (x - refl a (gpt f t)) 1 := by
          rw [r3, hδdef]; linarith [hfinf t, hfinf (x 0)]
        have hb := hCH x (gpt f t) (hne t) hZ1 hZ2 hZ3
        rw [fderiv_phi0 x (gpt f t) (hne t)] at hb
        rw [norm_mul]
        have h1 : ‖N t v - L0' (x - gpt f t) v‖ ≤ max CH 0 := by
          rw [← ContinuousLinearMap.sub_apply]
          refine le_trans (ContinuousLinearMap.le_opNorm _ v) ?_
          rw [hv, mul_one]; exact le_trans hb (le_max_left _ _)
        calc ‖Wt t‖ * ‖N t v - L0' (x - gpt f t) v‖ ≤ ((1 + B) * h) * max CH 0 :=
              mul_le_mul (hWb t) h1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  · -- far part
    have hg : Integrable (fun t => (1 + B) * h * max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) := by
      have := (hwI.comp_sub_left (x 0))
      exact this.const_mul _
    refine le_trans (norm_integral_le_of_norm_le hg.integrableOn ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc.compl fun t ht => ?_
      simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at ht
      have hfar : 1 ≤ ‖x - gpt f t‖ := by
        refine le_trans ?_ (comp_le (x - gpt f t)).1
        simp only [PiLp.sub_apply, gpt0]
        rcases ht with ht | ht
        · rw [abs_of_pos (show 0 < x 0 - t by linarith [(abs_le.1 hp).1])]
          linarith [(abs_le.1 hp).1]
        · rw [abs_of_neg (show x 0 - t < 0 by linarith [(abs_le.1 hp).2])]
          linarith [(abs_le.1 hp).2]
      have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfinf t]
      have hy2 : gpt f t 1 ≤ max R Bf := by
        rw [gpt1]; exact le_trans (le_abs_self _) (le_trans (hBf t) (le_max_right _ _))
      have hx2 : x 1 ≤ max R Bf := le_trans (le_abs_self _) (le_trans hq (le_max_left _ _))
      have hC := (hCd x (gpt f t) hx1a hx2 hy1 hy2 hfar 0 (by simp)).2.1
      rw [gpt0] at hC
      refine le_trans (smul_norm' _ _) ?_
      have hw0 : 0 ≤ (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      calc ‖Wt t‖ * ‖N t‖ ≤ ((1 + B) * h) * (max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul (hWb t) (le_trans hC (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · refine le_trans (setIntegral_le_integral hg (Filter.Eventually.of_forall fun t => ?_)) ?_
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      · rw [MeasureTheory.integral_const_mul]
        have : ∫ t, (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) = wI :=
          integral_sub_left_eq_self (fun t => (1 + |t|) ^ (-(3 / 2 : ℝ))) volume (x 0)
        rw [this]; apply le_of_eq; ring

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma norm_le_coords (z : R2) : ‖z‖ ≤ |z 0| + |z 1| := by
  have h := nsq z
  have h' : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
    rw [h]; nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), sq_abs (z 0), sq_abs (z 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h'

/-- Value bound for the single layer far above `Γ`. -/
lemma far_value (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α a : ℝ)
    (ha : a < finf f) (Hh : ℝ) (hHa : a < Hh) :
    ∃ C, ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x : R2, x 1 = Hh →
      (∀ t, 1 ≤ ‖x - gpt f t‖) →
      ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  have hfinf : ∀ t, finf f ≤ f t := fun t =>
    ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (max Hh Bf) 1 one_pos
  set wI := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hwI : Integrable fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  refine ⟨(1 + B) * max Cd 0 * wI, ?_⟩
  intro ψ hψ x hx1 hfar
  set h := holderNorm0 f α ψ
  have hh : 0 ≤ h := le_trans (norm_nonneg _) (hn_sup hψ 0)
  have hxa : a < x 1 := hx1 ▸ hHa
  · have hg : Integrable (fun t => (1 + B) * h * max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) :=
      (hwI.comp_sub_left (x 0)).const_mul _
    unfold singleLayer
    refine le_trans (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun t => ?_)) ?_
    · have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfinf t]
      have hy2 : gpt f t 1 ≤ max Hh Bf := by
        rw [gpt1]; exact le_trans (le_abs_self _) (le_trans (hBf t) (le_max_right _ _))
      have hC := (hCd x (gpt f t) hxa (by rw [hx1]; exact le_max_left _ _) hy1 hy2 (hfar t) 0
        (by simp)).1
      rw [gpt0] at hC
      have hw0 : 0 ≤ (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      have hA := arcDen_le f B hB t
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.1]
      calc ‖Gimp k a 1 x (gpt f t)‖ * ‖ψ t‖ * arcDen f t ≤
            (max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) * h * (1 + B) :=
            mul_le_mul (mul_le_mul (le_trans hC (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0))
              (hn_sup hψ t) (norm_nonneg _) (by positivity)) hA.2 hA.1 (by positivity)
        _ = _ := by ring
    · rw [MeasureTheory.integral_const_mul]
      have : ∫ t, (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) = wI :=
        integral_sub_left_eq_self (fun t => (1 + |t|) ^ (-(3 / 2 : ℝ))) volume (x 0)
      rw [this]; apply le_of_eq; ring

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

theorem main (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    ∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
        (∃ t, ‖x - gpt f t‖ < η) →
        ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ := by
  intro haf D0 _ hD0b hD0
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  obtain ⟨R0, hR0⟩ := (isBounded_iff_forall_norm_le).1 hD0b
  set R := max R0 0
  have hR : 0 ≤ R := le_max_right _ _
  have hxR : ∀ x ∈ D0, ‖x‖ ≤ R := fun x hx => le_trans (hR0 x hx) (le_max_left _ _)
  set Hh := R + Bf + 1 + |a|
  have hHa : a < Hh := by
    have := neg_abs_le a; have := le_abs_self a; simp only [Hh]; linarith
  obtain ⟨Cg, hCg⟩ := grad_bound f hf k hk α hα0 hα1 a haf (2 * R + Hh) (by positivity)
  obtain ⟨Cv, hCv⟩ := far_value f hf k hk α a haf Hh hHa
  set Cg' := max Cg 0
  set Cv' := max Cv 0
  refine ⟨1, one_pos, Cg' + Cv' + Cg' * (Hh + R), ?_⟩
  intro ψ hψ x hx _
  set h := holderNorm0 f α ψ
  have hh : 0 ≤ h := le_trans (norm_nonneg _) (hn_sup hψ 0)
  have hHh0 : 0 ≤ Hh := by positivity
  have hxR' := hxR x hx
  have hxD := hD0 hx
  have hx1 : |x 1| ≤ R := le_trans (comp_le x).2 hxR'
  have hx0 : |x 0| ≤ R := le_trans (comp_le x).1 hxR'
  have hgrad : ∀ z ∈ Dplus f, ‖z‖ ≤ 2 * R + Hh →
      HasFDerivAt (singleLayer f k a 1 ψ) (fderiv ℝ (singleLayer f k a 1 ψ) z) z ∧
      ‖fderiv ℝ (singleLayer f k a 1 ψ) z‖ ≤ Cg' * h := fun z hz hzR => by
    obtain ⟨h1, h2⟩ := hCg ψ hψ z hz hzR
    exact ⟨h1, le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)⟩
  have hgx := hgrad x hxD (by linarith)
  have hfd : ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ Cg' * h := hgx.2
  refine ⟨?_, le_trans hfd (by
    have h1 : 0 ≤ Cv' * h := mul_nonneg (le_max_right _ _) hh
    have h2 : 0 ≤ Cg' * (Hh + R) * h :=
      mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) hh
    nlinarith)⟩
  -- value bound
  set e : R2 := EuclideanSpace.single 1 1
  have e0 : e 0 = 0 := by simp [e]
  have e1 : e 1 = 1 := by simp [e]
  set x' := x + (Hh - x 1) • e
  have x'0 : x' 0 = x 0 := by simp [x', e0]
  have x'1 : x' 1 = Hh := by simp [x', e1]
  have hfar : ∀ t, 1 ≤ ‖x' - gpt f t‖ := fun t => by
    refine le_trans ?_ (comp_le _).2
    simp only [PiLp.sub_apply, x'1, gpt1]
    have := (abs_le.1 (hBf t)).2
    rw [abs_of_pos (by have := abs_nonneg a; simp only [Hh]; linarith)]
    have := abs_nonneg a; simp only [Hh]; linarith
  have hv := hCv ψ hψ x' x'1 hfar
  have hxq : f (x 0) < x 1 := hxD
  have hseg : ∀ z ∈ segment ℝ x x', z ∈ Dplus f ∧ ‖z‖ ≤ 2 * R + Hh := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
    have hd : x' - x = (Hh - x 1) • e := by simp [x']
    have hz0 : (x + θ • (x' - x)) 0 = x 0 := by rw [hd]; simp [e0]
    have hz1 : (x + θ • (x' - x)) 1 = x 1 + θ * (Hh - x 1) := by rw [hd]; simp [e1]
    have hHx : 0 ≤ Hh - x 1 := by
      have := (abs_le.1 hx1).2; have := abs_nonneg a; simp only [Hh]; linarith
    refine ⟨?_, ?_⟩
    · show f ((x + θ • (x' - x)) 0) < (x + θ • (x' - x)) 1
      rw [hz0, hz1]; nlinarith
    · refine le_trans (norm_le_coords _) ?_
      rw [hz0, hz1]
      have h1 : |x 1 + θ * (Hh - x 1)| ≤ R + Hh := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.1 hx1).1, (abs_le.1 hx1).2]
      linarith
  have hmv := (convex_segment x x').norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := singleLayer f k a 1 ψ) (f' := fderiv ℝ (singleLayer f k a 1 ψ)) (C := Cg' * h)
    (fun z hz => (hgrad z (hseg z hz).1 (hseg z hz).2).1.hasFDerivWithinAt)
    (fun z hz => (hgrad z (hseg z hz).1 (hseg z hz).2).2)
    (left_mem_segment ℝ x x') (right_mem_segment ℝ x x')
  have hdist : ‖x' - x‖ ≤ Hh + R := by
    have : x' - x = (Hh - x 1) • e := by simp [x']
    rw [this, norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_eq_abs]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_nonneg hHh0]; linarith
  have hCg0 : 0 ≤ Cg' := le_max_right _ _
  have hv' : ‖singleLayer f k a 1 ψ x'‖ ≤ Cv' * h :=
    le_trans hv (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
  calc ‖singleLayer f k a 1 ψ x‖ ≤ ‖singleLayer f k a 1 ψ x'‖ +
        ‖singleLayer f k a 1 ψ x' - singleLayer f k a 1 ψ x‖ := by
        have := norm_sub_le (singleLayer f k a 1 ψ x') (singleLayer f k a 1 ψ x' - singleLayer f k a 1 ψ x)
        rw [sub_sub_cancel] at this; exact this
    _ ≤ Cv' * h + Cg' * h * (Hh + R) := add_le_add hv' (le_trans hmv
        (mul_le_mul_of_nonneg_left hdist (by positivity)))
    _ ≤ _ := by nlinarith

end SLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

noncomputable def L0r (n z : R2) : ℝ := -(1 / (2 * Real.pi)) * (innerSL ℝ n z * (‖z‖ ^ 2)⁻¹)

lemma L0'_n (z n : R2) : L0' z n = ((L0r n z : ℝ) : ℂ) := by
  simp only [L0', L0r, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  rw [real_inner_comm]; push_cast; ring

lemma L0r_hasF (n z : R2) (hz : z ≠ 0) (hn : ‖n‖ ≤ 1) :
    ∃ D : R2 →L[ℝ] ℝ, HasFDerivAt (L0r n) D z ∧ ‖D‖ ≤ 3 / (2 * Real.pi) / ‖z‖ ^ 2 := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hz2 : ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun z => innerSL ℝ n z) (innerSL ℝ n) z := (innerSL ℝ n).hasFDerivAt
  have h0 : HasFDerivAt (fun z : R2 => ‖z‖ ^ 2) ((2:ℝ) • innerSL ℝ z) z := by
    have := (hasFDerivAt_id z).norm_sq
    refine this.congr_fderiv ?_
    ext v; simp
  have h2 : HasFDerivAt (fun z : R2 => (‖z‖ ^ 2)⁻¹)
      (-((‖z‖ ^ 2) ^ 2)⁻¹ • ((2:ℝ) • innerSL ℝ z)) z := by
    have := (hasDerivAt_inv hz2).comp_hasFDerivAt z h0
    refine this.congr_fderiv ?_
    ext v; simp [smul_smul]
  have h3 := (h1.mul h2).const_mul (-(1 / (2 * Real.pi)))
  refine ⟨_, h3, ?_⟩
  have hD2 : ‖(-((‖z‖ ^ 2) ^ 2)⁻¹ • ((2:ℝ) • innerSL ℝ z) : R2 →L[ℝ] ℝ)‖ ≤ 2 * ‖z‖ / (‖z‖ ^ 2) ^ 2 := by
    rw [norm_smul, norm_neg, norm_inv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < (‖z‖ ^ 2) ^ 2), abs_two]
    rw [div_eq_inv_mul]
  have hin : |innerSL ℝ n z| ≤ ‖z‖ := by
    rw [innerSL_apply_apply]
    exact le_trans (abs_real_inner_le_norm n z) (by nlinarith [norm_nonneg z])
  have hsum : ‖(innerSL ℝ n z) • (-((‖z‖ ^ 2) ^ 2)⁻¹ • ((2:ℝ) • innerSL ℝ z)) +
      (‖z‖ ^ 2)⁻¹ • innerSL ℝ n‖ ≤ 3 / ‖z‖ ^ 2 := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul (innerSL ℝ n z), norm_smul ((‖z‖ ^ 2)⁻¹), innerSL_apply_norm, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have e1 := mul_le_mul hin hD2 (norm_nonneg _) (norm_nonneg _)
    have e2 : |(‖z‖ ^ 2)⁻¹| * ‖n‖ ≤ (‖z‖ ^ 2)⁻¹ := by
      rw [abs_of_pos (by positivity)]; exact mul_le_of_le_one_right (by positivity) hn
    have e3 : ‖z‖ * (2 * ‖z‖ / (‖z‖ ^ 2) ^ 2) + (‖z‖ ^ 2)⁻¹ = 3 / ‖z‖ ^ 2 := by
      field_simp; ring
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * ‖_‖ ≤ 1 / (2 * Real.pi) * (3 / ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

noncomputable def L0n (n z : R2) : ℂ := ((L0r n z : ℝ) : ℂ)
noncomputable def Pn (k : ℝ) (n z : R2) : ℂ :=
  aF k z * L0n n z + L0 z * fderiv ℝ (aF k) z n + fderiv ℝ (bF k) z n

lemma fderiv_PhiZ_n (k : ℝ) (n z : R2) (hz : z ≠ 0) :
    HasFDerivAt (PhiZ k) (fderiv ℝ (PhiZ k) z) z ∧ fderiv ℝ (PhiZ k) z n = Pn k n z := by
  have hPZf : PhiZ k = fun z => aF k z * L0 z + bF k z := rfl
  have hPZ : HasFDerivAt (PhiZ k) (aF k z • L0' z + L0 z • aF' k z + fderiv ℝ (bF k) z) z := by
    rw [hPZf]
    exact ((aF_hasF k z).mul (L0_hasF z hz)).add
      ((contDiff_bF k).differentiable (by norm_num) z).hasFDerivAt
  refine ⟨hPZ.differentiableAt.hasFDerivAt, ?_⟩
  rw [hPZ.fderiv, ← (aF_hasF k z).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pn, L0n,
    L0'_n]

lemma apply_hasF {g : R2 → (R2 →L[ℝ] ℂ)} {g' : R2 →L[ℝ] (R2 →L[ℝ] ℂ)} {z : R2}
    (hg : HasFDerivAt g g' z) (n : R2) (hn : ‖n‖ ≤ 1) :
    ∃ D : R2 →L[ℝ] ℂ, HasFDerivAt (fun z => g z n) D z ∧ ‖D‖ ≤ ‖g'‖ := by
  refine ⟨(ContinuousLinearMap.apply ℝ ℂ n).comp g', (ContinuousLinearMap.apply ℝ ℂ n).hasFDerivAt.comp z hg, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g') fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  calc ‖g' v n‖ ≤ ‖g' v‖ * ‖n‖ := (g' v).le_opNorm n
    _ ≤ ‖g' v‖ * 1 := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ ≤ ‖g'‖ * ‖v‖ := by rw [mul_one]; exact g'.le_opNorm v

lemma Pn_bound (k : ℝ) (hk : 0 < k) (Z : ℝ) (hZ : 0 ≤ Z) :
    ∃ K, ∀ z n : R2, z ≠ 0 → ‖z‖ ≤ Z → ‖n‖ ≤ 1 →
      ∃ DP DL : R2 →L[ℝ] ℂ, HasFDerivAt (Pn k n) DP z ∧ HasFDerivAt (L0n n) DL z ∧
        ‖DP - DL‖ ≤ K * (1 + |Real.log ‖z‖|) := by
  set Tq := (k * Z / 2) ^ 2
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Tq)).exists_bound_of_continuousOn
    ((contDiff_PJ.continuous_deriv (by norm_num)).continuousOn)
  have hM10 : 0 ≤ M1 := le_trans (norm_nonneg _) (hM1 0 ⟨le_rfl, by positivity⟩)
  have htq : ∀ z : R2, ‖z‖ ≤ Z → tq k z ∈ Icc 0 Tq := fun z hz => by
    refine ⟨by unfold tq; positivity, ?_⟩
    unfold tq
    have : k * ‖z‖ / 2 ≤ k * Z / 2 := by gcongr
    exact pow_le_pow_left₀ (by positivity) this 2
  have hca : ContDiff ℝ 1 (fderiv ℝ (aF k)) := (contDiff_aF k).fderiv_right (m := 1) (by norm_num)
  have hcb : ContDiff ℝ 1 (fderiv ℝ (bF k)) := (contDiff_bF k).fderiv_right (m := 1) (by norm_num)
  obtain ⟨M2a, hM2a⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    (hca.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M2b, hM2b⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    (hcb.continuous_fderiv (by norm_num)).continuousOn
  have hM2a0 : 0 ≤ M2a := le_trans (norm_nonneg _) (hM2a 0 (by simp [hZ]))
  have hM2b0 : 0 ≤ M2b := le_trans (norm_nonneg _) (hM2b 0 (by simp [hZ]))
  set c := (k / 2) ^ 2
  set K := M1 * c * (3 / (2 * Real.pi)) + 2 * (1 / (2 * Real.pi) * (M1 * (c * 2))) +
    1 / (2 * Real.pi) * M2a + M2b
  refine ⟨K, fun z n hz hzZ hn => ?_⟩
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hzB : z ∈ closedBall (0 : R2) Z := by rw [mem_closedBall, dist_zero_right]; exact hzZ
  obtain ⟨Dr, hDr, hDrb⟩ := L0r_hasF n z hz hn
  set DL := Complex.ofRealCLM.comp Dr
  have hDL : HasFDerivAt (L0n n) DL z := Complex.ofRealCLM.hasFDerivAt.comp z hDr
  have hDLb : ‖DL‖ ≤ 3 / (2 * Real.pi) / ‖z‖ ^ 2 := by
    refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
    rw [Complex.ofRealCLM_norm, one_mul]; exact hDrb
  obtain ⟨Da, hDa, hDab⟩ := apply_hasF ((hca.differentiable (by norm_num) z).hasFDerivAt) n hn
  obtain ⟨Db, hDb, hDbb⟩ := apply_hasF ((hcb.differentiable (by norm_num) z).hasFDerivAt) n hn
  have hP := (((aF_hasF k z).mul hDL).add ((L0_hasF z hz).mul hDa)).add hDb
  refine ⟨_, DL, hP, hDL, ?_⟩
  have hrw : aF k z • DL + L0n n z • aF' k z + (L0 z • Da + fderiv ℝ (aF k) z n • L0' z) + Db - DL =
      (aF k z - 1) • DL + L0n n z • aF' k z + L0 z • Da + fderiv ℝ (aF k) z n • L0' z + Db := by
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  rw [hrw]
  -- pieces
  have hzi := htq z hzZ
  have hM1z : |deriv PJ (tq k z)| ≤ M1 := by have := hM1 _ hzi; rwa [Real.norm_eq_abs] at this
  have haF1 : ‖aF k z - 1‖ ≤ M1 * tq k z := by
    have := (convex_Icc (0:ℝ) Tq).norm_image_sub_le_of_norm_deriv_le (f := PJ)
      (fun s _ => contDiff_PJ.differentiable (by norm_num) s)
      (fun s hs => hM1 s hs) ⟨le_rfl, by positivity⟩ hzi
    rw [PJ_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hzi.1] at this
    rw [aF, show ((PJ (tq k z) : ℝ) : ℂ) - 1 = ((PJ (tq k z) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact this
  have haF' := aF'_norm k z M1 hM1z
  have han : ‖fderiv ℝ (aF k) z n‖ ≤ M1 * (c * (2 * ‖z‖)) := by
    rw [(aF_hasF k z).fderiv]
    exact le_trans ((aF' k z).le_opNorm n) (le_trans (mul_le_of_le_one_right (norm_nonneg _) hn) haF')
  have hL0n : ‖L0n n z‖ ≤ 1 / (2 * Real.pi) / ‖z‖ := by
    rw [L0n, ← L0'_n]
    exact le_trans ((L0' z).le_opNorm n) (le_trans (mul_le_of_le_one_right (norm_nonneg _) hn)
      (L0'_norm z hz))
  have t1 : ‖(aF k z - 1) • DL‖ ≤ M1 * c * (3 / (2 * Real.pi)) := by
    refine le_trans (smul_norm' _ _) ?_
    refine le_trans (mul_le_mul haF1 hDLb (norm_nonneg _) (mul_nonneg hM10 hzi.1)) (le_of_eq ?_)
    unfold tq; simp only [c]; field_simp
  have t2 : ‖L0n n z • aF' k z‖ ≤ 1 / (2 * Real.pi) * (M1 * (c * 2)) := by
    refine le_trans (smul_norm' _ _) ?_
    refine le_trans (mul_le_mul hL0n haF' (norm_nonneg _) (by positivity)) (le_of_eq ?_)
    field_simp; simp only [c]; ring
  have t3 : ‖L0 z • Da‖ ≤ 1 / (2 * Real.pi) * M2a * |Real.log ‖z‖| := by
    refine le_trans (smul_norm' _ _) ?_
    rw [L0_norm]
    have := le_trans hDab (hM2a z hzB)
    calc 1 / (2 * Real.pi) * |Real.log ‖z‖| * ‖Da‖ ≤ 1 / (2 * Real.pi) * |Real.log ‖z‖| * M2a :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have t4 : ‖fderiv ℝ (aF k) z n • L0' z‖ ≤ 1 / (2 * Real.pi) * (M1 * (c * 2)) := by
    refine le_trans (smul_norm' _ _) ?_
    refine le_trans (mul_le_mul han (L0'_norm z hz) (norm_nonneg _) (by positivity)) (le_of_eq ?_)
    field_simp
  have t5 : ‖Db‖ ≤ M2b := le_trans hDbb (hM2b z hzB)
  have hlog := abs_nonneg (Real.log ‖z‖)
  have hK : 0 ≤ M1 * c * (3 / (2 * Real.pi)) + 2 * (1 / (2 * Real.pi) * (M1 * (c * 2))) + M2b := by
    positivity
  calc _ ≤ ‖(aF k z - 1) • DL‖ + ‖L0n n z • aF' k z‖ + ‖L0 z • Da‖ +
        ‖fderiv ℝ (aF k) z n • L0' z‖ + ‖Db‖ := by
        exact le_trans (norm_add_le _ _) (add_le_add norm_add₄_le le_rfl)
    _ ≤ (M1 * c * (3 / (2 * Real.pi)) + 2 * (1 / (2 * Real.pi) * (M1 * (c * 2))) + M2b) +
          1 / (2 * Real.pi) * M2a * |Real.log ‖z‖| := by linarith
    _ ≤ _ := by
        have h2 : 0 ≤ 1 / (2 * Real.pi) * M2a := by positivity
        have e : K * (1 + |Real.log ‖z‖|) = (M1 * c * (3 / (2 * Real.pi)) +
            2 * (1 / (2 * Real.pi) * (M1 * (c * 2))) + M2b) + 1 / (2 * Real.pi) * M2a * |Real.log ‖z‖| +
            (1 / (2 * Real.pi) * M2a + (M1 * c * (3 / (2 * Real.pi)) +
              2 * (1 / (2 * Real.pi) * (M1 * (c * 2))) + M2b) * |Real.log ‖z‖|) := by
          simp only [K]; ring
        rw [e]
        have := mul_nonneg hK hlog
        linarith

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

noncomputable def Rl : R2 →L[ℝ] R2 :=
  ContinuousLinearMap.id ℝ R2 -
    (2:ℝ) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1:ℝ))

lemma Rl_apply (v : R2) : Rl v = pt (v 0) (-(v 1)) := by
  ext i; fin_cases i <;> simp [Rl, pt] <;> ring

lemma refl_eq (a : ℝ) (y : R2) : refl a y = Rl y + pt 0 (2 * a) := by
  rw [Rl_apply]; ext i; fin_cases i <;> simp [RoughSurfaceScattering.refl, pt] <;> ring

lemma Rl_norm (v : R2) : ‖Rl v‖ ≤ ‖v‖ := by
  have h1 := nsq (Rl v); have h2 := nsq v
  rw [Rl_apply] at h1 ⊢
  have : ‖pt (v 0) (-v 1)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h1, h2]; simp [pt]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

lemma refl_hasF (a : ℝ) (y : R2) : HasFDerivAt (refl a) Rl y := by
  have : refl a = fun y => Rl y + pt 0 (2 * a) := funext (refl_eq a)
  rw [this]; exact Rl.hasFDerivAt.add_const _

lemma D2_bound (k : ℝ) (hk : 0 < k) (a δ Z : ℝ) (hδ : 0 < δ) (hZ : 0 ≤ Z) :
    ∃ K, ∀ x y n : R2, x ≠ y → ‖x - y‖ ≤ Z → ‖x - refl a y‖ ≤ Z → δ ≤ (x - refl a y) 1 →
      ‖n‖ ≤ 1 →
      ‖fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y n) x -
        fderiv ℝ (fun x' => fderiv ℝ (fun y' => Phi 0 x' y') y n) x‖ ≤
        K * (1 + |Real.log ‖x - y‖|) := by
  obtain ⟨K1, hK1⟩ := Pn_bound k hk Z hZ
  set Kw := closedBall (0 : R2) Z ∩ {w : R2 | δ ≤ w 1}
  have hKw : IsCompact Kw := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hQd : ∀ w : R2, 0 < w 1 → ContDiffAt ℝ 2 (QQ k) w := fun w hw =>
    (contDiffAt_PhiZ k w (fun h => by rw [h] at hw; simp at hw)).add (contDiffAt_Pimp k hk w hw)
  have hQ1 : ∀ w : R2, 0 < w 1 → ContDiffAt ℝ 1 (fderiv ℝ (QQ k)) w := fun w hw =>
    (hQd w hw).fderiv_right (m := 1) (by norm_num)
  obtain ⟨MQ, hMQ⟩ := hKw.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ (QQ k)))
    (fun w hw => ((hQ1 w (by linarith [hw.2.out])).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
  set K := max K1 0 + max MQ 0
  refine ⟨K, fun x y n hxy hz hw hw1 hn => ?_⟩
  have hz0 : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hwp : 0 < (x - refl a y) 1 := lt_of_lt_of_le hδ hw1
  -- open neighbourhood
  set U := {x' : R2 | x' ≠ y} ∩ {x' : R2 | x' ≠ refl a y} ∩ {x' : R2 | 0 < (x' - refl a y) 1}
  have hUo : IsOpen U := (isOpen_ne.inter isOpen_ne).inter (isOpen_lt continuous_const (by fun_prop))
  have hxr : x ≠ refl a y := fun h => by
    have : (x - refl a y) 1 = 0 := by rw [h, sub_self]; rfl
    linarith
  have hxU : x ∈ U := ⟨⟨hxy, hxr⟩, hwp⟩
  -- inner derivative formula
  have hinner : ∀ x' ∈ U, fderiv ℝ (fun y' => Gimp k a 1 x' y') y n =
      -(Pn k n (x' - y)) - fderiv ℝ (QQ k) (x' - refl a y) (Rl n) := by
    rintro x' ⟨⟨h1, h2⟩, h3⟩
    have hz' : x' - y ≠ 0 := sub_ne_zero.2 h1
    obtain ⟨hPZ, hPZn⟩ := fderiv_PhiZ_n k n (x' - y) hz'
    have hA := hPZ.comp y ((hasFDerivAt_id y).const_sub x')
    have hQ := ((hQd _ h3).differentiableAt (by norm_num)).hasFDerivAt.comp y
      ((refl_hasF a y).const_sub x')
    have hG : HasFDerivAt (fun y' => Gimp k a 1 x' y')
        ((fderiv ℝ (PhiZ k) (x' - y)).comp (-ContinuousLinearMap.id ℝ R2) +
          (fderiv ℝ (QQ k) (x' - refl a y)).comp (-Rl)) y := by
      refine (hA.add hQ).congr_of_eventuallyEq ?_
      have o1 : {y' : R2 | x' ≠ y'} ∈ nhds y :=
        (isOpen_ne_fun continuous_const continuous_id).mem_nhds h1
      have o2 : {y' : R2 | x' ≠ refl a y'} ∈ nhds y :=
        (isOpen_ne_fun continuous_const (contDiff_refl a).continuous).mem_nhds h2
      filter_upwards [o1, o2] with y' g1 g2
      show Gimp k a 1 x' y' = PhiZ k (x' - y') + QQ k (x' - refl a y')
      simp only [Gimp, QQ]
      rw [Phi_eq_PhiZ k hk x' y' g1, Phi_eq_PhiZ k hk x' (refl a y') g2]
      ring
    rw [hG.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, map_neg, hPZn]
    ring
  have hinner0 : ∀ x' ∈ U, fderiv ℝ (fun y' => Phi 0 x' y') y n = -(L0n n (x' - y)) := by
    rintro x' ⟨⟨h1, _⟩, _⟩
    have hA := (L0_hasF (x' - y) (sub_ne_zero.2 h1)).comp y ((hasFDerivAt_id y).const_sub x')
    have hA' : HasFDerivAt (fun y' => Phi 0 x' y')
        ((L0' (x' - y)).comp (-ContinuousLinearMap.id ℝ R2)) y :=
      hA.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => by simp [phi0_eq])
    rw [hA'.fderiv]
    simp [L0n, L0'_n]
  -- outer derivatives
  obtain ⟨DP, DL, hDP, hDL, hb⟩ := hK1 (x - y) n hz0 hz hn
  have hQ1x := hQ1 _ hwp
  obtain ⟨DQ, hDQ, hDQb⟩ := apply_hasF ((hQ1x.differentiableAt (by norm_num)).hasFDerivAt) (Rl n)
    (le_trans (Rl_norm n) hn)
  have hF : HasFDerivAt (fun x' => -(Pn k n (x' - y)) - fderiv ℝ (QQ k) (x' - refl a y) (Rl n))
      (-DP - DQ) x := by
    have h1 := hDP.comp x ((hasFDerivAt_id x).sub_const y)
    have h2 := hDQ.comp x ((hasFDerivAt_id x).sub_const (refl a y))
    simp only [ContinuousLinearMap.comp_id] at h1 h2
    exact h1.neg.sub h2
  have hF0 : HasFDerivAt (fun x' => -(L0n n (x' - y))) (-DL) x := by
    have h1 := hDL.comp x ((hasFDerivAt_id x).sub_const y)
    simp only [ContinuousLinearMap.comp_id] at h1
    exact h1.neg
  have e1 : fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y n) x = -DP - DQ := by
    refine (hF.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [hUo.mem_nhds hxU] with x' hx' using hinner x' hx'
  have e2 : fderiv ℝ (fun x' => fderiv ℝ (fun y' => Phi 0 x' y') y n) x = -DL := by
    refine (hF0.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [hUo.mem_nhds hxU] with x' hx' using hinner0 x' hx'
  rw [e1, e2]
  have hwK : x - refl a y ∈ Kw := ⟨by rw [mem_closedBall, dist_zero_right]; exact hw, hw1⟩
  have hQb : ‖DQ‖ ≤ max MQ 0 := le_trans hDQb (le_trans (hMQ _ hwK) (le_max_left _ _))
  have hlog := abs_nonneg (Real.log ‖x - y‖)
  calc ‖-DP - DQ - -DL‖ = ‖-(DP - DL) - DQ‖ := by congr 1; abel
    _ ≤ ‖DP - DL‖ + ‖DQ‖ := by rw [sub_eq_add_neg]; exact le_trans (norm_add_le _ _) (by
          rw [norm_neg, norm_neg])
    _ ≤ K1 * (1 + |Real.log ‖x - y‖|) + max MQ 0 := add_le_add hb hQb
    _ ≤ _ := by
        simp only [K]
        have := le_max_left K1 0
        have h0 : 0 ≤ max MQ 0 := le_max_right _ _
        nlinarith [mul_le_mul_of_nonneg_right this (by linarith : (0:ℝ) ≤ 1 + |Real.log ‖x - y‖|)]

end DLN

open MeasureTheory Set intervalIntegral

namespace DLN
open SLN

section
variable (f : ℝ → ℝ) (p q v0 v1 : ℝ)

/-- `Φv(t) = (v1 u - v0 w)/g`. -/
noncomputable def Phv (t : ℝ) : ℝ := (v1 * (p - t) - v0 * (q - f t)) / gg f p q t

/-- Laplace double-layer gradient density. -/
noncomputable def lap (t : ℝ) : ℝ :=
  (-(deriv f t) * v0 + v1) / gg f p q t -
    2 * ((q - f t) - deriv f t * (p - t)) * ((p - t) * v0 + (q - f t) * v1) / gg f p q t ^ 2

lemma Phv_hasDeriv (hfd : Differentiable ℝ f) (t : ℝ) (hg : 0 < gg f p q t) :
    HasDerivAt (Phv f p q v0 v1) (lap f p q v0 v1 t) t := by
  have hn : HasDerivAt (fun t => v1 * (p - t) - v0 * (q - f t)) (v1 * (-1) - v0 * (-deriv f t)) t :=
    (((hasDerivAt_id t).const_sub p).const_mul v1).sub
      (((hfd t).hasDerivAt.const_sub q).const_mul v0)
  have := hn.div (gg_hasDeriv f hfd p q t) hg.ne'
  refine this.congr_deriv ?_
  unfold lap; field_simp
  unfold gg; ring

end

lemma ibp (φ φ' : ℝ → ℂ) (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ')
    (P L : ℝ → ℝ) (hP : ∀ t, HasDerivAt P (L t) t) (hL : Continuous L) (a b : ℝ) :
    ∫ t in a..b, φ t * ((L t : ℝ) : ℂ) =
      φ b * ((P b : ℝ) : ℂ) - φ a * ((P a : ℝ) : ℂ) - ∫ t in a..b, φ' t * ((P t : ℝ) : ℂ) := by
  have hPc : ∀ t, HasDerivAt (fun t => ((P t : ℝ) : ℂ)) ((L t : ℝ) : ℂ) t := fun t =>
    (hP t).ofReal_comp
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hφ t) (fun t _ => hPc t)
    (hφ'.intervalIntegrable _ _) ((Complex.continuous_ofReal.comp hL).intervalIntegrable _ _)

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

lemma L0r_hasF' (n z : R2) (hz : z ≠ 0) :
    HasFDerivAt (L0r n)
      ((-(1 / (2 * Real.pi))) • ((innerSL ℝ n z) • (-((‖z‖ ^ 2) ^ 2)⁻¹ • ((2:ℝ) • innerSL ℝ z)) +
        (‖z‖ ^ 2)⁻¹ • innerSL ℝ n)) z := by
  have hz2 : ‖z‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 hz; positivity
  have h1 : HasFDerivAt (fun z => innerSL ℝ n z) (innerSL ℝ n) z := (innerSL ℝ n).hasFDerivAt
  have h0 : HasFDerivAt (fun z : R2 => ‖z‖ ^ 2) ((2:ℝ) • innerSL ℝ z) z := by
    have := (hasFDerivAt_id z).norm_sq
    refine this.congr_fderiv ?_
    ext v; simp
  have h2 : HasFDerivAt (fun z : R2 => (‖z‖ ^ 2)⁻¹)
      (-((‖z‖ ^ 2) ^ 2)⁻¹ • ((2:ℝ) • innerSL ℝ z)) z := by
    have := (hasDerivAt_inv hz2).comp_hasFDerivAt z h0
    refine this.congr_fderiv ?_
    ext v; simp [smul_smul]
  exact (h1.mul h2).const_mul (-(1 / (2 * Real.pi)))

lemma inner_pt' (a b : ℝ) (w : R2) : @inner ℝ R2 _ (pt a b) w = a * w 0 + b * w 1 := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma inner_R2 (z w : R2) : @inner ℝ R2 _ z w = z 0 * w 0 + z 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma lap_bridge (f : ℝ → ℝ) (x : R2) (t : ℝ) (hx : x ≠ gpt f t) (v : R2) :
    fderiv ℝ (fun x' => fderiv ℝ (fun y' => Phi 0 x' y') (gpt f t) (normalUp f t)) x v *
      (arcDen f t : ℂ) = ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ) := by
  set y := gpt f t
  set n := normalUp f t
  set U := {x' : R2 | x' ≠ y}
  have hUo : IsOpen U := isOpen_ne
  have hinner0 : ∀ x' ∈ U, fderiv ℝ (fun y' => Phi 0 x' y') y n = -(L0n n (x' - y)) := by
    intro x' h1
    have hA := (L0_hasF (x' - y) (sub_ne_zero.2 h1)).comp y ((hasFDerivAt_id y).const_sub x')
    have hA' : HasFDerivAt (fun y' => Phi 0 x' y')
        ((L0' (x' - y)).comp (-ContinuousLinearMap.id ℝ R2)) y :=
      hA.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => by simp [phi0_eq])
    rw [hA'.fderiv]
    simp [L0n, L0'_n]
  have hz : x - y ≠ 0 := sub_ne_zero.2 hx
  have hD := Complex.ofRealCLM.hasFDerivAt.comp (x - y) (L0r_hasF' n (x - y) hz)
  have hF0 : HasFDerivAt (fun x' => -(L0n n (x' - y)))
      (-(Complex.ofRealCLM.comp ((-(1 / (2 * Real.pi))) • ((innerSL ℝ n (x - y)) •
        (-((‖x - y‖ ^ 2) ^ 2)⁻¹ • ((2:ℝ) • innerSL ℝ (x - y))) +
        (‖x - y‖ ^ 2)⁻¹ • innerSL ℝ n)))) x := by
    have h1 := hD.comp x ((hasFDerivAt_id x).sub_const y)
    simp only [ContinuousLinearMap.comp_id] at h1
    exact h1.neg
  have hev : (fun x' => fderiv ℝ (fun y' => Phi 0 x' y') y n) =ᶠ[nhds x]
      fun x' => -(L0n n (x' - y)) := by
    filter_upwards [hUo.mem_nhds hx] with x' hx' using hinner0 x' hx'
  rw [(hF0.congr_of_eventuallyEq hev).fderiv]
  have hρ : 0 < arcDen f t := Real.sqrt_pos.2 (by positivity)
  have hn : n = -((arcDen f t)⁻¹ • pt (deriv f t) (-1)) := rfl
  have hg := gg_eq f x t
  have hg0 : 0 < ‖x - y‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, innerSL_apply_apply,
    smul_eq_mul, Complex.ofRealCLM_apply]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  rw [hn, inner_neg_left, inner_neg_left, inner_smul_left, inner_smul_left, inner_pt', inner_pt',
    inner_R2]
  simp only [PiLp.sub_apply, gpt0, gpt1, y, RCLike.conj_to_real] at *
  rw [hg]
  unfold lap
  have hg' : 0 < gg f (x 0) (x 1) t := by rw [← hg]; exact hg0
  field_simp
  ring

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

lemma normalUp_norm (f : ℝ → ℝ) (s : ℝ) : ‖normalUp f s‖ = 1 := by
  have hpos : 0 < arcDen f s := Real.sqrt_pos.mpr (by positivity)
  have hpt : ‖pt (deriv f s) (-1)‖ = arcDen f s := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pt, arcDen]
    ring_nf
  rw [normalUp, norm_neg, normal, norm_smul, hpt, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

lemma hn_sup' {E : Type*} [NormedAddCommGroup E] {f : ℝ → ℝ} {α : ℝ} {ψ : ℝ → E}
    (hψ : IsBC0AlphaGam f α ψ) (t : ℝ) : ‖ψ t‖ ≤ holderNorm0 f α ψ := by
  obtain ⟨M, hM⟩ := hψ.2.1
  have hb : BddAbove (Set.range fun s => ‖ψ s‖) := ⟨M, by rintro _ ⟨s, rfl⟩; exact hM s⟩
  have h1 : ‖ψ t‖ ≤ supNormGam ψ := le_ciSup hb t
  have h2 : 0 ≤ ⨆ p : {p : ℝ × ℝ // p.1 ≠ p.2},
      ‖ψ p.1.1 - ψ p.1.2‖ / ‖gpt f p.1.1 - gpt f p.1.2‖ ^ α :=
    Real.iSup_nonneg fun _ => by positivity
  unfold holderNorm0; linarith

lemma hn_hol' {E : Type*} [NormedAddCommGroup E] {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) {ψ : ℝ → E}
    (hψ : IsBC0AlphaGam f α ψ) (s t : ℝ) :
    ‖ψ s - ψ t‖ ≤ holderNorm0 f α ψ * ‖gpt f s - gpt f t‖ ^ α := by
  obtain ⟨M, hM⟩ := hψ.2.1
  obtain ⟨H, hH⟩ := hψ.2.2
  by_cases hst : s = t
  · subst hst; simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  have hne : gpt f s - gpt f t ≠ 0 := by
    intro h; apply hst
    have := congrArg (fun v : R2 => v 0) h; simpa [gpt0] using sub_eq_zero.1 this
  have hp : 0 < ‖gpt f s - gpt f t‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) _
  have hb : BddAbove (Set.range fun p : {p : ℝ × ℝ // p.1 ≠ p.2} =>
      ‖ψ p.1.1 - ψ p.1.2‖ / ‖gpt f p.1.1 - gpt f p.1.2‖ ^ α) := by
    refine ⟨max H 0, ?_⟩
    rintro _ ⟨⟨⟨s', t'⟩, h'⟩, rfl⟩
    simp only
    rcases eq_or_ne ‖gpt f s' - gpt f t'‖ 0 with h0 | h0
    · rw [h0, Real.zero_rpow hα.ne', div_zero]; exact le_max_right _ _
    · rw [div_le_iff₀ (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) _)]
      exact le_trans (hH s' t') (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h1 := le_ciSup hb ⟨(s, t), hst⟩
  simp only at h1
  have h0 : 0 ≤ supNormGam ψ := Real.iSup_nonneg fun _ => norm_nonneg _
  rw [div_le_iff₀ hp] at h1
  unfold holderNorm0
  nlinarith

lemma hn0_nonneg {E : Type*} [NormedAddCommGroup E] {f : ℝ → ℝ} {α : ℝ} {ψ : ℝ → E}
    (hψ : IsBC0AlphaGam f α ψ) : 0 ≤ holderNorm0 f α ψ := le_trans (norm_nonneg _) (hn_sup' hψ 0)

lemma comp0_le (w : EuclideanSpace ℂ (Fin 2)) : ‖w 0‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  calc ‖w 0‖ = √(‖w 0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

section
variable {f : ℝ → ℝ} {α : ℝ} {φ : ℝ → ℂ} (hφ : IsBC1AlphaGam f α φ)
include hφ

lemma hn1_sup (t : ℝ) : ‖φ t‖ ≤ holderNorm1 f α φ := by
  obtain ⟨M, hM⟩ := hφ.1.2
  have hb : BddAbove (Set.range fun s => ‖φ s‖) := ⟨M, by rintro _ ⟨s, rfl⟩; exact hM s⟩
  have h1 : ‖φ t‖ ≤ supNormGam φ := le_ciSup hb t
  have := hn0_nonneg hφ.2.2
  unfold holderNorm1; linarith

lemma hn1_nonneg : 0 ≤ holderNorm1 f α φ := le_trans (norm_nonneg _) (hn1_sup hφ 0)

lemma hn0_le_hn1 : holderNorm0 f α (surfGrad f φ) ≤ holderNorm1 f α φ := by
  have := le_trans (norm_nonneg _) (hn1_sup hφ 0)
  have h0 : 0 ≤ supNormGam φ := Real.iSup_nonneg fun _ => norm_nonneg _
  unfold holderNorm1; linarith

lemma deriv_eq (s : ℝ) : deriv φ s = ((1 + deriv f s ^ 2 : ℝ) : ℂ) * surfGrad f φ s 0 := by
  have h : ((1 + deriv f s ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0:ℝ) < 1 + deriv f s ^ 2).ne'
  have h' : (1 + ((deriv f s : ℝ) : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h
  simp [surfGrad]
  field_simp [h']

lemma deriv_cont (hfc : Continuous (deriv f)) : Continuous (deriv φ) := by
  have h1 : Continuous fun s => surfGrad f φ s 0 :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hφ.2.2.1)
  have : deriv φ = fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * surfGrad f φ s 0 := funext (deriv_eq hφ)
  rw [this]
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul h1

lemma deriv_bd (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (t : ℝ) :
    ‖deriv φ t‖ ≤ (1 + B ^ 2) * holderNorm1 f α φ := by
  rw [deriv_eq hφ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := le_trans (comp0_le (surfGrad f φ t)) (le_trans (hn_sup' hφ.2.2 t) (hn0_le_hn1 hφ))
  have h2 : 1 + deriv f t ^ 2 ≤ 1 + B ^ 2 := by nlinarith [sq_abs (deriv f t), abs_nonneg (deriv f t), hB t]
  exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)

lemma deriv_hol (hα : 0 < α) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (s t : ℝ) :
    ‖deriv φ s - deriv φ t‖ ≤ (1 + B ^ 2) * holderNorm1 f α φ * ‖gpt f s - gpt f t‖ ^ α +
      2 * B * Lf * holderNorm1 f α φ * |s - t| := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf := Lf_nonneg hL
  set h := holderNorm1 f α φ
  have hh := hn1_nonneg hφ
  rw [deriv_eq hφ, deriv_eq hφ]
  have e : ((1 + deriv f s ^ 2 : ℝ) : ℂ) * surfGrad f φ s 0 - ((1 + deriv f t ^ 2 : ℝ) : ℂ) * surfGrad f φ t 0 =
      ((1 + deriv f s ^ 2 : ℝ) : ℂ) * (surfGrad f φ s 0 - surfGrad f φ t 0) +
        ((deriv f s ^ 2 - deriv f t ^ 2 : ℝ) : ℂ) * surfGrad f φ t 0 := by push_cast; ring
  rw [e]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖surfGrad f φ s 0 - surfGrad f φ t 0‖ ≤ h * ‖gpt f s - gpt f t‖ ^ α := by
      have := comp0_le (surfGrad f φ s - surfGrad f φ t)
      simp only [PiLp.sub_apply] at this
      exact le_trans this (le_trans (hn_hol' hα hφ.2.2 s t)
        (mul_le_mul_of_nonneg_right (hn0_le_hn1 hφ) (by positivity)))
    have h2 : 1 + deriv f s ^ 2 ≤ 1 + B ^ 2 := by nlinarith [sq_abs (deriv f s), abs_nonneg (deriv f s), hB s]
    calc (1 + deriv f s ^ 2) * ‖surfGrad f φ s 0 - surfGrad f φ t 0‖ ≤
          (1 + B ^ 2) * (h * ‖gpt f s - gpt f t‖ ^ α) := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖surfGrad f φ t 0‖ ≤ h :=
      le_trans (comp0_le _) (le_trans (hn_sup' hφ.2.2 t) (hn0_le_hn1 hφ))
    have h2 : |deriv f s ^ 2 - deriv f t ^ 2| ≤ 2 * B * Lf * |s - t| := by
      rw [show deriv f s ^ 2 - deriv f t ^ 2 = (deriv f s - deriv f t) * (deriv f s + deriv f t) by ring,
        abs_mul]
      have h3 : |deriv f s + deriv f t| ≤ 2 * B := by
        have := abs_add_le (deriv f s) (deriv f t); linarith [hB s, hB t]
      calc |deriv f s - deriv f t| * |deriv f s + deriv f t| ≤ (Lf * |s - t|) * (2 * B) :=
            mul_le_mul (hL s t) h3 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    calc |deriv f s ^ 2 - deriv f t ^ 2| * ‖surfGrad f φ t 0‖ ≤ (2 * B * Lf * |s - t|) * h :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring

end

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

lemma dl_hasF (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α a : ℝ) (ha : a < finf f)
    (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (x : R2) (hx : x ∈ Dplus f) :
    HasFDerivAt (doubleLayer f k a 1 φ)
      (∫ t, (φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
        (gpt f t) (normalUp f t)) x) x ∧
    Integrable (fun t => (φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
        (gpt f t) (normalUp f t)) x) := by
  obtain ⟨r, hr, hball, C, hK⟩ := impedance_kernel_bounds f hf k hk a ha x hx
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  set w : ℝ → ℝ := fun t => (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hw_def
  have hw0 : ∀ t, 0 ≤ w t := fun t => Real.rpow_nonneg (by positivity) _
  have hwi : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left (x 0)
    simpa [w, Function.comp_def, Real.norm_eq_abs] using h2
  have hA := arcDen_le f B hB
  have hAc := arcDen_cont f hf.2.1
  set C0 := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hCw : ∀ {v : ℝ} (t : ℝ), v ≤ C * w t → v ≤ C0 * w t := fun t h =>
    le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 t))
  obtain ⟨Mφ, hMφ⟩ := hφ.1.2
  set Mφ' := max Mφ 0
  have hMφ' : ∀ t, ‖φ t‖ ≤ Mφ' := fun t => le_trans (hMφ t) (le_max_left _ _)
  have hzD : ∀ z ∈ Metric.ball x r, z ∈ Dplus f := fun z hz => hball (Metric.ball_subset_closedBall hz)
  have hreg := fun z hz => impedance_kernel_regularity_upper f hf k hk a ha z (hzD z hz)
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let KD : R2 → ℝ → ℂ := fun z t => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)
  have hD := lpf_hasFDeriv KD φ (arcDen f) x r hr w hwi C0 Mφ' (1 + B) hC0 (le_max_right _ _) hMφ' hA
    hφ.1.1 hAc (fun z hz => (hreg z hz).2.2.1) (hreg x hxb).2.2.2.2
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).2.1)
    (fun z hz t => hCw t (hK z (Metric.ball_subset_closedBall hz) t).2.2.2)
    (fun z hz t => ((hreg z hz).1 t).2)
  refine ⟨hD, ?_⟩
  have hcD : Continuous fun t => fderiv ℝ (fun z => KD z t) x := (hreg x hxb).2.2.2.2
  have hρAφ : Continuous fun t => φ t * (arcDen f t : ℂ) :=
    hφ.1.1.mul (Complex.continuous_ofReal.comp hAc)
  refine Integrable.mono' ((hwi.const_mul C0).const_mul (Mφ' * (1 + B)))
    ((hρAφ.smul hcD).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  refine le_trans (smul_norm' _ _) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]
  exact mul_le_mul (mul_le_mul (hMφ' t) (hA t).2 (hA t).1 (le_max_right _ _))
    (hCw t (hK x (Metric.ball_subset_closedBall hxb) t).2.2.2) (norm_nonneg _)
    (mul_nonneg (le_max_right _ _) (by linarith [(hA t).1, (hA t).2]))

/-- `|log r| ≤ Z + 3 |t-c|^{-1/2}` for `|t - c|/2 ≤ r ≤ Z`. -/
lemma log_le (r Z s : ℝ) (hr : 0 < r) (hrZ : r ≤ Z) (hs : 0 < s) (hsr : s ≤ 2 * r) :
    |Real.log r| ≤ Z + 3 * s ^ (-(1 / 2 : ℝ)) := by
  have hs0 : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs.le _
  rcases le_or_gt 1 r with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_sub_one_of_pos hr; linarith
  · rw [abs_of_neg (Real.log_neg hr h)]
    -- -log r = 2 log (r^{-1/2}) ≤ 2 r^{-1/2}
    have h1 : -Real.log r = 2 * Real.log (r ^ (-(1 / 2 : ℝ))) := by
      rw [Real.log_rpow hr]; ring
    have h2 : Real.log (r ^ (-(1 / 2 : ℝ))) ≤ r ^ (-(1 / 2 : ℝ)) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr _)) (by linarith)
    have h3 : r ^ (-(1 / 2 : ℝ)) ≤ (s / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h4 : (s / 2) ^ (-(1 / 2 : ℝ)) ≤ (3 / 2) * s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow hs.le (by norm_num)]
      have h5 : (2:ℝ) ^ (-(1 / 2 : ℝ)) ≥ 2 / 3 := by
        rw [Real.rpow_neg (by norm_num), ge_iff_le, le_inv_comm₀ (by norm_num) (by positivity)]
        rw [show (2:ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]]
        have := Real.sqrt_le_sqrt (show (2:ℝ) ≤ 9 / 4 by norm_num)
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
        linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hZ : 0 ≤ Z := by linarith
    linarith

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

lemma Phv_bd (f : ℝ → ℝ) (p q v0 v1 t : ℝ) (hg : 1 ≤ gg f p q t) (hv0 : |v0| ≤ 1) (hv1 : |v1| ≤ 1) :
    |Phv f p q v0 v1 t| ≤ 2 := by
  unfold Phv
  have hg0 : 0 < gg f p q t := by linarith
  rw [abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
  have e : gg f p q t = (p - t) ^ 2 + (q - f t) ^ 2 := rfl
  have h1 : |v1 * (p - t) - v0 * (q - f t)| ≤ |p - t| + |q - f t| := by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (by nlinarith [abs_nonneg (p - t)]) (by nlinarith [abs_nonneg (q - f t)])
  nlinarith [sq_abs (p - t), sq_abs (q - f t), abs_nonneg (p - t), abs_nonneg (q - f t),
    sq_nonneg (|p - t| - 1), sq_nonneg (|q - f t| - 1)]

lemma gg_ge_one (f : ℝ → ℝ) (p q R T t : ℝ) (hp : |p| ≤ R) (hT : R + 1 ≤ T) (ht : |t| = T) :
    1 ≤ gg f p q t := by
  have e : gg f p q t = (p - t) ^ 2 + (q - f t) ^ 2 := rfl
  have h1 : 1 ≤ |p - t| := by
    have := abs_sub_abs_le_abs_sub t p
    rw [abs_sub_comm] at this; linarith
  have : 1 ≤ (p - t) ^ 2 := by nlinarith [sq_abs (p - t)]
  nlinarith [sq_nonneg (q - f t)]

lemma lap_cont (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (p q v0 v1 : ℝ)
    (hg : ∀ t, 0 < gg f p q t) : Continuous (lap f p q v0 v1) := by
  have hgc := gg_cont f p q hfd.continuous
  have hf0 := hfd.continuous
  unfold lap
  refine Continuous.sub ((by fun_prop : Continuous fun t => -(deriv f t) * v0 + v1).div hgc
    fun t => (hg t).ne') ?_
  exact (by fun_prop : Continuous fun t =>
    2 * ((q - f t) - deriv f t * (p - t)) * ((p - t) * v0 + (q - f t) * v1)).div (hgc.pow 2)
    fun t => (pow_pos (hg t) 2).ne'

/-- Integration by parts plus the single-layer window estimate. -/
lemma ibp_window (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f))
    (B Lf Bf R : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (hBf : ∀ t, |f t| ≤ Bf) (hR : 0 ≤ R)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ)
    (p q : ℝ) (hp : |p| ≤ R) (hq : |q| ≤ R) (hg : ∀ t, 0 < gg f p q t)
    (v0 v1 : ℝ) (hv0 : |v0| ≤ 1) (hv1 : |v1| ≤ 1) :
    ‖∫ t in (-TT R Bf)..(TT R Bf), φ t * ((lap f p q v0 v1 t : ℝ) : ℂ)‖ ≤
      (4 + KW B Lf Bf R α * (1 + B) ^ 2) * holderNorm1 f α φ := by
  set T := TT R Bf
  set h := holderNorm1 f α φ
  have hh : 0 ≤ h := hn1_nonneg hφ
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hLf := Lf_nonneg hL
  have hT1 : R + 1 ≤ T := by simp only [T, TT]; linarith
  rw [ibp φ (deriv φ) (fun t => (hφ.2.1 t).hasDerivAt) (deriv_cont hφ hfc) (Phv f p q v0 v1)
    (lap f p q v0 v1) (fun t => Phv_hasDeriv f p q v0 v1 hfd t (hg t))
    (lap_cont f hfd hfc p q v0 v1 hg)]
  have hbd : ∀ s, |s| = T → ‖φ s * ((Phv f p q v0 v1 s : ℝ) : ℂ)‖ ≤ 2 * h := fun s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 2]
    exact mul_le_mul (hn1_sup hφ s) (Phv_bd f p q v0 v1 s (gg_ge_one f p q R T s hp hT1 hs) hv0 hv1)
      (abs_nonneg _) hh
  have hT0 : 0 ≤ T := by linarith [abs_nonneg p]
  have hb1 := hbd T (abs_of_nonneg hT0)
  have hb2 := hbd (-T) (by rw [abs_neg, abs_of_nonneg hT0])
  obtain ⟨c, hc⟩ := near_min f hfd.continuous p q
  set h' := (1 + B) ^ 2 * h
  have hh' : 0 ≤ h' := by positivity
  have hM0 : ‖deriv φ c‖ ≤ (1 + B) * h' := by
    refine le_trans (deriv_bd hφ B hB c) ?_
    have e : (1 + B) * h' - (1 + B ^ 2) * h = (3 * B + 2 * B ^ 2 + B ^ 3) * h := by
      simp only [h']; ring
    have : 0 ≤ (3 * B + 2 * B ^ 2 + B ^ 3) * h := by positivity
    linarith
  have hw := window f hfd hfc B Lf Bf R hB hL hBf hR α hα0 hα1 p q hp hq c hc (hg c)
    (deriv φ) (deriv_cont hφ hfc) h' hh'
    hM0
    (fun t => by
      refine le_trans (deriv_hol hφ hα0 B Lf hB hL t c) ?_
      have hG : ‖gpt f t - gpt f c‖ ^ α ≤ 2 ^ α * Real.sqrt (gg f p q t) ^ α := by
        rw [← Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (gpt_dist f p q c hc t) hα0.le
      have hY := abs_nonneg (t - c)
      refine add_le_add ?_ ?_
      · have e : (1 + B) * 2 ^ α * h' * Real.sqrt (gg f p q t) ^ α =
            ((1 + B) ^ 3 * h) * (2 ^ α * Real.sqrt (gg f p q t) ^ α) := by simp only [h']; ring
        rw [e]
        have h3 : (1 + B ^ 2) * h ≤ (1 + B) ^ 3 * h := by
          have e : (1 + B) ^ 3 * h - (1 + B ^ 2) * h = (3 * B + 2 * B ^ 2 + B ^ 3) * h := by ring
          have : 0 ≤ (3 * B + 2 * B ^ 2 + B ^ 3) * h := by positivity
          linarith
        exact mul_le_mul h3 hG (by positivity) (by positivity)
      · have e : Lf * h' * |t - c| - 2 * B * Lf * h * |t - c| = (Lf * h * |t - c|) * (1 + B ^ 2) := by
          simp only [h']; ring
        have : 0 ≤ (Lf * h * |t - c|) * (1 + B ^ 2) := by positivity
        linarith)
    v1 (-v0) hv1 (by rw [abs_neg]; exact hv0)
  have hfun : (fun t => deriv φ t * ((((p - t) * v1 + (q - f t) * -v0) / gg f p q t : ℝ) : ℂ)) =
      fun t => deriv φ t * ((Phv f p q v0 v1 t : ℝ) : ℂ) := by
    funext t; unfold Phv; congr 3; ring
  rw [hfun] at hw
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add (norm_sub_le _ _) hw) ?_
  have : KW B Lf Bf R α * h' = KW B Lf Bf R α * (1 + B) ^ 2 * h := by simp only [h']; ring
  rw [this]; nlinarith

/-- Log-singular integral bound. -/
lemma logint (A Z T R p : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T) (hp : |p| ≤ R) :
    IntegrableOn (fun t => A * (1 + Z + 3 * |t - p| ^ (-(1 / 2 : ℝ)))) (Ioc (-T) T) ∧
    ∫ t in Ioc (-T) T, A * (1 + Z + 3 * |t - p| ^ (-(1 / 2 : ℝ))) ≤
      A * ((1 + Z) * (2 * T) + 12 * (1 + (2 * T + 2 * R))) := by
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  have hii : IntervalIntegrable (fun t : ℝ => |t - p| ^ (-(1 / 2 : ℝ))) volume (-T) T := by
    have := (ii_abs_rpow _ hr (-T - p) (T - p)).comp_sub_right p
    simpa using this
  have hG : IntervalIntegrable (fun t => A * (1 + Z + 3 * |t - p| ^ (-(1 / 2 : ℝ)))) volume (-T) T :=
    ((intervalIntegrable_const).add (hii.const_mul 3)).const_mul A
  refine ⟨hG.1, ?_⟩
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hii.const_mul 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have h1 := int_abs_sub_rpow_le _ hr (-T) T p (by linarith)
  have hS : |-T - p| + |T - p| ≤ 2 * T + 2 * R := by
    have := abs_sub (-T) p; have := abs_sub T p; rw [abs_neg, abs_of_nonneg hT] at *; linarith
  have h2 : (|-T - p| + |T - p|) ^ (-(1 / 2 : ℝ) + 1) ≤ 1 + (2 * T + 2 * R) := by
    refine le_trans (rpow_le_one_add _ _ (by positivity) (by norm_num) (by norm_num)) ?_
    linarith
  have h3 : 2 * (|-T - p| + |T - p|) ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1) ≤
      4 * (1 + (2 * T + 2 * R)) := by
    rw [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num] at *
    rw [div_le_iff₀ (by norm_num)]; linarith
  simp only [smul_eq_mul, sub_neg_eq_add]
  nlinarith

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

set_option maxHeartbeats 1000000 in
theorem dgrad_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : a < finf f) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C, ∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ Dplus f, ‖x‖ ≤ R →
      HasFDerivAt (doubleLayer f k a 1 φ) (fderiv ℝ (doubleLayer f k a 1 φ) x) x ∧
      ‖fderiv ℝ (doubleLayer f k a 1 φ) x‖ ≤ C * holderNorm1 f α φ := by
  have hfd := hf.1
  have hfc := hf.2.1
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hfinf : ∀ t, finf f ≤ f t := fun t =>
    ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t
  set T := TT R Bf with hTdef
  have hT : 2 * R + Bf + 2 = T := rfl
  set δ := 2 * (finf f - a) with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  set Z := 2 * R + 2 * T + 2 * Bf + 2 * |a| + 1 with hZdef
  have hZ : 0 ≤ Z := by simp only [Z]; have := abs_nonneg a; linarith
  obtain ⟨K, hK⟩ := D2_bound k hk a δ Z hδ hZ
  set K' := max K 0
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (max R Bf) 1 one_pos
  set wI := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hwI : Integrable fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  refine ⟨1 / (2 * Real.pi) * (4 + KW B Lf Bf R α * (1 + B) ^ 2) +
    (1 + B) * K' * ((1 + Z) * (2 * T) + 12 * (1 + (2 * T + 2 * R))) +
    (1 + B) * max Cd 0 * wI, ?_⟩
  intro φ hφ x hx hxR
  set h := holderNorm1 f α φ with hhdef
  have hh : 0 ≤ h := hn1_nonneg hφ
  obtain ⟨hF, hFi⟩ := dl_hasF f hf k hk α a ha φ hφ x hx
  refine ⟨hF.fderiv ▸ hF, ?_⟩
  rw [hF.fderiv]
  set N : ℝ → (R2 →L[ℝ] ℂ) := fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
    (gpt f t) (normalUp f t)) x with hN
  set Lp : ℝ → (R2 →L[ℝ] ℂ) := fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => Phi 0 z y)
    (gpt f t) (normalUp f t)) x with hLp
  have hWb : ∀ t, ‖φ t * (arcDen f t : ℂ)‖ ≤ (1 + B) * h := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (arcDen_le f B hB t).1]
    rw [mul_comm (1 + B)]
    exact mul_le_mul (hn1_sup hφ t) (arcDen_le f B hB t).2 (arcDen_le f B hB t).1 hh
  have hp : |x 0| ≤ R := le_trans (comp_le x).1 hxR
  have hq : |x 1| ≤ R := le_trans (comp_le x).2 hxR
  have hxq : f (x 0) < x 1 := hx
  have hx1a : a < x 1 := by linarith [hfinf (x 0)]
  rw [← integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) hFi]
  refine le_trans (norm_add_le _ _) ?_
  rw [add_mul, add_mul]
  refine add_le_add ?_ ?_
  · -- window part
    have hLf := Lf_nonneg hL
    have hKW : 0 ≤ KW B Lf Bf R α := by unfold KW TT MG; have := Real.pi_pos; positivity
    have hT0 : 0 < T := by rw [← hT]; linarith
    have hK'0 : 0 ≤ K' := le_max_right _ _
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    have hv0 : |v 0| ≤ 1 := hv ▸ (comp_le v).1
    have hv1 : |v 1| ≤ 1 := hv ▸ (comp_le v).2
    have hFiv := hFi.integrableOn (s := Ioc (-T) T)
    rw [ContinuousLinearMap.integral_apply hFiv v]
    have hne : ∀ t, x ≠ gpt f t := fun t heq => by
      have h0 : x 0 = t := by rw [heq, gpt0]
      have h1 : x 1 = f t := by rw [heq, gpt1]
      rw [h0, h1] at hxq; exact lt_irrefl _ hxq
    have hgpos : ∀ t, 0 < gg f (x 0) (x 1) t := fun t => by
      rw [← gg_eq]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne t))) 2
    set cc : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
    set lp : ℝ → ℂ := fun t => φ t * ((lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ) with hlp
    have hlpc : Continuous lp := hφ.1.1.mul (Complex.continuous_ofReal.comp
      (lap_cont f hfd hfc _ _ _ _ hgpos))
    have happly : ∀ t, ((φ t * (arcDen f t : ℂ)) • N t) v = cc * lp t +
        φ t * (arcDen f t : ℂ) * (N t v - Lp t v) := fun t => by
      have hb := lap_bridge f x t (hne t) v
      have e : cc * ((lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ) = Lp t v * (arcDen f t : ℂ) := by
        rw [hLp]; simp only; rw [hb]; simp only [cc]; push_cast; ring
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
      simp only [hlp]
      linear_combination (-(φ t)) * e
    show ‖∫ t in Ioc (-T) T, ((φ t * (arcDen f t : ℂ)) • N t) v‖ ≤ _
    simp_rw [happly]
    have hPi : IntegrableOn (fun t => cc * lp t) (Ioc (-T) T) :=
      ((hlpc.const_mul _).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hNi : IntegrableOn (fun t => φ t * (arcDen f t : ℂ) * N t v) (Ioc (-T) T) := by
      exact (hFiv.apply_continuousLinearMap v).congr
        (Filter.Eventually.of_forall fun t => ContinuousLinearMap.smul_apply _ _ _)
    have hDi : IntegrableOn (fun t => φ t * (arcDen f t : ℂ) * (N t v - Lp t v)) (Ioc (-T) T) := by
      have := hNi.sub hPi
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioc
      have := happly t
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul] at this
      simp only [Pi.sub_apply]; rw [this]; ring
    rw [integral_add hPi hDi]
    refine le_trans (norm_add_le _ _) ?_
    refine add_le_add ?_ ?_
    · rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by linarith), norm_mul]
      have hw := ibp_window f hfd hfc B Lf Bf R hB hL hBf hR α hα0 hα1 φ hφ (x 0) (x 1) hp hq hgpos
        (v 0) (v 1) hv0 hv1
      have : ‖cc‖ = 1 / (2 * Real.pi) := by
        simp only [cc]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    · obtain ⟨hGi, hGI⟩ := logint ((1 + B) * h * K') Z T R (x 0) (by positivity) hT0.le hp
      refine le_trans (norm_integral_le_of_norm_le hGi ?_) (le_trans hGI (le_of_eq (by ring)))
      have hne_ae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ x 0 := ae_iff.2 (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_ae] with t ht htx
      have htT : |t| ≤ T := abs_le.2 ⟨ht.1.le, ht.2⟩
      obtain ⟨r1, r2, r3⟩ := rem_pt f a R T Bf x t hxR htT (hBf t)
      have hZ1 : ‖x - gpt f t‖ ≤ Z := le_trans r1 (by rw [hZdef]; have := abs_nonneg a; linarith)
      have hZ2 : ‖x - refl a (gpt f t)‖ ≤ Z :=
        le_trans r2 (by rw [hZdef]; have := abs_nonneg a; linarith)
      have hZ3 : δ ≤ (x - refl a (gpt f t)) 1 := by
        rw [r3, hδdef]; linarith [hfinf t, hfinf (x 0)]
      have hb := hK x (gpt f t) (normalUp f t) (hne t) hZ1 hZ2 hZ3 (by rw [normalUp_norm])
      have hr0 : 0 < ‖x - gpt f t‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne t))
      have hs0 : 0 < |t - x 0| := abs_pos.2 (sub_ne_zero.2 htx)
      have hsr : |t - x 0| ≤ 2 * ‖x - gpt f t‖ := by
        have := (comp_le (x - gpt f t)).1
        simp only [PiLp.sub_apply, gpt0] at this
        rw [abs_sub_comm]; linarith
      have hlog := log_le _ Z _ hr0 hZ1 hs0 hsr
      rw [norm_mul]
      have h1 : ‖N t v - Lp t v‖ ≤ K' * (1 + Z + 3 * |t - x 0| ^ (-(1 / 2 : ℝ))) := by
        rw [← ContinuousLinearMap.sub_apply]
        refine le_trans (ContinuousLinearMap.le_opNorm _ v) ?_
        rw [hv, mul_one]
        refine le_trans hb (le_trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)) ?_)
        exact mul_le_mul_of_nonneg_left (by linarith) hK'0
      calc ‖φ t * (arcDen f t : ℂ)‖ * ‖N t v - Lp t v‖ ≤
            ((1 + B) * h) * (K' * (1 + Z + 3 * |t - x 0| ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul (hWb t) h1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
  · -- far part
    have hg : Integrable (fun t => (1 + B) * h * max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) := by
      have := (hwI.comp_sub_left (x 0))
      exact this.const_mul _
    refine le_trans (norm_integral_le_of_norm_le hg.integrableOn ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc.compl fun t ht => ?_
      simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at ht
      have hfar : 1 ≤ ‖x - gpt f t‖ := by
        refine le_trans ?_ (comp_le (x - gpt f t)).1
        simp only [PiLp.sub_apply, gpt0]
        rcases ht with ht | ht
        · rw [abs_of_pos (show 0 < x 0 - t by linarith [(abs_le.1 hp).1])]
          linarith [(abs_le.1 hp).1]
        · rw [abs_of_neg (show x 0 - t < 0 by linarith [(abs_le.1 hp).2])]
          linarith [(abs_le.1 hp).2]
      have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfinf t]
      have hy2 : gpt f t 1 ≤ max R Bf := by
        rw [gpt1]; exact le_trans (le_abs_self _) (le_trans (hBf t) (le_max_right _ _))
      have hx2 : x 1 ≤ max R Bf := le_trans (le_abs_self _) (le_trans hq (le_max_left _ _))
      have hC := (hCd x (gpt f t) hx1a hx2 hy1 hy2 hfar (normalUp f t)
        (by rw [normalUp_norm])).2.2.2.2.1
      rw [gpt0] at hC
      refine le_trans (smul_norm' _ _) ?_
      have hw0 : 0 ≤ (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      calc ‖φ t * (arcDen f t : ℂ)‖ * ‖N t‖ ≤
            ((1 + B) * h) * (max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul (hWb t) (le_trans hC (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · refine le_trans (setIntegral_le_integral hg (Filter.Eventually.of_forall fun t => ?_)) ?_
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
      · rw [MeasureTheory.integral_const_mul]
        have : ∫ t, (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) = wI :=
          integral_sub_left_eq_self (fun t => (1 + |t|) ^ (-(3 / 2 : ℝ))) volume (x 0)
        rw [this]; apply le_of_eq; ring

end DLN

open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

/-- Value bound for the single layer far above `Γ`. -/
lemma dfar_value (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α a : ℝ)
    (ha : a < finf f) (Hh : ℝ) (hHa : a < Hh) :
    ∃ C, ∀ ψ : ℝ → ℂ, IsBC1AlphaGam f α ψ → ∀ x : R2, x 1 = Hh →
      (∀ t, 1 ≤ ‖x - gpt f t‖) →
      ‖doubleLayer f k a 1 ψ x‖ ≤ C * holderNorm1 f α ψ := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  have hfinf : ∀ t, finf f ≤ f t := fun t =>
    ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (max Hh Bf) 1 one_pos
  set wI := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hwI : Integrable fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  refine ⟨(1 + B) * max Cd 0 * wI, ?_⟩
  intro ψ hψ x hx1 hfar
  set h := holderNorm1 f α ψ
  have hh : 0 ≤ h := hn1_nonneg hψ
  have hxa : a < x 1 := hx1 ▸ hHa
  · have hg : Integrable (fun t => (1 + B) * h * max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) :=
      (hwI.comp_sub_left (x 0)).const_mul _
    unfold doubleLayer
    refine le_trans (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun t => ?_)) ?_
    · have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfinf t]
      have hy2 : gpt f t 1 ≤ max Hh Bf := by
        rw [gpt1]; exact le_trans (le_abs_self _) (le_trans (hBf t) (le_max_right _ _))
      have hC := (hCd x (gpt f t) hxa (by rw [hx1]; exact le_max_left _ _) hy1 hy2 (hfar t) (normalUp f t)
        (by rw [normalUp_norm])).2.2.2.1
      rw [gpt0] at hC
      have hw0 : 0 ≤ (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      have hA := arcDen_le f B hB t
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.1]
      calc ‖fderiv ℝ (fun y => Gimp k a 1 x y) (gpt f t) (normalUp f t)‖ * ‖ψ t‖ * arcDen f t ≤
            (max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) * h * (1 + B) :=
            mul_le_mul (mul_le_mul (le_trans hC (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0))
              (hn1_sup hψ t) (norm_nonneg _) (by positivity)) hA.2 hA.1 (by positivity)
        _ = _ := by ring
    · rw [MeasureTheory.integral_const_mul]
      have : ∫ t, (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) = wI :=
        integral_sub_left_eq_self (fun t => (1 + |t|) ^ (-(3 / 2 : ℝ))) volume (x 0)
      rw [this]; apply le_of_eq; ring


theorem dmain (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    ∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ ψ : ℝ → ℂ, IsBC1AlphaGam f α ψ → ∀ x ∈ D0,
        (∃ t, ‖x - gpt f t‖ < η) →
        ‖doubleLayer f k a 1 ψ x‖ ≤ C * holderNorm1 f α ψ ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm1 f α ψ := by
  intro haf D0 _ hD0b hD0
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  obtain ⟨R0, hR0⟩ := (isBounded_iff_forall_norm_le).1 hD0b
  set R := max R0 0
  have hR : 0 ≤ R := le_max_right _ _
  have hxR : ∀ x ∈ D0, ‖x‖ ≤ R := fun x hx => le_trans (hR0 x hx) (le_max_left _ _)
  set Hh := R + Bf + 1 + |a|
  have hHa : a < Hh := by
    have := neg_abs_le a; have := le_abs_self a; simp only [Hh]; linarith
  obtain ⟨Cg, hCg⟩ := dgrad_bound f hf k hk α hα0 hα1 a haf (2 * R + Hh) (by positivity)
  obtain ⟨Cv, hCv⟩ := dfar_value f hf k hk α a haf Hh hHa
  set Cg' := max Cg 0
  set Cv' := max Cv 0
  refine ⟨1, one_pos, Cg' + Cv' + Cg' * (Hh + R), ?_⟩
  intro ψ hψ x hx _
  set h := holderNorm1 f α ψ
  have hh : 0 ≤ h := hn1_nonneg hψ
  have hHh0 : 0 ≤ Hh := by positivity
  have hxR' := hxR x hx
  have hxD := hD0 hx
  have hx1 : |x 1| ≤ R := le_trans (comp_le x).2 hxR'
  have hx0 : |x 0| ≤ R := le_trans (comp_le x).1 hxR'
  have hgrad : ∀ z ∈ Dplus f, ‖z‖ ≤ 2 * R + Hh →
      HasFDerivAt (doubleLayer f k a 1 ψ) (fderiv ℝ (doubleLayer f k a 1 ψ) z) z ∧
      ‖fderiv ℝ (doubleLayer f k a 1 ψ) z‖ ≤ Cg' * h := fun z hz hzR => by
    obtain ⟨h1, h2⟩ := hCg ψ hψ z hz hzR
    exact ⟨h1, le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)⟩
  have hgx := hgrad x hxD (by linarith)
  have hfd : ‖fderiv ℝ (fun y => doubleLayer f k a 1 ψ y) x‖ ≤ Cg' * h := hgx.2
  refine ⟨?_, le_trans hfd (by
    have h1 : 0 ≤ Cv' * h := mul_nonneg (le_max_right _ _) hh
    have h2 : 0 ≤ Cg' * (Hh + R) * h :=
      mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) hh
    nlinarith)⟩
  -- value bound
  set e : R2 := EuclideanSpace.single 1 1
  have e0 : e 0 = 0 := by simp [e]
  have e1 : e 1 = 1 := by simp [e]
  set x' := x + (Hh - x 1) • e
  have x'0 : x' 0 = x 0 := by simp [x', e0]
  have x'1 : x' 1 = Hh := by simp [x', e1]
  have hfar : ∀ t, 1 ≤ ‖x' - gpt f t‖ := fun t => by
    refine le_trans ?_ (comp_le _).2
    simp only [PiLp.sub_apply, x'1, gpt1]
    have := (abs_le.1 (hBf t)).2
    rw [abs_of_pos (by have := abs_nonneg a; simp only [Hh]; linarith)]
    have := abs_nonneg a; simp only [Hh]; linarith
  have hv := hCv ψ hψ x' x'1 hfar
  have hxq : f (x 0) < x 1 := hxD
  have hseg : ∀ z ∈ segment ℝ x x', z ∈ Dplus f ∧ ‖z‖ ≤ 2 * R + Hh := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
    have hd : x' - x = (Hh - x 1) • e := by simp [x']
    have hz0 : (x + θ • (x' - x)) 0 = x 0 := by rw [hd]; simp [e0]
    have hz1 : (x + θ • (x' - x)) 1 = x 1 + θ * (Hh - x 1) := by rw [hd]; simp [e1]
    have hHx : 0 ≤ Hh - x 1 := by
      have := (abs_le.1 hx1).2; have := abs_nonneg a; simp only [Hh]; linarith
    refine ⟨?_, ?_⟩
    · show f ((x + θ • (x' - x)) 0) < (x + θ • (x' - x)) 1
      rw [hz0, hz1]; nlinarith
    · refine le_trans (norm_le_coords _) ?_
      rw [hz0, hz1]
      have h1 : |x 1 + θ * (Hh - x 1)| ≤ R + Hh := by
        rw [abs_le]; constructor <;> nlinarith [(abs_le.1 hx1).1, (abs_le.1 hx1).2]
      linarith
  have hmv := (convex_segment x x').norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := doubleLayer f k a 1 ψ) (f' := fderiv ℝ (doubleLayer f k a 1 ψ)) (C := Cg' * h)
    (fun z hz => (hgrad z (hseg z hz).1 (hseg z hz).2).1.hasFDerivWithinAt)
    (fun z hz => (hgrad z (hseg z hz).1 (hseg z hz).2).2)
    (left_mem_segment ℝ x x') (right_mem_segment ℝ x x')
  have hdist : ‖x' - x‖ ≤ Hh + R := by
    have : x' - x = (Hh - x 1) • e := by simp [x']
    rw [this, norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_eq_abs]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_nonneg hHh0]; linarith
  have hCg0 : 0 ≤ Cg' := le_max_right _ _
  have hv' : ‖doubleLayer f k a 1 ψ x'‖ ≤ Cv' * h :=
    le_trans hv (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
  calc ‖doubleLayer f k a 1 ψ x‖ ≤ ‖doubleLayer f k a 1 ψ x'‖ +
        ‖doubleLayer f k a 1 ψ x' - doubleLayer f k a 1 ψ x‖ := by
        have := norm_sub_le (doubleLayer f k a 1 ψ x') (doubleLayer f k a 1 ψ x' - doubleLayer f k a 1 ψ x)
        rw [sub_sub_cancel] at this; exact this
    _ ≤ Cv' * h + Cg' * h * (Hh + R) := add_le_add hv' (le_trans hmv
        (mul_le_mul_of_nonneg_left hdist (by positivity)))
    _ ≤ _ := by nlinarith


end DLN


open MeasureTheory Set Metric
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    ∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
        (∃ t, ‖x - gpt f t‖ < η) →
        ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ :=
  DLN.dmain f hf k hk α hα0 hα1 a ha
