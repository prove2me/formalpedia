-- Prove2me | solution 1 for RoughSurfaceScattering.point_source_cutoff_data_regular
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T02:40:55.825808+00:00
-- url     : https://prove2.me/submissions/9c22a23d-3049-4e61-be0b-4cbce1ab71d2

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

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


open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace PCD

lemma norm_ge_fst (v : R2) : |v 0| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v 0
  simpa [Real.norm_eq_abs] using this

lemma holder_of_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ) (h : ℝ → E) (hd : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    IsBC0AlphaGam f (1 / 2) h := by
  have hcont : Continuous h := hd.continuous
  obtain ⟨M0, hM0⟩ := hc.exists_bound_of_continuous hcont
  have hdc : Continuous (deriv h) := hd.continuous_deriv le_rfl
  obtain ⟨M1, hM1⟩ := hc.deriv.exists_bound_of_continuous hdc
  have hM0n : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0)
  have hM1n : 0 ≤ M1 := le_trans (norm_nonneg _) (hM1 0)
  have hdiff : Differentiable ℝ h := hd.differentiable one_ne_zero
  refine ⟨hcont, ⟨M0, hM0⟩, ⟨2 * M0 + M1, fun s t => ?_⟩⟩
  have hmv : ‖h s - h t‖ ≤ M1 * |s - t| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff x)
      (fun x _ => hM1 x) convex_univ (Set.mem_univ t) (Set.mem_univ s)
    simpa [Real.norm_eq_abs] using this
  have h2 : ‖h s - h t‖ ≤ 2 * M0 := by
    calc ‖h s - h t‖ ≤ ‖h s‖ + ‖h t‖ := norm_sub_le _ _
      _ ≤ 2 * M0 := by linarith [hM0 s, hM0 t]
  have hst : |s - t| ≤ ‖gpt f s - gpt f t‖ := by
    have := norm_ge_fst (gpt f s - gpt f t)
    simpa [gpt, pt] using this
  have hab : |s - t| ^ (1 / 2 : ℝ) ≤ ‖gpt f s - gpt f t‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) hst (by norm_num)
  have hkey : ‖h s - h t‖ ≤ (2 * M0 + M1) * |s - t| ^ (1 / 2 : ℝ) := by
    rcases le_or_gt (|s - t|) 1 with h1 | h1
    · have : |s - t| ≤ |s - t| ^ (1 / 2 : ℝ) :=
        Real.self_le_rpow_of_le_one (abs_nonneg _) h1 (by norm_num)
      have hp : 0 ≤ |s - t| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      nlinarith [mul_le_mul_of_nonneg_left this hM1n]
    · have : 1 ≤ |s - t| ^ (1 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
      nlinarith
  calc ‖h s - h t‖ ≤ (2 * M0 + M1) * |s - t| ^ (1 / 2 : ℝ) := hkey
    _ ≤ (2 * M0 + M1) * ‖gpt f s - gpt f t‖ ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hab (by linarith)

lemma gpt_contDiff (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (gpt f) := by
  refine contDiff_piLp' 2 (fun i => ?_)
  fin_cases i
  · simp [gpt, pt]; exact contDiff_id
  · simpa [gpt, pt] using hf

lemma off_curve (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) :
    ∃ δ0 > (0 : ℝ), ∀ s0 ε : ℝ, 0 < ε → ε < δ0 → ∀ t : ℝ,
      gpt f t ≠ gpt f s0 - ε • normal f s0 := by
  obtain ⟨hd, -, -, -, ⟨C, hC⟩⟩ := hf
  set L := max C 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨1 / (L + 1), by positivity, fun s0 ε hε hεlt t heq => ?_⟩
  set a := deriv f s0 with ha
  set A := Real.sqrt (1 + a ^ 2) with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hApos : 0 < A := by linarith
  have hAsq : A ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have haA : |a| ≤ A := Real.abs_le_sqrt (by nlinarith)
  set u := A⁻¹ with hu
  have huA : u * A = 1 := inv_mul_cancel₀ hApos.ne'
  have hu0 : 0 < u := inv_pos.2 hApos
  have e0 := congrArg (fun v : R2 => v 0) heq
  have e1 := congrArg (fun v : R2 => v 1) heq
  simp only [gpt, pt, normal, arcDen] at e0 e1
  simp at e0 e1
  rw [← ha, ← hA] at e0 e1
  -- e0 : t = s0 - ε * (A⁻¹ * a) ; e1 : f t = f s0 - ε * (A⁻¹ * -1)  (up to normal form)
  have ht : t - s0 = -(ε * (u * a)) := by rw [hu]; linarith
  have hft : f t - f s0 = ε * u := by rw [hu]; linarith
  -- Taylor-type bound
  have hmv : ‖(f t - a * t) - (f s0 - a * s0)‖ ≤ (L * |t - s0|) * ‖t - s0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => f x - a * x) (f' := fun x => deriv f x - a * 1)
      (fun x _ => ((hd x).hasDerivAt.sub ((hasDerivAt_id x).const_mul a)).hasDerivWithinAt)
      (fun x hx => ?_) (convex_uIcc s0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    have h1 := hC x s0
    rw [Real.rpow_one] at h1
    have h2 : |x - s0| ≤ |t - s0| := Set.abs_sub_left_of_mem_uIcc hx
    have h3 : C * |x - s0| ≤ L * |t - s0| :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 hL0)
    rw [Real.norm_eq_abs, mul_one]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hlhs : (f t - a * t) - (f s0 - a * s0) = ε * A := by
    have : (f t - a * t) - (f s0 - a * s0) = (f t - f s0) - a * (t - s0) := by ring
    rw [this, hft, ht]
    have : ε * u + a * (ε * (u * a)) = ε * u * (1 + a ^ 2) := by ring
    rw [mul_neg, sub_neg_eq_add, this, ← hAsq]
    have : ε * u * A ^ 2 = ε * A * (u * A) := by ring
    rw [this, huA, mul_one]
  rw [hlhs, abs_of_pos (by positivity)] at hmv
  have hts : |t - s0| ≤ ε := by
    rw [ht, abs_neg, abs_mul, abs_of_pos hε, abs_mul, abs_of_pos hu0]
    have : u * |a| ≤ 1 := by rw [← huA]; exact mul_le_mul_of_nonneg_left haA hu0.le
    nlinarith
  have hb : ε * A ≤ L * ε * ε := by
    have := mul_le_mul hts hts (abs_nonneg _) hε.le
    nlinarith [abs_nonneg (t - s0)]
  have hA' : A ≤ L * ε := by
    have := le_of_mul_le_mul_left (by nlinarith : ε * A ≤ ε * (L * ε)) hε
    exact this
  have : L * ε < 1 := by
    have h1 : ε * (L + 1) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hεlt; linarith
    nlinarith
  linarith

end PCD

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (kp km μ : ℝ) (hpar : ParamCond kp km μ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ χ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∀ j : ℕ, 1 ≤ j →
        IsBC1AlphaGam f (1 / 2) (fun s => ((μ⁻¹ - 1 : ℝ) : ℂ) * (χ (gpt f s) : ℂ) *
          Phi kp (gpt f s) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)) := by
  obtain ⟨δ0, hδ0, hoff⟩ := PCD.off_curve f hf
  refine ⟨δ0, hδ0, fun δ hδ hδlt χ hχ hχs j hj => ?_⟩
  set z := gpt f s0 - (δ / (j : ℝ)) • normal f s0 with hz
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hε : 0 < δ / (j : ℝ) := div_pos hδ (by linarith)
  have hεlt : δ / (j : ℝ) < δ0 := lt_of_le_of_lt (div_le_self hδ.le hj') hδlt
  have hne : ∀ t, gpt f t ≠ z := hoff s0 _ hε hεlt
  have hkp : 0 < kp := hpar.1
  have hf2c : ContDiff ℝ 2 f := hf2.1
  have hg2 : ContDiff ℝ 2 (gpt f) := PCD.gpt_contDiff f hf2c
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  have hP : ContDiff ℝ 2 (fun s => Phi kp (gpt f s) z) := by
    have e : (fun s => Phi kp (gpt f s) z) = fun s => GCD.PhiZ kp (gpt f s - z) := by
      funext s; exact GCD.Phi_eq_PhiZ kp hkp _ _ (hne s)
    rw [e, contDiff_iff_contDiffAt]
    intro s
    exact ((GCD.contDiffAt_PhiZ kp _ (sub_ne_zero.2 (hne s))).of_le (WithTop.coe_le_coe.2 le_top)).comp s
      ((hg2.sub contDiff_const).contDiffAt)
  set g : ℝ → ℂ := fun s => ((μ⁻¹ - 1 : ℝ) : ℂ) * (χ (gpt f s) : ℂ) * Phi kp (gpt f s) z
    with hg_def
  have hg : ContDiff ℝ 2 g :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hχ2.comp hg2))).mul hP
  -- compact support
  obtain ⟨R, hR⟩ := hχs.isCompact.isBounded.subset_closedBall (0 : R2)
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (K := Set.Icc (-R) R) isCompact_Icc (fun s hs => ?_)
    have hsR : R < |s| := by
      by_contra hcon
      exact hs (abs_le.1 (not_lt.1 hcon))
    have hnot : gpt f s ∉ tsupport χ := by
      intro hm
      have h1 := hR hm
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 := PCD.norm_ge_fst (gpt f s)
      have h3 : (gpt f s) 0 = s := by simp [gpt, pt]
      rw [h3] at h2
      linarith
    simp [hg_def, image_eq_zero_of_notMem_tsupport hnot]
  have hgc : Continuous g := hg.continuous
  refine ⟨⟨hgc, hgs.exists_bound_of_continuous hgc⟩, hg.differentiable (by norm_num), ?_⟩
  -- surface gradient
  have hdg : ContDiff ℝ 1 (deriv g) := by
    have := ContDiff.iterate_deriv' 1 1 (f := g) (by exact hg)
    simpa using this
  have hdf : ContDiff ℝ 1 (deriv f) := by
    have := ContDiff.iterate_deriv' 1 1 (f := f) (by exact hf2c)
    simpa using this
  have hden : ∀ s, ((1 + deriv f s ^ 2 : ℝ) : ℂ) ≠ 0 := fun s => by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + deriv f s ^ 2).ne'
  have hdenc : ContDiff ℝ 1 (fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add (hdf.pow 2))
  have hfc : ContDiff ℝ 1 (fun s => ((deriv f s : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hdf
  have hsg : ContDiff ℝ 1 (surfGrad f g) := by
    refine contDiff_piLp' 2 (fun i => ?_)
    have hinv : ContDiff ℝ 1 (fun s => (((1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.add (hdf.pow 2)).inv
        (fun s => (by positivity : (0 : ℝ) < 1 + deriv f s ^ 2).ne'))
    fin_cases i
    · have e : (fun x => surfGrad f g x 0) =
          fun s => deriv g s * (((1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ) := by
        funext s; simp [surfGrad, div_eq_mul_inv]
      show ContDiff ℝ 1 (fun x => surfGrad f g x 0)
      rw [e]; exact hdg.mul hinv
    · have e : (fun x => surfGrad f g x 1) =
          fun s => deriv g s * ((deriv f s : ℝ) : ℂ) * (((1 + deriv f s ^ 2)⁻¹ : ℝ) : ℂ) := by
        funext s; simp [surfGrad, div_eq_mul_inv]
      show ContDiff ℝ 1 (fun x => surfGrad f g x 1)
      rw [e]; exact (hdg.mul hfc).mul hinv
  have hss : HasCompactSupport (surfGrad f g) := by
    refine hgs.deriv.mono' (fun s hs => subset_tsupport _ ?_)
    intro h0
    apply hs
    ext i; fin_cases i <;> simp [surfGrad, h0]
  exact PCD.holder_of_c1 f _ hsg hss
