-- Prove2me | solution 1 for RoughSurfaceScattering.upper_single_layer_boundary_behaviour
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T02:39:08.031148+00:00
-- url     : https://prove2.me/submissions/3d3ab6ae-864b-48d7-96ca-7236ce6e8b59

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

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- Dominated convergence after the moving shift `t = σ x + u`. -/
lemma shift_tendsto {l : Filter R2} [l.IsCountablyGenerated] (F : R2 → ℝ → ℂ) (σ : R2 → ℝ)
    (s0 : ℝ) (G : ℝ → ℂ) (g : ℝ → ℝ)
    (hmeas : ∀ᶠ x in l, AEStronglyMeasurable (F x) volume)
    (hb : ∀ᶠ x in l, ∀ᵐ u, ‖F x (σ x + u)‖ ≤ g u) (hg : Integrable g)
    (hlim : ∀ᵐ u, Tendsto (fun x => F x (σ x + u)) l (𝓝 (G (s0 + u)))) :
    Tendsto (fun x => ∫ t, F x t) l (𝓝 (∫ t, G t)) := by
  have e1 : ∀ x, ∫ t, F x t = ∫ u, F x (σ x + u) := fun x =>
    (integral_add_left_eq_self (F x) (σ x)).symm
  have e2 : ∫ t, G t = ∫ u, G (s0 + u) := (integral_add_left_eq_self G s0).symm
  simp_rw [e1]; rw [e2]
  refine tendsto_integral_filter_of_dominated_convergence g ?_ hb hg hlim
  filter_upwards [hmeas] with x hx
  exact hx.comp_measurePreserving (measurePreserving_add_left volume (σ x))

lemma refl_cont (a : ℝ) : Continuous (refl a) := (contDiff_refl a).continuous

lemma Gimp_ev (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y) (hw : 0 < (x - refl a y) 1) :
    ∀ᶠ p in 𝓝 (x, y), Gimp k a 1 p.1 p.2 = PhiZ k (p.1 - p.2) + QQ k (p.1 - refl a p.2) := by
  have o1 : IsOpen {p : R2 × R2 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have o2 : IsOpen {p : R2 × R2 | 0 < (p.1 - refl a p.2) 1} :=
    isOpen_lt continuous_const ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_fst.sub ((refl_cont a).comp continuous_snd))))
  filter_upwards [o1.mem_nhds hxy, o2.mem_nhds hw] with p h1 h2
  have h3 : p.1 ≠ refl a p.2 := fun h => by
    have h2' : 0 < (p.1 - refl a p.2) 1 := h2
    rw [h, sub_self] at h2'; simp at h2'
  simp only [Gimp, QQ]
  rw [Phi_eq_PhiZ k hk _ _ h1, Phi_eq_PhiZ k hk _ _ h3]; ring

lemma QQ_cd (k : ℝ) (hk : 0 < k) (w : R2) (hw : 0 < w 1) : ContDiffAt ℝ 2 (QQ k) w :=
  (contDiffAt_PhiZ k w (fun h => by rw [h] at hw; simp at hw)).add (contDiffAt_Pimp k hk w hw)

lemma Gimp_contAt (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y) (hw : 0 < (x - refl a y) 1) :
    ContinuousAt (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (x, y) := by
  refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm (Gimp_ev k hk a x y hxy hw))
  have c1 : ContinuousAt (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContinuousAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2)
      (contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)).continuousAt
      (continuous_fst.sub continuous_snd).continuousAt
  have c2 : ContinuousAt (fun p : R2 × R2 => QQ k (p.1 - refl a p.2)) (x, y) :=
    ContinuousAt.comp (g := QQ k) (f := fun p : R2 × R2 => p.1 - refl a p.2)
      (QQ_cd k hk _ hw).continuousAt
      (continuous_fst.sub ((refl_cont a).comp continuous_snd)).continuousAt
  exact c1.add c2

lemma Gimp_val_bound (k : ℝ) (hk : 0 < k) (a δ Z : ℝ) (hδ : 0 < δ) (hZ : 0 ≤ Z) :
    ∃ K, ∀ x y : R2, x ≠ y → ‖x - y‖ ≤ Z → ‖x - refl a y‖ ≤ Z → δ ≤ (x - refl a y) 1 →
      ‖Gimp k a 1 x y‖ ≤ K * (1 + |Real.log ‖x - y‖|) := by
  obtain ⟨Ma, hMa⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    (contDiff_aF k).continuous.continuousOn
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    (contDiff_bF k).continuous.continuousOn
  set Kw := closedBall (0 : R2) Z ∩ {w : R2 | δ ≤ w 1}
  have hKw : IsCompact Kw := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  obtain ⟨MQ, hMQ⟩ := hKw.exists_bound_of_continuousOn (f := QQ k) (fun w hw =>
    (QQ_cd k hk w (by linarith [hw.2.out])).continuousAt.continuousWithinAt)
  refine ⟨max Ma 0 / (2 * Real.pi) + max Mb 0 + max MQ 0, ?_⟩
  intro x y hxy hz hw hw1
  have hwp : 0 < (x - refl a y) 1 := lt_of_lt_of_le hδ hw1
  have hxr : x ≠ refl a y := fun h => by rw [h, sub_self] at hwp; simp at hwp
  have e : Gimp k a 1 x y = aF k (x - y) * L0 (x - y) + bF k (x - y) + QQ k (x - refl a y) := by
    simp only [Gimp, QQ]
    rw [Phi_eq_PhiZ k hk _ _ hxy, Phi_eq_PhiZ k hk _ _ hxr]; simp only [PhiZ, L0]; ring
  rw [e]
  have hzb : x - y ∈ closedBall (0 : R2) Z := by rw [mem_closedBall, dist_zero_right]; exact hz
  have t1 : ‖aF k (x - y) * L0 (x - y)‖ ≤ max Ma 0 / (2 * Real.pi) * |Real.log ‖x - y‖| := by
    rw [norm_mul, L0_norm]
    calc ‖aF k (x - y)‖ * (1 / (2 * Real.pi) * |Real.log ‖x - y‖|) ≤
        max Ma 0 * (1 / (2 * Real.pi) * |Real.log ‖x - y‖|) :=
          mul_le_mul_of_nonneg_right (le_trans (hMa _ hzb) (le_max_left _ _)) (by positivity)
      _ = _ := by ring
  have t2 : ‖bF k (x - y)‖ ≤ max Mb 0 := le_trans (hMb _ hzb) (le_max_left _ _)
  have t3 : ‖QQ k (x - refl a y)‖ ≤ max MQ 0 :=
    le_trans (hMQ _ ⟨by rw [mem_closedBall, dist_zero_right]; exact hw, hw1⟩) (le_max_left _ _)
  have hL := abs_nonneg (Real.log ‖x - y‖)
  have ha0 : 0 ≤ max Ma 0 / (2 * Real.pi) := by positivity
  have hb0 : 0 ≤ max Mb 0 := le_max_right _ _
  have hq0 : 0 ≤ max MQ 0 := le_max_right _ _
  calc _ ≤ ‖aF k (x - y) * L0 (x - y)‖ + ‖bF k (x - y)‖ + ‖QQ k (x - refl a y)‖ := norm_add₃_le
    _ ≤ _ := by nlinarith [mul_nonneg ha0 hL, mul_nonneg hb0 hL, mul_nonneg hq0 hL]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma aesm_of_contAt_ne (F : ℝ → ℂ) (c : ℝ) (h : ∀ t, t ≠ c → ContinuousAt F t) :
    AEStronglyMeasurable F volume := by
  have h1 : ContinuousOn F {c}ᶜ := fun t ht => (h t ht).continuousWithinAt
  have h2 := h1.aestronglyMeasurable (μ := volume) (measurableSet_singleton c).compl
  rwa [restrict_compl_singleton] at h2

lemma log_small (r u Z : ℝ) (hu : 0 < |u|) (hu1 : |u| ≤ 1) (hur : |u| ≤ r) (hrZ : r ≤ Z) :
    |Real.log r| ≤ Z + 2 * |u| ^ (-(1 / 2 : ℝ)) := by
  have hr : 0 < r := lt_of_lt_of_le hu hur
  have h0 : 0 ≤ |u| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_or_gt 1 r with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_sub_one_of_pos hr; linarith
  · rw [abs_of_neg (Real.log_neg hr h)]
    have h1 : -Real.log r ≤ -Real.log |u| := by linarith [Real.log_le_log hu hur]
    have h2 : -Real.log |u| = 2 * Real.log (|u| ^ (-(1 / 2 : ℝ))) := by
      rw [Real.log_rpow hu]; ring
    have h3 : Real.log (|u| ^ (-(1 / 2 : ℝ))) ≤ |u| ^ (-(1 / 2 : ℝ)) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)) (by linarith)
    have hZ : 0 ≤ Z := by linarith
    linarith

/-- The standard dominating function. -/
noncomputable def domF (u : ℝ) : ℝ :=
  (1 + |u|) ^ (-(3 / 2 : ℝ)) + (Icc (-1 : ℝ) 1).indicator (fun u => 1 + |u| ^ (-(1 / 2 : ℝ))) u

lemma domF_int : Integrable domF := by
  have h1 : Integrable fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  have h2 : IntegrableOn (fun u : ℝ => 1 + |u| ^ (-(1 / 2 : ℝ))) (Icc (-1) 1) := by
    have := (intervalIntegrable_const (c := (1:ℝ)) (μ := volume) (a := -1) (b := 1)).add
      (ii_abs_rpow (-(1 / 2)) (by norm_num) (-1) 1)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 this
  exact h1.add (h2.integrable_indicator measurableSet_Icc)

lemma domF_ge_near (u : ℝ) (hu : |u| ≤ 1) : 1 + |u| ^ (-(1 / 2 : ℝ)) ≤ domF u := by
  unfold domF
  rw [indicator_of_mem (show u ∈ Icc (-1 : ℝ) 1 from abs_le.1 hu)]
  have := Real.rpow_nonneg (show (0:ℝ) ≤ 1 + |u| by positivity) (-(3 / 2 : ℝ)); linarith

lemma domF_ge_far (u : ℝ) : (1 + |u|) ^ (-(3 / 2 : ℝ)) ≤ domF u := by
  unfold domF
  have : 0 ≤ (Icc (-1 : ℝ) 1).indicator (fun u => 1 + |u| ^ (-(1 / 2 : ℝ))) u :=
    indicator_nonneg (fun u _ => by positivity) u
  linarith

lemma finf_le (f : ℝ → ℝ) (Bf : ℝ) (hBf : ∀ t, |f t| ≤ Bf) (t : ℝ) : finf f ≤ f t :=
  ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t

/-- Local log/decay bound for the impedance kernel near a boundary point. -/
lemma Gimp_dom (f : ℝ → ℝ) (Bf : ℝ) (hBf : ∀ t, |f t| ≤ Bf) (k : ℝ) (hk : 0 < k) (a : ℝ)
    (ha : a < finf f) (s : ℝ) :
    ∃ r0 > 0, ∃ A, ∀ x : R2, dist x (gpt f s) < r0 → ∀ u, u ≠ 0 →
      ‖Gimp k a 1 x (gpt f (x 0 + u))‖ ≤ A * domF u := by
  set m := finf f
  have hfm : ∀ t, m ≤ f t := finf_le f Bf hBf
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  set r0 := min 1 ((m - a) / 2)
  have hr0 : 0 < r0 := lt_min one_pos (by linarith)
  set δ := m - a
  have hδ : 0 < δ := by simp only [δ]; linarith
  set Z := 4 + 4 * Bf + 2 * |a|
  have hZ : 0 ≤ Z := by positivity
  obtain ⟨K, hK⟩ := Gimp_val_bound k hk a δ Z hδ hZ
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (Bf + 1) 1 one_pos
  refine ⟨r0, hr0, max K 0 * (1 + Z + 2) + max Cd 0, ?_⟩
  intro x hx u hu
  set t := x 0 + u
  have hxs : ‖x - gpt f s‖ < r0 := by rwa [← dist_eq_norm]
  have hx1 : |x 1 - f s| ≤ r0 := by
    have := (comp_le (x - gpt f s)).2; simp only [PiLp.sub_apply, gpt1] at this; linarith
  have hr01 : r0 ≤ 1 := min_le_left _ _
  have hr02 : r0 ≤ (m - a) / 2 := min_le_right _ _
  have hxa : a < x 1 := by linarith [(abs_le.1 hx1).1, hfm s]
  have hx1B : x 1 ≤ Bf + 1 := by linarith [(abs_le.1 hx1).2, (abs_le.1 (hBf s)).2]
  have hd0 : (x - gpt f t) 0 = -u := by simp [t, gpt0]
  have hdu : |u| ≤ ‖x - gpt f t‖ := by
    have := (comp_le (x - gpt f t)).1; rwa [hd0, abs_neg] at this
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hC0 : 0 ≤ max Cd 0 := le_max_right _ _
  have hdn := domF_ge_far u
  have hpow : 0 ≤ (1 + |u|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  rcases le_or_gt |u| 1 with hu1 | hu1
  · have hup : 0 < |u| := abs_pos.2 hu
    have hne : x ≠ gpt f t := fun h => by
      have := hdu; rw [h, sub_self, norm_zero] at this; linarith
    have hx1' : |x 1| ≤ Bf + 1 := by
      have := abs_sub_abs_le_abs_sub (x 1) (f s); linarith [hBf s]
    have hft := hBf t
    have hn1 : ‖x - gpt f t‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      rw [hd0]; simp only [PiLp.sub_apply, gpt1, abs_neg]
      have := abs_sub (x 1) (f t); simp only [Z]; linarith [abs_nonneg a]
    have hn2 : ‖x - refl a (gpt f t)‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      rw [refl_gpt]; simp only [PiLp.sub_apply, pt, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      rw [show x 0 - t = -u by simp [t], abs_neg]
      have := abs_sub (x 1) (2 * a - f t)
      have := abs_sub (2 * a) (f t)
      rw [abs_mul, abs_two] at this
      simp only [Z]; linarith
    have hn3 : δ ≤ (x - refl a (gpt f t)) 1 := by
      have key : (x - refl a (gpt f t)) 1 = x 1 + f t - 2 * a := by rw [refl_gpt]; simp [pt]; ring
      rw [key]; simp only [δ]; linarith [hfm t, (abs_le.1 hx1).1, hfm s]
    have hb := hK x _ hne hn1 hn2 hn3
    have hl := log_small _ u Z hup hu1 hdu hn1
    have hd := domF_ge_near u hu1
    have hq : 0 ≤ |u| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    calc ‖Gimp k a 1 x (gpt f t)‖ ≤ max K 0 * (1 + (Z + 2 * |u| ^ (-(1 / 2 : ℝ)))) :=
          le_trans hb (mul_le_mul (le_max_left _ _) (by linarith) (by positivity) hK0)
      _ ≤ (max K 0 * (1 + Z + 2)) * (1 + |u| ^ (-(1 / 2 : ℝ))) := by
          have : 0 ≤ max K 0 * ((Z + 1) * |u| ^ (-(1 / 2 : ℝ))) := by positivity
          nlinarith
      _ ≤ (max K 0 * (1 + Z + 2)) * domF u := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := by
          have : 0 ≤ max Cd 0 * domF u := mul_nonneg hC0 (le_trans hpow hdn)
          nlinarith
  · have hfar : 1 ≤ ‖x - gpt f t‖ := le_trans hu1.le hdu
    have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfm t]
    have hy2 : gpt f t 1 ≤ Bf + 1 := by rw [gpt1]; linarith [(abs_le.1 (hBf t)).2]
    have hC := (hCd x (gpt f t) hxa hx1B hy1 hy2 hfar 0 (by simp)).1
    rw [gpt0, show x 0 - t = -u by simp [t], abs_neg] at hC
    have hdom : 0 ≤ domF u := le_trans hpow hdn
    calc ‖Gimp k a 1 x (gpt f t)‖ ≤ max Cd 0 * domF u :=
          le_trans hC (mul_le_mul (le_max_left _ _) hdn hpow hC0)
      _ ≤ _ := by
          have : 0 ≤ max K 0 * (1 + Z + 2) * domF u := by positivity
          nlinarith

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma ae_ne0 : ∀ᵐ u : ℝ, u ≠ 0 := ae_iff.2 (by simp)

lemma gpt_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (gpt f) := by unfold gpt pt; fun_prop

lemma refl_gpt1 (f : ℝ → ℝ) (a : ℝ) (x : R2) (t : ℝ) :
    (x - refl a (gpt f t)) 1 = x 1 + f t - 2 * a := by rw [refl_gpt]; simp [pt]; ring

lemma gpt_ne (f : ℝ → ℝ) (x : R2) (t : ℝ) (ht : t ≠ x 0) : x ≠ gpt f t := fun h => by
  apply ht; rw [h, gpt0]

/-- Continuity of `x ↦ Gimp x (γ (x 0 + u))` at a point of `Γ`. -/
lemma Gimp_shift_contAt (f : ℝ → ℝ) (hf : Continuous f) (k : ℝ) (hk : 0 < k) (a : ℝ)
    (ha : ∀ t, a < f t) (s u : ℝ) (hu : u ≠ 0) :
    ContinuousAt (fun x : R2 => Gimp k a 1 x (gpt f (x 0 + u))) (gpt f s) := by
  have hne : gpt f s ≠ gpt f (s + u) := gpt_ne f _ _ (by rw [gpt0]; intro h; apply hu; linarith)
  have hw : 0 < (gpt f s - refl a (gpt f (s + u))) 1 := by
    rw [refl_gpt1, gpt1]; linarith [ha s, ha (s + u)]
  have hc := Gimp_contAt k hk a _ _ hne hw
  have hin : Continuous fun x : R2 => (x, gpt f (x 0 + u)) := by
    refine continuous_id.prodMk ((gpt_cont f hf).comp ?_)
    exact (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).add continuous_const
  have e : (fun x : R2 => (x, gpt f (x 0 + u))) (gpt f s) = (gpt f s, gpt f (s + u)) := by
    simp only [gpt0]
  have h3 := ContinuousAt.comp_of_eq hc hin.continuousAt e
  exact h3

theorem sl_contAt (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ)
    (ha : a < finf f) (ψ : ℝ → ℂ) (hψc : Continuous ψ) (M : ℝ) (hM : ∀ t, ‖ψ t‖ ≤ M) (s : ℝ) :
    ContinuousAt (singleLayer f k a 1 ψ) (gpt f s) := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  have hfc : Continuous f := hf.1.continuous
  have haf : ∀ t, a < f t := fun t => lt_of_lt_of_le ha (finf_le f Bf hBf t)
  have hAc := arcDen_cont f hf.2.1
  obtain ⟨r0, hr0, A, hA⟩ := Gimp_dom f Bf hBf k hk a ha s
  set M' := max M 0
  have hM' : ∀ t, ‖ψ t‖ ≤ M' := fun t => le_trans (hM t) (le_max_left _ _)
  set F : R2 → ℝ → ℂ := fun x t => Gimp k a 1 x (gpt f t) * ψ t * (arcDen f t : ℂ)
  show Tendsto (fun x => ∫ t, F x t) (𝓝 (gpt f s)) (𝓝 (∫ t, F (gpt f s) t))
  set rr := min r0 ((finf f - a) / 2)
  have hrr : 0 < rr := lt_min hr0 (by linarith)
  have hball : ∀ᶠ x in 𝓝 (gpt f s), dist x (gpt f s) < rr := Metric.ball_mem_nhds _ hrr
  refine shift_tendsto F (fun x => x 0) s (F (gpt f s)) (fun u => max A 0 * M' * (1 + B) * domF u)
    ?_ ?_ (domF_int.const_mul _) ?_
  · filter_upwards [hball] with x hx
    refine aesm_of_contAt_ne _ (x 0) fun t ht => ?_
    have hne := gpt_ne f x t ht
    have hw : 0 < (x - refl a (gpt f t)) 1 := by
      rw [refl_gpt1]
      have := (comp_le (x - gpt f s)).2
      simp only [PiLp.sub_apply, gpt1] at this
      rw [dist_eq_norm] at hx
      have h2 : rr ≤ (finf f - a) / 2 := min_le_right _ _
      linarith [(abs_le.1 this).1, finf_le f Bf hBf s, finf_le f Bf hBf t]
    have hc := Gimp_contAt k hk a x _ hne hw
    have hin : Continuous fun t : ℝ => (x, gpt f t) := continuous_const.prodMk (gpt_cont f hfc)
    have h3 := ContinuousAt.comp_of_eq hc hin.continuousAt rfl
    exact (h3.mul hψc.continuousAt).mul
      (Complex.continuous_ofReal.comp hAc).continuousAt
  · filter_upwards [hball] with x hx
    filter_upwards [ae_ne0] with u hu
    simp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (arcDen_le f B hB _).1]
    have h1 := hA x (lt_of_lt_of_le hx (min_le_left _ _)) u hu
    have h2 := hM' (x 0 + u)
    have h3 := (arcDen_le f B hB (x 0 + u))
    have hd : 0 ≤ domF u := le_trans (Real.rpow_nonneg (by positivity) _) (domF_ge_far u)
    calc _ ≤ (max A 0 * domF u) * M' * (1 + B) :=
          mul_le_mul (mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)) h2
            (norm_nonneg _) (by positivity)) h3.2 h3.1 (by positivity)
      _ = _ := by ring
  · filter_upwards [ae_ne0] with u hu
    have hc : ContinuousAt (fun x : R2 => F x (x 0 + u)) (gpt f s) := by
      simp only [F]
      have h1 := Gimp_shift_contAt f hfc k hk a haf s u hu
      have h2 : Continuous fun x : R2 => x 0 + u :=
        (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).add continuous_const
      exact (h1.mul (hψc.comp h2).continuousAt).mul
        ((Complex.continuous_ofReal.comp hAc).comp h2).continuousAt
    have := hc.tendsto
    rwa [gpt0] at this

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- Laplace double-layer (angle) kernel `d·N(t)/|d|²`. -/
noncomputable def kA (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (-(p - t) * deriv f t + (q - f t)) / gg f p q t

/-- Flat comparison kernel at the vertical foot `p`. -/
noncomputable def fl (f : ℝ → ℝ) (p q t : ℝ) : ℝ :=
  (q - f p) / ((t - p) ^ 2 + ((q - f p) - deriv f p * (t - p)) ^ 2)

lemma lip_of_deriv (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (s t : ℝ) : |f s - f t| ≤ B * |s - t| := by
  have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun x _ => hfd x) (fun x _ => by rw [Real.norm_eq_abs]; exact hB x)
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using this

lemma low_bd (u e D B : ℝ) (hD : |D| ≤ B * |u|) :
    u ^ 2 + e ^ 2 ≤ (2 + 2 * B ^ 2) * (u ^ 2 + (e - D) ^ 2) := by
  have h1 : D ^ 2 ≤ B ^ 2 * u ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hD
    rw [← sq, ← sq, mul_pow, sq_abs, sq_abs] at this; exact this
  have h2 : e ^ 2 ≤ 2 * (e - D) ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (e - 2 * D)]
  nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (e - D)), sq_nonneg u, mul_nonneg (sq_nonneg B) (sq_nonneg u)]

lemma E_alg (u e Δ m d B Lf : ℝ) (he : e ≠ 0) (hB0 : 0 ≤ B) (hLf : 0 ≤ Lf) (hD : |Δ| ≤ B * |u|)
    (hm : |m| ≤ B) (h1 : |u * d - Δ| ≤ Lf * u ^ 2) (h2 : |Δ - m * u| ≤ Lf * u ^ 2) :
    |(e + (u * d - Δ)) / (u ^ 2 + (e - Δ) ^ 2) - e / (u ^ 2 + (e - m * u) ^ 2)| ≤
      Lf + (2 + 2 * B ^ 2) ^ 2 * Lf * (2 + 2 * B) := by
  set c := 2 + 2 * B ^ 2
  have hc : 0 < c := by positivity
  set P := u ^ 2 + e ^ 2
  have hP : 0 < P := by have := sq_pos_of_ne_zero he; positivity
  set g := u ^ 2 + (e - Δ) ^ 2 with hgdef
  have hml : |m * u| ≤ B * |u| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hgP : P ≤ c * g := low_bd u e Δ B hD
  set Df := u ^ 2 + (e - m * u) ^ 2 with hDdef
  have hDP : P ≤ c * Df := low_bd u e (m * u) B hml
  have hg0 : 0 < g := by nlinarith
  have hD0 : 0 < Df := by nlinarith
  have hug : u ^ 2 ≤ g := by nlinarith [sq_nonneg (e - Δ)]
  have eq : (e + (u * d - Δ)) / g - e / Df =
      (u * d - Δ) / g + e * ((Δ - m * u) * (2 * e - m * u - Δ)) / (g * Df) := by
    rw [div_add_div _ _ hg0.ne' (mul_pos hg0 hD0).ne', div_sub_div _ _ hg0.ne' hD0.ne',
      div_eq_div_iff (mul_pos hg0 hD0).ne' (mul_pos hg0 (mul_pos hg0 hD0)).ne', hgdef, hDdef]
    ring
  rw [eq]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hug hLf)
  · rw [abs_div, abs_of_pos (mul_pos hg0 hD0), div_le_iff₀ (mul_pos hg0 hD0)]
    have hPP : P ^ 2 ≤ c ^ 2 * (g * Df) := by
      have := mul_le_mul hgP hDP hP.le (by positivity)
      calc P ^ 2 = P * P := sq _
        _ ≤ _ := this
        _ = _ := by ring
    have h3 : |2 * e - m * u - Δ| ≤ 2 * |e| + 2 * B * |u| := by
      have h4 := abs_sub (2 * e - m * u) Δ
      have h5 := abs_sub (2 * e) (m * u)
      rw [abs_mul, abs_two] at h5
      linarith
    have hea : |e| * |u| ≤ P := by
      have := two_mul_le_add_sq |e| |u|; rw [sq_abs, sq_abs] at this
      have := mul_nonneg (abs_nonneg e) (abs_nonneg u)
      simp only [P]; linarith
    have hu2 : u ^ 2 ≤ P := by simp only [P]; linarith [sq_nonneg e]
    have h5 : e ^ 2 * u ^ 2 ≤ P ^ 2 := by
      have : P ^ 2 - e ^ 2 * u ^ 2 = (u ^ 2) ^ 2 + e ^ 2 * u ^ 2 + (e ^ 2) ^ 2 := by simp only [P]; ring
      have : 0 ≤ (u ^ 2) ^ 2 + e ^ 2 * u ^ 2 + (e ^ 2) ^ 2 := by positivity
      linarith
    have h6 : |e| * |u| * u ^ 2 ≤ P ^ 2 := by
      rw [sq P]; exact mul_le_mul hea hu2 (sq_nonneg _) hP.le
    have e1 : |e| * u ^ 2 * (2 * |e| + 2 * B * |u|) =
        2 * (e ^ 2 * u ^ 2) + 2 * B * (|e| * |u| * u ^ 2) := by
      have : |e| * |e| = e ^ 2 := by rw [← sq, sq_abs]
      linear_combination 2 * u ^ 2 * this
    have h4 : |e| * u ^ 2 * (2 * |e| + 2 * B * |u|) ≤ (2 + 2 * B) * P ^ 2 := by
      rw [e1]; nlinarith [mul_le_mul_of_nonneg_left h6 hB0]
    calc |e * ((Δ - m * u) * (2 * e - m * u - Δ))| = |e| * (|Δ - m * u| * |2 * e - m * u - Δ|) := by
          rw [abs_mul, abs_mul]
      _ ≤ |e| * ((Lf * u ^ 2) * (2 * |e| + 2 * B * |u|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = Lf * (|e| * u ^ 2 * (2 * |e| + 2 * B * |u|)) := by ring
      _ ≤ Lf * ((2 + 2 * B) * P ^ 2) := mul_le_mul_of_nonneg_left h4 hLf
      _ ≤ Lf * ((2 + 2 * B) * (c ^ 2 * (g * Df))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPP (by positivity)) hLf
      _ = _ := by ring

lemma mul_alg (u e Δ d B Lf : ℝ) (hne : e ≠ 0 ∨ u ≠ 0) (hLf : 0 ≤ Lf) (hD : |Δ| ≤ B * |u|)
    (h1 : |u * d - Δ| ≤ Lf * u ^ 2) :
    |u| * |(e + (u * d - Δ)) / (u ^ 2 + (e - Δ) ^ 2)| ≤ (2 + 2 * B ^ 2) + Lf * |u| := by
  have hgP := low_bd u e Δ B hD
  set g := u ^ 2 + (e - Δ) ^ 2
  have hP : 0 < u ^ 2 + e ^ 2 := by
    rcases hne with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have hg0 : 0 < g := by
    have : 0 < (2 + 2 * B ^ 2) * g := lt_of_lt_of_le hP hgP
    exact pos_of_mul_pos_right this (by positivity)
  have hug : u ^ 2 ≤ g := by nlinarith [sq_nonneg (e - Δ)]
  rw [abs_div, abs_of_pos hg0, ← mul_div_assoc, div_le_iff₀ hg0]
  have hea : |u| * |e| ≤ u ^ 2 + e ^ 2 := by
    have := two_mul_le_add_sq |u| |e|; rw [sq_abs, sq_abs] at this
    nlinarith [abs_nonneg u, abs_nonneg e]
  have h2 : |e + (u * d - Δ)| ≤ |e| + Lf * u ^ 2 := le_trans (abs_add_le _ _) (by linarith)
  have h3 : Lf * |u| * u ^ 2 ≤ Lf * |u| * g := mul_le_mul_of_nonneg_left hug (by positivity)
  calc |u| * |e + (u * d - Δ)| ≤ |u| * (|e| + Lf * u ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |u| * |e| + Lf * |u| * u ^ 2 := by ring
    _ ≤ (2 + 2 * B ^ 2) * g + Lf * |u| * g := by linarith
    _ = _ := by ring

section
variable (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
  (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)

include hfd hL in
lemma tay_p (p t : ℝ) : |(f t - f p) - deriv f p * (t - p)| ≤ Lf * (t - p) ^ 2 := by
  have := taylor1 f hfd Lf hL t p
  rw [show (t - p) ^ 2 = (p - t) ^ 2 by ring, ← abs_neg]
  convert this using 2; ring

include hfd hL in
lemma tay_t (p t : ℝ) : |(t - p) * deriv f t - (f t - f p)| ≤ Lf * (t - p) ^ 2 := by
  have := taylor1 f hfd Lf hL p t
  rw [← abs_neg]; convert this using 2; ring

lemma kA_eq (p q t : ℝ) : kA f p q t =
    ((q - f p) + ((t - p) * deriv f t - (f t - f p))) / ((t - p) ^ 2 + ((q - f p) - (f t - f p)) ^ 2) := by
  unfold kA gg; congr 1 <;> ring

include hfd hB hL in
lemma E_bound (p q t : ℝ) (he : q - f p ≠ 0) :
    |kA f p q t - fl f p q t| ≤ Lf + (2 + 2 * B ^ 2) ^ 2 * Lf * (2 + 2 * B) := by
  rw [kA_eq, fl]
  exact E_alg (t - p) (q - f p) (f t - f p) (deriv f p) (deriv f t) B Lf he
    (le_trans (abs_nonneg _) (hB 0)) (Lf_nonneg hL) (lip_of_deriv f hfd B hB t p) (hB p)
    (tay_t f hfd Lf hL p t) (tay_p f hfd Lf hL p t)

include hfd hB hL in
lemma kA_mul (p q t : ℝ) (hne : q - f p ≠ 0 ∨ t - p ≠ 0) :
    |t - p| * |kA f p q t| ≤ (2 + 2 * B ^ 2) + Lf * |t - p| := by
  rw [kA_eq]
  exact mul_alg _ _ _ _ B Lf hne (Lf_nonneg hL) (lip_of_deriv f hfd B hB t p) (tay_t f hfd Lf hL p t)

include hfd hL in
/-- On `Γ` the angle kernel is bounded. -/
lemma kA_on (p t : ℝ) : |kA f p (f p) t| ≤ Lf := by
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  rcases eq_or_ne t p with h | h
  · subst h; simp [kA, gg, hLf]
  have hu : 0 < (t - p) ^ 2 := by have := sub_ne_zero.2 h; positivity
  have hg : (t - p) ^ 2 ≤ gg f p (f p) t := by unfold gg; nlinarith [sq_nonneg (f p - f t)]
  have hg0 : 0 < gg f p (f p) t := lt_of_lt_of_le hu hg
  rw [kA, abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
  have := tay_t f hfd Lf hL p t
  rw [show -(p - t) * deriv f t + (f p - f t) = (t - p) * deriv f t - (f t - f p) by ring]
  exact le_trans this (mul_le_mul_of_nonneg_left hg hLf)

end

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma fl_alg (u e m : ℝ) (he : e ≠ 0) :
    (1 / (1 + ((((1 + m ^ 2) * u - e * m) / e)) ^ 2)) * ((1 + m ^ 2) / e) =
      e / (u ^ 2 + (e - m * u) ^ 2) := by
  have hD : 0 < u ^ 2 + (e - m * u) ^ 2 := by
    have := sq_pos_of_ne_zero he
    by_cases hu : u = 0
    · subst hu; simpa using this
    · have := sq_pos_of_ne_zero hu; positivity
  have key : e ^ 2 + ((1 + m ^ 2) * u - e * m) ^ 2 = (1 + m ^ 2) * (u ^ 2 + (e - m * u) ^ 2) := by ring
  have hA : (0:ℝ) < 1 + m ^ 2 := by positivity
  have hy : 1 + (((1 + m ^ 2) * u - e * m) / e) ^ 2 =
      ((1 + m ^ 2) * (u ^ 2 + (e - m * u) ^ 2)) / e ^ 2 := by
    rw [← key]; field_simp
  rw [hy]; field_simp

lemma fl_int (f : ℝ → ℝ) (p q a b : ℝ) (he : q - f p ≠ 0) :
    ∫ t in a..b, fl f p q t =
      Real.arctan (((1 + deriv f p ^ 2) * (b - p) - (q - f p) * deriv f p) / (q - f p)) -
      Real.arctan (((1 + deriv f p ^ 2) * (a - p) - (q - f p) * deriv f p) / (q - f p)) := by
  set e := q - f p
  set m := deriv f p
  have hder : ∀ t, HasDerivAt (fun t => Real.arctan (((1 + m ^ 2) * (t - p) - e * m) / e))
      (fl f p q t) t := fun t => by
    have h1 : HasDerivAt (fun t => ((1 + m ^ 2) * (t - p) - e * m) / e) ((1 + m ^ 2) / e) t := by
      have := (((hasDerivAt_id t).sub_const p).const_mul (1 + m ^ 2)).sub_const (e * m)
      have := this.div_const e
      simpa using this
    have h2 := (Real.hasDerivAt_arctan _).comp t h1
    have e2 : fl f p q t = 1 / (1 + (((1 + m ^ 2) * (t - p) - e * m) / e) ^ 2) * ((1 + m ^ 2) / e) := by
      rw [fl_alg (t - p) e m he]; rfl
    rw [e2]; exact h2
  have hc : Continuous (fl f p q) := by
    have hD : Continuous fun t : ℝ => (t - p) ^ 2 + (e - m * (t - p)) ^ 2 := by fun_prop
    refine (continuous_const.div hD fun t => ?_ : Continuous fun t => e / ((t - p) ^ 2 + (e - m * (t - p)) ^ 2))
    have := sq_pos_of_ne_zero he
    by_cases hu : t - p = 0
    · rw [hu]; simp only [mul_zero, sub_zero]; positivity
    · have := sq_pos_of_ne_zero hu; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hc.intervalIntegrable _ _)]

lemma e_tendsto_pos (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    Tendsto (fun x : R2 => x 1 - f (x 0)) (𝓝[Dplus f] (gpt f s)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun x : R2 => x 1 - f (x 0) := by
      have h0 : Continuous fun x : R2 => x 0 := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
      have h1 : Continuous fun x : R2 => x 1 := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
      exact h1.sub (hf.comp h0)
    have := (hc.tendsto (gpt f s)).mono_left (nhdsWithin_le_nhds (s := Dplus f))
    rwa [gpt0, gpt1, sub_self] at this
  · filter_upwards [self_mem_nhdsWithin] with x hx
    show 0 < x 1 - f (x 0); have : f (x 0) < x 1 := hx; linarith

lemma e_tendsto_neg (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    Tendsto (fun x : R2 => x 1 - f (x 0)) (𝓝[Dminus f] (gpt f s)) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun x : R2 => x 1 - f (x 0) := by
      have h0 : Continuous fun x : R2 => x 0 := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
      have h1 : Continuous fun x : R2 => x 1 := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
      exact h1.sub (hf.comp h0)
    have := (hc.tendsto (gpt f s)).mono_left (nhdsWithin_le_nhds (s := Dminus f))
    rwa [gpt0, gpt1, sub_self] at this
  · filter_upwards [self_mem_nhdsWithin] with x hx
    show x 1 - f (x 0) < 0; have : x 1 < f (x 0) := hx; linarith

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma c0 : Continuous fun x : R2 => x 0 := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
lemma c1 : Continuous fun x : R2 => x 1 := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)

/-- numerator of the arctan argument -/
lemma num_tendsto (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (s b : ℝ)
    (l : Filter R2) (hl : l ≤ 𝓝 (gpt f s)) :
    Tendsto (fun x : R2 => (1 + deriv f (x 0) ^ 2) * (b - x 0) - (x 1 - f (x 0)) * deriv f (x 0)) l
      (𝓝 ((1 + deriv f s ^ 2) * (b - s))) := by
  have hc : Continuous fun x : R2 => (1 + deriv f (x 0) ^ 2) * (b - x 0) - (x 1 - f (x 0)) * deriv f (x 0) := by
    have h0 := c0; have h1 := c1
    exact ((continuous_const.add ((hfc.comp h0).pow 2)).mul (continuous_const.sub h0)).sub
      ((h1.sub (hf.comp h0)).mul (hfc.comp h0))
  have := (hc.tendsto (gpt f s)).mono_left hl
  simpa [gpt0, gpt1] using this

lemma fl_lim (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (s T : ℝ) (hT : |s| < T)
    (l : Filter R2) (hl : l ≤ 𝓝 (gpt f s)) (σ : ℝ)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0))
    (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun x : R2 => ∫ t in (-T)..T, fl f (x 0) (x 1) t) l (𝓝 (σ * Real.pi)) := by
  have hev : ∀ᶠ x in l, x 1 - f (x 0) ≠ 0 := by
    rcases hσ with h | h
    · rw [if_pos h] at he
      exact (he.eventually self_mem_nhdsWithin).mono fun x hx => (ne_of_gt hx)
    · rw [if_neg (by rw [h]; norm_num)] at he
      exact (he.eventually self_mem_nhdsWithin).mono fun x hx => (ne_of_lt hx)
  have hA : 0 < 1 + deriv f s ^ 2 := by positivity
  have hs1 : 0 < T - s := by linarith [le_abs_self s]
  have hs2 : -T - s < 0 := by linarith [neg_abs_le s]
  have hU := num_tendsto f hf hfc s T l hl
  have hL := num_tendsto f hf hfc s (-T) l hl
  have key : ∀ᶠ x in l, ∫ t in (-T)..T, fl f (x 0) (x 1) t =
      Real.arctan (((1 + deriv f (x 0) ^ 2) * (T - x 0) - (x 1 - f (x 0)) * deriv f (x 0)) *
        (x 1 - f (x 0))⁻¹) -
      Real.arctan (((1 + deriv f (x 0) ^ 2) * (-T - x 0) - (x 1 - f (x 0)) * deriv f (x 0)) *
        (x 1 - f (x 0))⁻¹) := by
    filter_upwards [hev] with x hx
    rw [fl_int f (x 0) (x 1) (-T) T hx, div_eq_mul_inv, div_eq_mul_inv]
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have atop := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have abot := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  rcases hσ with h | h
  · rw [if_pos h] at he
    have hi := tendsto_inv_nhdsGT_zero.comp he
    have h1 := atop.comp ((hU.pos_mul_atTop (mul_pos hA hs1) hi))
    have h2 := abot.comp ((hL.neg_mul_atTop (mul_neg_of_pos_of_neg hA hs2) hi))
    have := h1.sub h2
    rw [h, one_mul, show Real.pi = Real.pi / 2 - -(Real.pi / 2) by ring]
    exact this
  · rw [if_neg (by rw [h]; norm_num)] at he
    have hi := tendsto_inv_nhdsLT_zero.comp he
    have h1 := abot.comp ((hU.pos_mul_atBot (mul_pos hA hs1) hi))
    have h2 := atop.comp ((hL.neg_mul_atBot (mul_neg_of_pos_of_neg hA hs2) hi))
    have := h1.sub h2
    rw [h, show -1 * Real.pi = -(Real.pi / 2) - Real.pi / 2 by ring]
    exact this

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma gg_pos_of_e (f : ℝ → ℝ) (p q t : ℝ) (he : q - f p ≠ 0) : 0 < gg f p q t := by
  unfold gg
  by_cases h : p - t = 0
  · have : t = p := by linarith
    subst this; have := sq_pos_of_ne_zero he; simpa using this
  · have := sq_pos_of_ne_zero h; positivity

lemma gg_pos_on (f : ℝ → ℝ) (s t : ℝ) (h : t ≠ s) : 0 < gg f s (f s) t := by
  unfold gg; have := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm h)); positivity

lemma kA_cont (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (p q : ℝ)
    (hg : ∀ t, 0 < gg f p q t) : Continuous (kA f p q) := by
  unfold kA
  exact (by fun_prop : Continuous fun t => -(p - t) * deriv f t + (q - f t)).div
    (gg_cont f p q hf) fun t => (hg t).ne'

lemma kA_contAt (f : ℝ → ℝ) (hf : Continuous f) (s t : ℝ) (ht : t ≠ s) :
    ContinuousAt (fun x : R2 => kA f (x 0) (x 1) t) (gpt f s) := by
  have h0 := c0; have h1 := c1
  unfold kA gg
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  have := gg_pos_on f s t ht; unfold gg at this; rw [gpt0, gpt1]; exact this.ne'

lemma fl_contAt (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (s t : ℝ) (ht : t ≠ s) :
    ContinuousAt (fun x : R2 => fl f (x 0) (x 1) t) (gpt f s) := by
  have h0 := c0; have h1 := c1
  unfold fl
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  rw [gpt0, gpt1, sub_self]
  have := sq_pos_of_ne_zero (sub_ne_zero.2 ht); positivity

lemma fl_on (f : ℝ → ℝ) (s t : ℝ) : fl f s (f s) t = 0 := by simp [fl]

lemma kA_on_ii (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (Lf : ℝ)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (hfc : Continuous (deriv f))
    (φ : ℝ → ℂ) (hφc : Continuous φ) (s a b : ℝ) :
    IntervalIntegrable (fun t => φ t * ((kA f s (f s) t : ℝ) : ℂ)) volume a b := by
  have hf0 := hfd.continuous
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hφc.continuousOn
  have hm : AEStronglyMeasurable (fun t => φ t * ((kA f s (f s) t : ℝ) : ℂ)) volume := by
    refine aesm_of_contAt_ne _ s fun t ht => hφc.continuousAt.mul ?_
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    unfold kA
    exact ContinuousAt.div (by fun_prop) (gg_cont f s (f s) hf0).continuousAt
      (gg_pos_on f s t ht).ne'
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := M * Lf) ?_ hm ?_
  · rw [uIoc]; exact measure_Ioc_lt_top.ne
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hM t (uIoc_subset_uIcc ht)) (kA_on f hfd Lf hL s t) (abs_nonneg _)
      (le_trans (norm_nonneg _) (hM t (uIoc_subset_uIcc ht)))

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma fl_cont (f : ℝ → ℝ) (p q : ℝ) (he : q - f p ≠ 0) : Continuous (fl f p q) := by
  have hD : Continuous fun t : ℝ => (t - p) ^ 2 + ((q - f p) - deriv f p * (t - p)) ^ 2 := by fun_prop
  refine (continuous_const.div hD fun t => ?_ :
    Continuous fun t => (q - f p) / ((t - p) ^ 2 + ((q - f p) - deriv f p * (t - p)) ^ 2))
  have := sq_pos_of_ne_zero he
  by_cases hu : t - p = 0
  · rw [hu]; simp only [mul_zero, sub_zero]; positivity
  · have := sq_pos_of_ne_zero hu; positivity

lemma ev_ne (f : ℝ → ℝ) (l : Filter R2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) :
    ∀ᶠ x in l, x 1 - f (x 0) ≠ 0 := by
  rcases hσ with h | h
  · rw [if_pos h] at he
    exact (he.eventually self_mem_nhdsWithin).mono fun x hx => (ne_of_gt hx)
  · rw [if_neg (by rw [h]; norm_num)] at he
    exact (he.eventually self_mem_nhdsWithin).mono fun x hx => (ne_of_lt hx)

set_option maxHeartbeats 1000000 in
theorem AW_lim (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (φ : ℝ → ℂ) (hφc : Continuous φ) (Lφ : ℝ) (hLφ : 0 ≤ Lφ)
    (hφL : ∀ s t, ‖φ s - φ t‖ ≤ Lφ * |s - t|) (s T : ℝ) (hT : |s| + 1 < T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) :
    Tendsto (fun x : R2 => ∫ t in (-T)..T, φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ)) l
      (𝓝 ((∫ t in (-T)..T, φ t * ((kA f s (f s) t : ℝ) : ℂ)) + ((σ * Real.pi : ℝ) : ℂ) * φ s)) := by
  have hf := hfd.continuous
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  have hev := ev_ne f l σ hσ he
  have hnear : ∀ᶠ x in l, |x 0 - s| < 1 := by
    have := ((c0.tendsto (gpt f s)).mono_left hl).eventually (Metric.ball_mem_nhds (gpt f s 0) one_pos)
    filter_upwards [this] with x hx
    rw [Real.dist_eq, gpt0] at hx; exact hx
  have hx0 : Tendsto (fun x : R2 => x 0) l (𝓝 s) := by
    have := (c0.tendsto (gpt f s)).mono_left hl; rwa [gpt0] at this
  -- pieces
  set P1 : R2 → ℂ := fun x => ∫ t in (-T)..T, (φ t - φ (x 0)) * ((kA f (x 0) (x 1) t : ℝ) : ℂ)
  set P2 : R2 → ℂ := fun x => ∫ t in (-T)..T, ((kA f (x 0) (x 1) t - fl f (x 0) (x 1) t : ℝ) : ℂ)
  set P3 : R2 → ℂ := fun x => ((∫ t in (-T)..T, fl f (x 0) (x 1) t : ℝ) : ℂ)
  have hdec : ∀ᶠ x in l, ∫ t in (-T)..T, φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ) =
      P1 x + φ (x 0) * (P2 x + P3 x) := by
    filter_upwards [hev] with x hx
    have hkc := kA_cont f hf hfc (x 0) (x 1) fun t => gg_pos_of_e f _ _ t hx
    have hfl := fl_cont f (x 0) (x 1) hx
    have ck : Continuous fun t => ((kA f (x 0) (x 1) t : ℝ) : ℂ) := Complex.continuous_ofReal.comp hkc
    have cf : Continuous fun t => ((fl f (x 0) (x 1) t : ℝ) : ℂ) := Complex.continuous_ofReal.comp hfl
    have i1 : IntervalIntegrable (fun t => (φ t - φ (x 0)) * ((kA f (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T :=
      ((hφc.sub continuous_const).mul ck).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => ((kA f (x 0) (x 1) t - fl f (x 0) (x 1) t : ℝ) : ℂ))
        volume (-T) T := (Complex.continuous_ofReal.comp (hkc.sub hfl)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => ((fl f (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T :=
      cf.intervalIntegrable _ _
    simp only [P1, P2, P3]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_add i2 i3,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1
        ((i2.add i3).const_mul _)]
    congr 1; ext t; push_cast; ring
  -- limits
  have L1 : Tendsto P1 l (𝓝 (∫ t in (-T)..T, (φ t - φ s) * ((kA f s (f s) t : ℝ) : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Lφ * ((2 + 2 * B ^ 2) + Lf * (2 * T + 1))) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with x hx
      have hkc := kA_cont f hf hfc (x 0) (x 1) fun t => gg_pos_of_e f _ _ t hx
      exact (((hφc.sub continuous_const).mul (Complex.continuous_ofReal.comp hkc)).aestronglyMeasurable)
    · filter_upwards [hev, hnear] with x hx hxn
      refine Eventually.of_forall fun t ht => ?_
      have htT : |t| ≤ T := by
        rw [uIoc_of_le (by linarith [abs_nonneg s])] at ht; exact abs_le.2 ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hφL t (x 0)
      have h2 := kA_mul f hfd B Lf hB hL (x 0) (x 1) t (Or.inl hx)
      have h3 : |t - x 0| ≤ 2 * T + 1 := by
        have := abs_sub t (x 0); have := abs_sub_abs_le_abs_sub (x 0) s; linarith [abs_nonneg s]
      calc ‖φ t - φ (x 0)‖ * |kA f (x 0) (x 1) t| ≤ Lφ * |t - x 0| * |kA f (x 0) (x 1) t| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = Lφ * (|t - x 0| * |kA f (x 0) (x 1) t|) := by ring
        _ ≤ Lφ * ((2 + 2 * B ^ 2) + Lf * |t - x 0|) := mul_le_mul_of_nonneg_left h2 hLφ
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hLφ
    · filter_upwards [ae_ne0.mono fun u hu => (show u + s ≠ s by intro h; apply hu; linarith),
        (ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ s)] with t _ ht _
      have hc : ContinuousAt (fun x : R2 => (φ t - φ (x 0)) * ((kA f (x 0) (x 1) t : ℝ) : ℂ))
          (gpt f s) :=
        (continuousAt_const.sub (hφc.comp c0).continuousAt).mul
          (Complex.continuous_ofReal.continuousAt.comp (kA_contAt f hf s t ht))
      have := hc.tendsto.mono_left hl
      simpa only [gpt0, gpt1] using this
  have L2 : Tendsto P2 l (𝓝 (∫ t in (-T)..T, ((kA f s (f s) t : ℝ) : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Lf + (2 + 2 * B ^ 2) ^ 2 * Lf * (2 + 2 * B)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with x hx
      have hkc := kA_cont f hf hfc (x 0) (x 1) fun t => gg_pos_of_e f _ _ t hx
      exact (Complex.continuous_ofReal.comp (hkc.sub (fl_cont f _ _ hx))).aestronglyMeasurable
    · filter_upwards [hev] with x hx
      refine Eventually.of_forall fun t _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact E_bound f hfd B Lf hB hL (x 0) (x 1) t hx
    · filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ s)] with t ht _
      have hc : ContinuousAt (fun x : R2 => ((kA f (x 0) (x 1) t - fl f (x 0) (x 1) t : ℝ) : ℂ))
          (gpt f s) :=
        Complex.continuous_ofReal.continuousAt.comp
          ((kA_contAt f hf s t ht).sub (fl_contAt f hf hfc s t ht))
      have := hc.tendsto.mono_left hl
      simpa only [gpt0, gpt1, fl_on, sub_zero] using this
  have L3 : Tendsto P3 l (𝓝 ((σ * Real.pi : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (fl_lim f hf hfc s T (by linarith) l hl σ he hσ)
  have L4 : Tendsto (fun x : R2 => φ (x 0)) l (𝓝 (φ s)) := (hφc.tendsto s).comp hx0
  have hall := L1.add (L4.mul (L2.add L3))
  refine (hall.congr' (EventuallyEq.symm hdec)).trans_eq ?_
  -- algebra of the limit
  have iA := kA_on_ii f hfd Lf hL hfc φ hφc s (-T) T
  have iB := kA_on_ii f hfd Lf hL hfc (fun _ => (1 : ℂ)) continuous_const s (-T) T
  simp only [one_mul] at iB
  have : ∫ t in (-T)..T, (φ t - φ s) * ((kA f s (f s) t : ℝ) : ℂ) =
      (∫ t in (-T)..T, φ t * ((kA f s (f s) t : ℝ) : ℂ)) -
        φ s * ∫ t in (-T)..T, ((kA f s (f s) t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub iA (iB.const_mul _)]
    congr 1; ext t; ring
  rw [this]; ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma Pimp_congr (k σ : ℝ) (z z' : R2) (h1 : ‖z‖ = ‖z'‖) (h2 : z 1 = z' 1) :
    Pimp k σ z = Pimp k σ z' := by unfold Pimp; rw [h1, h2]

lemma nrm_refl (a : ℝ) (x y : R2) : ‖x - refl a y‖ = ‖y - refl a x‖ := by
  have h : ‖x - refl a y‖ ^ 2 = ‖y - refl a x‖ ^ 2 := by
    rw [nsq, nsq]; simp [RoughSurfaceScattering.refl, pt]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma Gimp_symm (k a : ℝ) (x y : R2) : Gimp k a 1 x y = Gimp k a 1 y x := by
  have h1 : Phi k x y = Phi k y x := by unfold Phi; rw [norm_sub_rev]
  have h2 : Phi k x (refl a y) = Phi k y (refl a x) := by unfold Phi; rw [nrm_refl]
  have h3 : Pimp k 1 (x - refl a y) = Pimp k 1 (y - refl a x) :=
    Pimp_congr k 1 _ _ (nrm_refl a x y) (by simp [RoughSurfaceScattering.refl, pt]; ring)
  simp only [Gimp]; rw [h1, h2, h3]

lemma Phi0_symm (x y : R2) : Phi 0 x y = Phi 0 y x := by unfold Phi; rw [norm_sub_rev]

lemma fy_eq (k a : ℝ) (x y0 : R2) :
    fderiv ℝ (fun y => Gimp k a 1 x y) y0 = fderiv ℝ (fun z => Gimp k a 1 z x) y0 := by
  congr 1; funext y; exact Gimp_symm k a x y

lemma fy0_eq (x y0 : R2) :
    fderiv ℝ (fun y => Phi 0 x y) y0 = fderiv ℝ (fun z => Phi 0 z x) y0 := by
  congr 1; funext y; exact Phi0_symm x y

lemma normalUp0 (f : ℝ → ℝ) (t : ℝ) : normalUp f t 0 = -((arcDen f t)⁻¹ * deriv f t) := by
  simp [normalUp, normal, pt]
lemma normalUp1 (f : ℝ → ℝ) (t : ℝ) : normalUp f t 1 = (arcDen f t)⁻¹ := by
  simp [normalUp, normal, pt]

lemma arcDen_pos (f : ℝ → ℝ) (t : ℝ) : 0 < arcDen f t := by
  unfold arcDen; exact Real.sqrt_pos.2 (by positivity)

/-- The Laplace double-layer kernel times the arc density is the angle kernel. -/
lemma lap_kA (f : ℝ → ℝ) (x : R2) (t : ℝ) (hx : x ≠ gpt f t) :
    fderiv ℝ (fun y => Phi 0 x y) (gpt f t) (normalUp f t) * (arcDen f t : ℂ) =
      ((1 / (2 * Real.pi) * kA f (x 0) (x 1) t : ℝ) : ℂ) := by
  rw [fy0_eq, fderiv_phi0 _ _ (Ne.symm hx), L0'_apply, normalUp0, normalUp1]
  have hg : ‖gpt f t - x‖ ^ 2 = gg f (x 0) (x 1) t := by rw [norm_sub_rev, gg_eq]
  rw [hg]
  have hρ := (arcDen_pos f t).ne'
  simp only [PiLp.sub_apply, gpt0, gpt1]
  unfold kA
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

/-- Continuity of the `x`-gradient of `Gimp` off the diagonal. -/
lemma Dx_contAt (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y) (hw : 0 < (x - refl a y) 1) :
    ContinuousAt (fun p : R2 × R2 => fderiv ℝ (fun z => Gimp k a 1 z p.2) p.1) (x, y) := by
  have o1 : IsOpen {p : R2 × R2 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have o2 : IsOpen {p : R2 × R2 | 0 < (p.1 - refl a p.2) 1} :=
    isOpen_lt continuous_const ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_fst.sub ((refl_cont a).comp continuous_snd))))
  have hev : ∀ᶠ p in 𝓝 (x, y), fderiv ℝ (fun z => Gimp k a 1 z p.2) p.1 =
      fderiv ℝ (PhiZ k) (p.1 - p.2) + fderiv ℝ (QQ k) (p.1 - refl a p.2) := by
    filter_upwards [o1.mem_nhds hxy, o2.mem_nhds hw] with p h1 h2
    have h2' : 0 < (p.1 - refl a p.2) 1 := h2
    have hPZ : HasFDerivAt (PhiZ k) (fderiv ℝ (PhiZ k) (p.1 - p.2)) (p.1 - p.2) :=
      ((contDiffAt_PhiZ k _ (sub_ne_zero.2 h1)).differentiableAt (by norm_num)).hasFDerivAt
    have hQ : HasFDerivAt (QQ k) (fderiv ℝ (QQ k) (p.1 - refl a p.2)) (p.1 - refl a p.2) :=
      ((QQ_cd k hk _ h2').differentiableAt (by norm_num)).hasFDerivAt
    have hPZ' := hPZ.comp p.1 ((hasFDerivAt_id p.1).sub_const p.2)
    have hQ' := hQ.comp p.1 ((hasFDerivAt_id p.1).sub_const (refl a p.2))
    simp only [ContinuousLinearMap.comp_id] at hPZ' hQ'
    refine ((hPZ'.add hQ').congr_of_eventuallyEq ?_).fderiv
    have hev2 := Gimp_ev k hk a p.1 p.2 h1 h2'
    have : Tendsto (fun z : R2 => (z, p.2)) (𝓝 p.1) (𝓝 (p.1, p.2)) :=
      (continuous_id.prodMk continuous_const).tendsto p.1
    filter_upwards [this.eventually hev2] with z hz
    exact hz
  refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
  have c1 : ContinuousAt (fun p : R2 × R2 => fderiv ℝ (PhiZ k) (p.1 - p.2)) (x, y) := by
    have h := ((contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)).fderiv_right (m := 1)
      (by norm_num)).continuousAt
    exact ContinuousAt.comp (g := fderiv ℝ (PhiZ k)) (f := fun p : R2 × R2 => p.1 - p.2) h
      (continuous_fst.sub continuous_snd).continuousAt
  have c2 : ContinuousAt (fun p : R2 × R2 => fderiv ℝ (QQ k) (p.1 - refl a p.2)) (x, y) := by
    have h := ((QQ_cd k hk _ hw).fderiv_right (m := 1) (by norm_num)).continuousAt
    exact ContinuousAt.comp (g := fderiv ℝ (QQ k)) (f := fun p : R2 × R2 => p.1 - refl a p.2) h
      (continuous_fst.sub ((refl_cont a).comp continuous_snd)).continuousAt
  exact c1.add c2

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- double-layer kernel -/
noncomputable def K1 (f : ℝ → ℝ) (k a : ℝ) (x : R2) (t : ℝ) : ℂ :=
  fderiv ℝ (fun y => Gimp k a 1 x y) (gpt f t) (normalUp f t)

lemma K1_contAt (f : ℝ → ℝ) (hf : Continuous f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : ∀ t, a < f t)
    (s t : ℝ) (ht : t ≠ s) : ContinuousAt (fun x : R2 => K1 f k a x t) (gpt f s) := by
  unfold K1
  simp_rw [fy_eq]
  have hne : gpt f t ≠ gpt f s := gpt_ne f _ _ (by rw [gpt0]; exact Ne.symm ht)
  have hw : 0 < (gpt f t - refl a (gpt f s)) 1 := by rw [refl_gpt1, gpt1]; linarith [ha s, ha t]
  have h := Dx_contAt k hk a _ _ hne hw
  have hin : Continuous fun x : R2 => (gpt f t, x) := continuous_const.prodMk continuous_id
  have h2 := ContinuousAt.comp_of_eq h hin.continuousAt rfl
  exact h2.clm_apply continuousAt_const

lemma normalUp_cont (f : ℝ → ℝ) (hfc : Continuous (deriv f)) : Continuous (normalUp f) := by
  have hA := arcDen_cont f hfc
  have hinv : Continuous fun t => (arcDen f t)⁻¹ := hA.inv₀ (fun t => (arcDen_pos f t).ne')
  unfold normalUp normal pt; fun_prop

lemma K1_contAt' (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (k : ℝ) (hk : 0 < k) (a : ℝ) (x : R2)
    (hx : a < x 1) (ha : ∀ t, a < f t) (t : ℝ) (ht : t ≠ x 0) :
    ContinuousAt (fun t => K1 f k a x t) t := by
  unfold K1
  simp_rw [fy_eq]
  have hne : gpt f t ≠ x := Ne.symm (gpt_ne f x t ht)
  have hw : 0 < (gpt f t - refl a x) 1 := by
    have : (gpt f t - refl a x) 1 = f t + x 1 - 2 * a := by simp [RoughSurfaceScattering.refl, pt, gpt]; ring
    rw [this]; linarith [ha t]
  have h := Dx_contAt k hk a _ _ hne hw
  have hin : Continuous fun t : ℝ => (gpt f t, x) := (gpt_cont f hf).prodMk continuous_const
  have h2 := ContinuousAt.comp_of_eq h hin.continuousAt rfl
  have hn := normalUp_cont f hfc
  exact h2.clm_apply hn.continuousAt

/-- Laplace part of the double-layer kernel. -/
noncomputable def Lp1 (f : ℝ → ℝ) (x : R2) (t : ℝ) : ℂ :=
  fderiv ℝ (fun y => Phi 0 x y) (gpt f t) (normalUp f t)

lemma decay_shift (x0 s t : ℝ) (h : |x0 - s| < 1) :
    (1 + |x0 - t|) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
  have h1 : (1 + |s - t|) / 2 ≤ 1 + |x0 - t| := by
    have := abs_sub_le s x0 t; rw [abs_sub_comm s x0] at this; linarith [abs_nonneg (x0 - t)]
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
  refine le_trans h2 (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num)]
  field_simp

lemma K1_local (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : a < finf f)
    (s T : ℝ) (hT : |s| + 2 ≤ T) :
    ∃ r > 0, ∃ CH Cd : ℝ, 0 ≤ CH ∧ 0 ≤ Cd ∧ ∀ x : R2, dist x (gpt f s) < r →
      a < x 1 ∧ |x 0 - s| < 1 ∧
      (∀ t, |t| ≤ T → x ≠ gpt f t → ‖K1 f k a x t - Lp1 f x t‖ ≤ CH) ∧
      (∀ t, T < |t| → ‖K1 f k a x t‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hfm : ∀ t, finf f ≤ f t := finf_le f Bf hBf
  set δ := finf f - a
  have hδ : 0 < δ := by simp only [δ]; linarith
  set r := min 1 (δ / 2)
  have hr : 0 < r := lt_min one_pos (by linarith)
  set Z := 2 * T + 4 + 4 * Bf + 2 * |a|
  have hZ : 0 ≤ Z := by have := abs_nonneg s; have := abs_nonneg a; simp only [Z]; linarith
  obtain ⟨CH, hCH⟩ := H_bound k hk a δ Z hδ hZ
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (Bf + 1) 1 one_pos
  refine ⟨r, hr, max CH 0, max Cd 0 * 2 ^ (3 / 2 : ℝ), le_max_right _ _, by positivity, ?_⟩
  intro x hx
  have hxs : ‖x - gpt f s‖ < r := by rwa [← dist_eq_norm]
  have hx0 : |x 0 - s| < 1 := by
    have := (comp_le (x - gpt f s)).1; simp only [PiLp.sub_apply, gpt0] at this
    linarith [min_le_left 1 (δ / 2)]
  have hx1 : |x 1 - f s| < r := by
    have := (comp_le (x - gpt f s)).2; simp only [PiLp.sub_apply, gpt1] at this; linarith
  have hr2 : r ≤ δ / 2 := min_le_right _ _
  have hr1 : r ≤ 1 := min_le_left _ _
  have hxa : a < x 1 := by linarith [(abs_le.1 hx1.le).1, hfm s]
  have hxB : x 1 ≤ Bf + 1 := by linarith [(abs_le.1 hx1.le).2, (abs_le.1 (hBf s)).2]
  have hx1a : |x 1| ≤ Bf + 1 := by
    have := abs_sub_abs_le_abs_sub (x 1) (f s); linarith [hBf s]
  refine ⟨hxa, hx0, ?_, ?_⟩
  · intro t htT hne
    have hs1 : |x 0| ≤ |s| + 1 := by have := abs_sub_abs_le_abs_sub (x 0) s; linarith
    have hft := hBf t
    have n1 : ‖gpt f t - x‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      simp only [PiLp.sub_apply, gpt0, gpt1]
      have := abs_sub t (x 0); have := abs_sub (f t) (x 1)
      simp only [Z]; linarith [abs_nonneg a]
    have n2 : ‖gpt f t - refl a x‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      simp only [PiLp.sub_apply, gpt0, gpt1, RoughSurfaceScattering.refl, pt, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have := abs_sub t (x 0)
      have h3 : |f t - (2 * a - x 1)| ≤ |f t| + 2 * |a| + |x 1| := by
        have := abs_sub (f t) (2 * a - x 1); have := abs_sub (2 * a) (x 1)
        rw [abs_mul, abs_two] at this; linarith
      simp only [Z]; linarith
    have n3 : δ ≤ (gpt f t - refl a x) 1 := by
      have : (gpt f t - refl a x) 1 = f t + x 1 - 2 * a := by
        simp [RoughSurfaceScattering.refl, pt, gpt]; ring
      rw [this]; simp only [δ]; linarith [hfm t, (abs_le.1 hx1.le).1, hfm s]
    have hb := hCH (gpt f t) x (Ne.symm hne) n1 n2 n3
    unfold K1 Lp1
    rw [fy_eq, fy0_eq, ← ContinuousLinearMap.sub_apply]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    rw [normalUp_norm, mul_one]; exact le_trans hb (le_max_left _ _)
  · intro t ht
    have hfar : 1 ≤ ‖x - gpt f t‖ := by
      refine le_trans ?_ (comp_le (x - gpt f t)).1
      simp only [PiLp.sub_apply, gpt0]
      have := abs_sub_abs_le_abs_sub t (x 0)
      have := abs_sub_abs_le_abs_sub (x 0) s
      rw [abs_sub_comm]; linarith
    have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfm t]
    have hy2 : gpt f t 1 ≤ Bf + 1 := by rw [gpt1]; linarith [(abs_le.1 (hBf t)).2]
    have hC := (hCd x (gpt f t) hxa hxB hy1 hy2 hfar (normalUp f t)
      (by rw [normalUp_norm])).2.2.2.1
    rw [gpt0] at hC
    unfold K1
    have hw0 : 0 ≤ (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc _ ≤ max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) :=
          le_trans hC (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
      _ ≤ max Cd 0 * (2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (decay_shift _ _ _ hx0) (le_max_right _ _)
      _ = _ := by ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- regular part of the double-layer integrand -/
noncomputable def Gd (f : ℝ → ℝ) (k a T : ℝ) (φ : ℝ → ℂ) (x : R2) (t : ℝ) : ℂ :=
  K1 f k a x t * φ t * (arcDen f t : ℂ) -
    (Icc (-T) T).indicator (fun t => ((1 / (2 * Real.pi) : ℝ) : ℂ) * (φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ))) t

lemma kA_contAt_t (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (x : R2) (t : ℝ)
    (ht : t ≠ x 0) : ContinuousAt (fun t => kA f (x 0) (x 1) t) t := by
  unfold kA
  refine ContinuousAt.div (by fun_prop) (gg_cont f _ _ hf).continuousAt ?_
  unfold gg; have := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm ht)); positivity

lemma Gd_aesm (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (k : ℝ) (hk : 0 < k)
    (a T : ℝ) (ha : ∀ t, a < f t) (φ : ℝ → ℂ) (hφc : Continuous φ) (x : R2) (hx : a < x 1) :
    AEStronglyMeasurable (Gd f k a T φ x) volume := by
  have hA := arcDen_cont f hfc
  have h1 : AEStronglyMeasurable (fun t => K1 f k a x t * φ t * (arcDen f t : ℂ)) volume :=
    aesm_of_contAt_ne _ (x 0) fun t ht =>
      ((K1_contAt' f hf hfc k hk a x hx ha t ht).mul hφc.continuousAt).mul
        (Complex.continuous_ofReal.comp hA).continuousAt
  have h2 : AEStronglyMeasurable (fun t => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ))) volume :=
    aesm_of_contAt_ne _ (x 0) fun t ht => continuousAt_const.mul (hφc.continuousAt.mul
      (Complex.continuous_ofReal.continuousAt.comp (kA_contAt_t f hf hfc x t ht)))
  exact h1.sub (h2.indicator measurableSet_Icc)

lemma Gd_eq_in (f : ℝ → ℝ) (k a T : ℝ) (φ : ℝ → ℂ) (x : R2) (t : ℝ) (ht : t ∈ Icc (-T) T)
    (hne : x ≠ gpt f t) :
    Gd f k a T φ x t = φ t * (arcDen f t : ℂ) * (K1 f k a x t - Lp1 f x t) := by
  unfold Gd
  rw [indicator_of_mem ht]
  have h := lap_kA f x t hne
  unfold Lp1
  have e : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ)) =
      φ t * (fderiv ℝ (fun y => Phi 0 x y) (gpt f t) (normalUp f t) * (arcDen f t : ℂ)) := by
    rw [h]; push_cast; ring
  rw [e]; ring

lemma Gd_eq_out (f : ℝ → ℝ) (k a T : ℝ) (φ : ℝ → ℂ) (x : R2) (t : ℝ) (ht : t ∉ Icc (-T) T) :
    Gd f k a T φ x t = K1 f k a x t * φ t * (arcDen f t : ℂ) := by
  unfold Gd; rw [indicator_of_notMem ht, sub_zero]

/-- dominating function -/
noncomputable def domD (s T CH Cd : ℝ) (t : ℝ) : ℝ :=
  (Icc (-T) T).indicator (fun _ => CH) t + Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ))

lemma domD_int (s T CH Cd : ℝ) : Integrable (domD s T CH Cd) := by
  have h1 : Integrable fun t : ℝ => (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left s
    simpa [Real.norm_eq_abs, Function.comp_def] using h2
  exact ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).add (h1.const_mul Cd)

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- local package for the double layer near `γ s` -/
lemma dl_local (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : a < finf f)
    (φ : ℝ → ℂ) (hφc : Continuous φ) (Mφ : ℝ) (hMφ : ∀ t, ‖φ t‖ ≤ Mφ) (s T : ℝ) (hT : |s| + 2 ≤ T) :
    ∃ r > 0, ∃ CH Cd : ℝ, ∀ x : R2, dist x (gpt f s) < r →
      AEStronglyMeasurable (Gd f k a T φ x) volume ∧
      (∀ᵐ t, ‖Gd f k a T φ x t‖ ≤ domD s T CH Cd t) ∧
      (IntervalIntegrable (fun t => φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T →
        doubleLayer f k a 1 φ x = (∫ t, Gd f k a T φ x t) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (-T)..T, φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ)) := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hfc0 : Continuous f := hf.1.continuous
  have haf : ∀ t, a < f t := fun t => lt_of_lt_of_le ha (finf_le f Bf hBf t)
  obtain ⟨r, hr, CH, Cd, hCH0, hCd0, hloc⟩ := K1_local f hf k hk a ha s T hT
  set M := max Mφ 0
  have hM : ∀ t, ‖φ t‖ ≤ M := fun t => le_trans (hMφ t) (le_max_left _ _)
  refine ⟨r, hr, M * (1 + B) * CH, M * (1 + B) * Cd, fun x hx => ?_⟩
  obtain ⟨hxa, hx0, hrem, hfar⟩ := hloc x hx
  have hmeas := Gd_aesm f hfc0 hf.2.1 k hk a T haf φ hφc x hxa
  have hρ : ∀ t, ‖(arcDen f t : ℂ)‖ ≤ 1 + B := fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg (arcDen_le f B hB t).1]; exact (arcDen_le f B hB t).2
  have hbd : ∀ᵐ t, ‖Gd f k a T φ x t‖ ≤ domD s T (M * (1 + B) * CH) (M * (1 + B) * Cd) t := by
    filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ x 0)] with t ht
    have hne := gpt_ne f x t ht
    have hw0 : 0 ≤ (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hM0 : 0 ≤ M := le_max_right _ _
    unfold domD
    by_cases hW : t ∈ Icc (-T) T
    · rw [Gd_eq_in f k a T φ x t hW hne, indicator_of_mem hW, norm_mul, norm_mul]
      have h1 := hrem t (abs_le.2 hW) hne
      have : ‖φ t‖ * ‖(arcDen f t : ℂ)‖ * ‖K1 f k a x t - Lp1 f x t‖ ≤ M * (1 + B) * CH :=
        mul_le_mul (mul_le_mul (hM t) (hρ t) (norm_nonneg _) hM0) h1 (norm_nonneg _) (by positivity)
      have : 0 ≤ M * (1 + B) * Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by positivity
      linarith
    · rw [Gd_eq_out f k a T φ x t hW, indicator_of_notMem hW, zero_add, norm_mul, norm_mul]
      have htT : T < |t| := by
        by_contra h; exact hW (abs_le.1 (not_lt.1 h))
      have h1 := hfar t htT
      calc ‖K1 f k a x t‖ * ‖φ t‖ * ‖(arcDen f t : ℂ)‖ ≤
            (Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) * M * (1 + B) :=
            mul_le_mul (mul_le_mul h1 (hM t) (norm_nonneg _) (by positivity)) (hρ t) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
  refine ⟨hmeas, hbd, fun hii => ?_⟩
  have hGi : Integrable (Gd f k a T φ x) :=
    (domD_int s T _ _).mono' hmeas hbd
  set c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hT0 : -T ≤ T := by linarith [abs_nonneg s]
  have hIi : Integrable ((Icc (-T) T).indicator
      (fun t => c * (φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ)))) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).1 hii).const_mul c
  have hsplit : ∀ t, K1 f k a x t * φ t * (arcDen f t : ℂ) = Gd f k a T φ x t +
      (Icc (-T) T).indicator (fun t => c * (φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ))) t := fun t => by
    unfold Gd; ring
  show ∫ t, K1 f k a x t * φ t * (arcDen f t : ℂ) = _
  simp_rw [hsplit]
  rw [integral_add hGi hIi, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT0, intervalIntegral.integral_const_mul]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma Gd_contAt (f : ℝ → ℝ) (hf : Continuous f) (k : ℝ) (hk : 0 < k) (a T : ℝ) (ha : ∀ t, a < f t)
    (φ : ℝ → ℂ) (s t : ℝ) (ht : t ≠ s) :
    ContinuousAt (fun x : R2 => Gd f k a T φ x t) (gpt f s) := by
  have h1 := K1_contAt f hf k hk a ha s t ht
  have h2 := kA_contAt f hf s t ht
  by_cases hW : t ∈ Icc (-T) T
  · simp only [Gd, indicator_of_mem hW]
    exact ((h1.mul continuousAt_const).mul continuousAt_const).sub (continuousAt_const.mul
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2)))
  · simp only [Gd, indicator_of_notMem hW, sub_zero]
    exact (h1.mul continuousAt_const).mul continuousAt_const

lemma Glim (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : a < finf f)
    (φ : ℝ → ℂ) (hφc : Continuous φ) (Mφ : ℝ) (hMφ : ∀ t, ‖φ t‖ ≤ Mφ) (s T : ℝ) (hT : |s| + 2 ≤ T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s)) :
    Tendsto (fun x => ∫ t, Gd f k a T φ x t) l (𝓝 (∫ t, Gd f k a T φ (gpt f s) t)) := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  have haf : ∀ t, a < f t := fun t => lt_of_lt_of_le ha (finf_le f Bf hBf t)
  obtain ⟨r, hr, CH, Cd, hloc⟩ := dl_local f hf k hk a ha φ hφc Mφ hMφ s T hT
  have hball : ∀ᶠ x in l, dist x (gpt f s) < r := hl (Metric.ball_mem_nhds _ hr)
  refine tendsto_integral_filter_of_dominated_convergence (domD s T CH Cd) ?_ ?_ (domD_int _ _ _ _) ?_
  · filter_upwards [hball] with x hx; exact (hloc x hx).1
  · filter_upwards [hball] with x hx; exact (hloc x hx).2.1
  · filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ s)] with t ht
    exact (Gd_contAt f hf.1.continuous k hk a T haf φ s t ht).tendsto.mono_left hl

theorem dl_lim (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : a < finf f)
    (φ : ℝ → ℂ) (hφc : Continuous φ) (Mφ : ℝ) (hMφ : ∀ t, ‖φ t‖ ≤ Mφ) (Lφ : ℝ) (hLφ : 0 ≤ Lφ)
    (hφL : ∀ s t, ‖φ s - φ t‖ ≤ Lφ * |s - t|) (s : ℝ)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) :
    Tendsto (doubleLayer f k a 1 φ) l
      (𝓝 (doubleLayer f k a 1 φ (gpt f s) + ((σ / 2 : ℝ) : ℂ) * φ s)) := by
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hfd := hf.1
  have hfc := hf.2.1
  set T := |s| + 2
  have hT : |s| + 2 ≤ T := le_rfl
  obtain ⟨r, hr, CH, Cd, hloc⟩ := dl_local f hf k hk a ha φ hφc Mφ hMφ s T hT
  have hball : ∀ᶠ x in l, dist x (gpt f s) < r := hl (Metric.ball_mem_nhds _ hr)
  have hev := ev_ne f l σ hσ he
  set c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hdec : ∀ᶠ x in l, doubleLayer f k a 1 φ x = (∫ t, Gd f k a T φ x t) +
      c * ∫ t in (-T)..T, φ t * ((kA f (x 0) (x 1) t : ℝ) : ℂ) := by
    filter_upwards [hball, hev] with x hx he'
    refine (hloc x hx).2.2 ?_
    exact (hφc.mul (Complex.continuous_ofReal.comp
      (kA_cont f hfd.continuous hfc _ _ fun t => gg_pos_of_e f _ _ t he'))).intervalIntegrable _ _
  have hG := Glim f hf k hk a ha φ hφc Mφ hMφ s T hT l hl
  have hA := AW_lim f hfd hfc B Lf hB hL φ hφc Lφ hLφ hφL s T (by linarith) l hl σ hσ he
  have h0 := (hloc (gpt f s) (by simp [hr])).2.2 (by
    simpa only [gpt0, gpt1] using kA_on_ii f hfd Lf hL hfc φ hφc s (-T) T)
  simp only [gpt0, gpt1] at h0
  refine ((hG.add (hA.const_mul c)).congr' (EventuallyEq.symm hdec)).trans_eq ?_
  rw [h0]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [c]; push_cast
  field_simp
  ring

theorem dl_gamma_cont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ)
    (ha : a < finf f) (φ : ℝ → ℂ) (hφc : Continuous φ) (Mφ : ℝ) (hMφ : ∀ t, ‖φ t‖ ≤ Mφ) (s : ℝ) :
    ContinuousAt (fun s' => doubleLayer f k a 1 φ (gpt f s')) s := by
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hLf := Lf_nonneg hL
  have hfd := hf.1
  have hfc := hf.2.1
  have hgc := gpt_cont f hfd.continuous
  set T := |s| + 2
  have hT : |s| + 2 ≤ T := le_rfl
  obtain ⟨r, hr, CH, Cd, hloc⟩ := dl_local f hf k hk a ha φ hφc Mφ hMφ s T hT
  have hgt : Tendsto (gpt f) (𝓝 s) (𝓝 (gpt f s)) := hgc.continuousAt
  have hball : ∀ᶠ s' in 𝓝 s, dist (gpt f s') (gpt f s) < r := hgt (Metric.ball_mem_nhds _ hr)
  set c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hdec : ∀ᶠ s' in 𝓝 s, doubleLayer f k a 1 φ (gpt f s') = (∫ t, Gd f k a T φ (gpt f s') t) +
      c * ∫ t in (-T)..T, φ t * ((kA f s' (f s') t : ℝ) : ℂ) := by
    filter_upwards [hball] with s' hs'
    have := (hloc _ hs').2.2 (by simpa only [gpt0, gpt1] using kA_on_ii f hfd Lf hL hfc φ hφc s' (-T) T)
    simpa only [gpt0, gpt1] using this
  have hG := (Glim f hf k hk a ha φ hφc Mφ hMφ s T hT (𝓝 (gpt f s)) le_rfl).comp hgt
  set M := max Mφ 0
  have hA : Tendsto (fun s' => ∫ t in (-T)..T, φ t * ((kA f s' (f s') t : ℝ) : ℂ)) (𝓝 s)
      (𝓝 (∫ t in (-T)..T, φ t * ((kA f s (f s) t : ℝ) : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M * Lf) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun s' =>
        (intervalIntegrable_iff.1 (kA_on_ii f hfd Lf hL hfc φ hφc s' (-T) T)).aestronglyMeasurable
    · refine Eventually.of_forall fun s' => Eventually.of_forall fun t _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (le_trans (hMφ t) (le_max_left _ _)) (kA_on f hfd Lf hL s' t) (abs_nonneg _)
        (le_max_right _ _)
    · filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ s)] with t ht _
      have h1 := kA_contAt f hfd.continuous s t ht
      have h2 : ContinuousAt (fun s' => kA f (gpt f s' 0) (gpt f s' 1) t) s :=
        ContinuousAt.comp_of_eq h1 hgc.continuousAt rfl
      simp only [gpt0, gpt1] at h2
      exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2)).tendsto
  have h0 := hdec.self_of_nhds
  refine ((hG.add (hA.const_mul c)).congr' (EventuallyEq.symm hdec)).trans_eq ?_
  show _ = 𝓝 (doubleLayer f k a 1 φ (gpt f s))
  rw [h0]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def KP (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (p - t) / gg f p q t
noncomputable def KQ (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (q - f t) / gg f p q t

lemma diff_alg (u b b0 N : ℝ) (hu : u ≠ 0) (hN : N ^ 2 ≤ (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2)) :
    |(b - b0) * N / ((u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2))| ≤ |b - b0| / u ^ 2 := by
  have hu2 : 0 < u ^ 2 := by positivity
  have hD : u ^ 2 ≤ u ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
  have hD0 : u ^ 2 ≤ u ^ 2 + b0 ^ 2 := by nlinarith [sq_nonneg b0]
  set P := (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2)
  have hP : u ^ 2 * u ^ 2 ≤ P := mul_le_mul hD hD0 hu2.le (by positivity)
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  rw [abs_div, abs_of_pos hP0, abs_mul, div_le_div_iff₀ hP0 hu2]
  have hN' : |N| * u ^ 2 ≤ P := by
    have h1 : (|N| * u ^ 2) ^ 2 ≤ P ^ 2 := by
      rw [mul_pow, sq_abs]
      calc N ^ 2 * (u ^ 2) ^ 2 ≤ P * (u ^ 2 * u ^ 2) := by
            rw [sq (u ^ 2)]; exact mul_le_mul hN le_rfl (by positivity) hP0.le
        _ ≤ P * P := mul_le_mul_of_nonneg_left hP hP0.le
        _ = P ^ 2 := (sq P).symm
    exact (pow_le_pow_iff_left₀ (by positivity) hP0.le (by norm_num)).1 h1
  calc |b - b0| * |N| * u ^ 2 = |b - b0| * (|N| * u ^ 2) := by ring
    _ ≤ |b - b0| * P := mul_le_mul_of_nonneg_left hN' (abs_nonneg _)

lemma KQ_diff (f : ℝ → ℝ) (p q t : ℝ) (ht : t ≠ p) :
    |KQ f p q t - KQ f p (f p) t| ≤ |q - f p| / (p - t) ^ 2 := by
  have hu : p - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  set u := p - t
  set b := q - f t
  set b0 := f p - f t
  have e : KQ f p q t - KQ f p (f p) t = (b - b0) * (u ^ 2 - b * b0) / ((u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2)) := by
    have h1 : 0 < u ^ 2 + b ^ 2 := by positivity
    have h2 : 0 < u ^ 2 + b0 ^ 2 := by positivity
    simp only [KQ, gg]
    rw [div_sub_div _ _ h1.ne' h2.ne', div_eq_div_iff (mul_pos h1 h2).ne' (mul_pos h1 h2).ne']
    ring
  rw [e, show q - f p = b - b0 by simp only [b, b0]; ring]
  have hN : (u ^ 2 - b * b0) ^ 2 ≤ (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2) := by
    have : (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2) - (u ^ 2 - b * b0) ^ 2 = (u * (b + b0)) ^ 2 := by ring
    nlinarith [sq_nonneg (u * (b + b0))]
  exact diff_alg u b b0 _ hu hN

lemma KP_diff (f : ℝ → ℝ) (p q t : ℝ) (ht : t ≠ p) :
    |KP f p q t - KP f p (f p) t| ≤ |q - f p| / (p - t) ^ 2 := by
  have hu : p - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  set u := p - t
  set b := q - f t
  set b0 := f p - f t
  have e : KP f p q t - KP f p (f p) t = (b - b0) * (-(u * (b + b0))) / ((u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2)) := by
    have h1 : 0 < u ^ 2 + b ^ 2 := by positivity
    have h2 : 0 < u ^ 2 + b0 ^ 2 := by positivity
    simp only [KP, gg]
    rw [div_sub_div _ _ h1.ne' h2.ne', div_eq_div_iff (mul_pos h1 h2).ne' (mul_pos h1 h2).ne']
    ring
  rw [e, show q - f p = b - b0 by simp only [b, b0]; ring]
  have hN : (-(u * (b + b0))) ^ 2 ≤ (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2) := by
    have : (u ^ 2 + b ^ 2) * (u ^ 2 + b0 ^ 2) - (-(u * (b + b0))) ^ 2 = (u ^ 2 - b * b0) ^ 2 := by ring
    nlinarith [sq_nonneg (u ^ 2 - b * b0)]
  exact diff_alg u b b0 _ hu hN

lemma KP_le (f : ℝ → ℝ) (p q t : ℝ) (ht : t ≠ p) : |KP f p q t| ≤ 1 / |p - t| := by
  have hu : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
  have hg : (p - t) ^ 2 ≤ gg f p q t := by unfold gg; nlinarith [sq_nonneg (q - f t)]
  have hg0 : 0 < gg f p q t := lt_of_lt_of_le (by positivity) hg
  rw [KP, abs_div, abs_of_pos hg0, div_le_div_iff₀ hg0 hu, one_mul]
  have : |p - t| * |p - t| = (p - t) ^ 2 := by rw [← sq, sq_abs]
  linarith

lemma KQ_le (f : ℝ → ℝ) (p q t : ℝ) (ht : t ≠ p) : |KQ f p q t| ≤ 1 / |p - t| := by
  have hu : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
  have hg : (p - t) ^ 2 ≤ gg f p q t := by unfold gg; nlinarith [sq_nonneg (q - f t)]
  have hg0 : 0 < gg f p q t := lt_of_lt_of_le (by positivity) hg
  rw [KQ, abs_div, abs_of_pos hg0, div_le_div_iff₀ hg0 hu, one_mul]
  have h1 : |q - f t| * |p - t| ≤ gg f p q t := by
    have := two_mul_le_add_sq |q - f t| |p - t|; rw [sq_abs, sq_abs] at this
    unfold gg; nlinarith [abs_nonneg (q - f t), abs_nonneg (p - t)]
  exact h1

/-- interpolation `min(A,B) ≤ A^{1-β} B^β` -/
lemma min_interp (A B X β : ℝ) (hX : 0 ≤ X) (hA : X ≤ A) (hB : X ≤ B) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    X ≤ A ^ (1 - β) * B ^ β := by
  have e : X = X ^ (1 - β) * X ^ β := by
    rw [← Real.rpow_add' hX (by norm_num), sub_add_cancel, Real.rpow_one]
  rw [e]
  exact mul_le_mul (Real.rpow_le_rpow hX hA (by linarith)) (Real.rpow_le_rpow hX hB hβ0)
    (Real.rpow_nonneg hX _) (Real.rpow_nonneg (le_trans hX hA) _)

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma kdiff_pow (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hdiff : ∀ p q t, t ≠ p → |Kf p q t - Kf p (f p) t| ≤ |q - f p| / (p - t) ^ 2)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (p q t : ℝ) (ht : t ≠ p) :
    |Kf p q t - Kf p (f p) t| ≤ (2 / |p - t|) ^ (1 - β) * (|q - f p| / (p - t) ^ 2) ^ β := by
  refine min_interp _ _ _ β (abs_nonneg _) ?_ (hdiff p q t ht) hβ0 hβ1
  have := abs_sub (Kf p q t) (Kf p (f p) t)
  have h1 := hle p q t ht; have h2 := hle p (f p) t ht
  linarith [show 2 / |p - t| = 1 / |p - t| + 1 / |p - t| by ring]

lemma pow_combine (u e H β : ℝ) (hu : 0 < u) (he : 0 ≤ e) (hH : 0 ≤ H) :
    H * u ^ (2 * β) * ((2 / u) ^ (1 - β) * (e / u ^ 2) ^ β) =
      H * 2 ^ (1 - β) * e ^ β * u ^ (β - 1) := by
  rw [Real.div_rpow (by norm_num) hu.le, Real.div_rpow he (by positivity)]
  rw [show (u ^ 2) ^ β = u ^ (2 * β) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num]
  have h1 : u ^ (1 - β) * u ^ (β - 1) = 1 := by
    rw [← Real.rpow_add hu]; simp
  have hp1 : 0 < u ^ (1 - β) := Real.rpow_pos_of_pos hu _
  have hp2 : 0 < u ^ (2 * β) := Real.rpow_pos_of_pos hu _
  field_simp
  have : u ^ (β - 1) = (u ^ (1 - β))⁻¹ := by
    rw [← Real.rpow_neg hu.le]; ring_nf
  rw [this]; field_simp

theorem privA (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hdiff : ∀ p q t, t ≠ p → |Kf p q t - Kf p (f p) t| ≤ |q - f p| / (p - t) ^ 2)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|)
    (W : ℝ → ℂ) (H β : ℝ) (hH : 0 ≤ H) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (T p q : ℝ) (hT : 0 ≤ T)
    (hW : ∀ t, ‖W t - W p‖ ≤ H * |t - p| ^ (2 * β)) :
    ‖∫ t in (-T)..T, (W t - W p) * ((Kf p q t - Kf p (f p) t : ℝ) : ℂ)‖ ≤
      H * 2 ^ (1 - β) * |q - f p| ^ β * (2 * (|-T - p| + |T - p|) ^ β / β) := by
  have hr : (-1 : ℝ) < β - 1 := by linarith
  have hii : IntervalIntegrable (fun t : ℝ => H * 2 ^ (1 - β) * |q - f p| ^ β * |t - p| ^ (β - 1))
      volume (-T) T := by
    have := (ii_abs_rpow (β - 1) hr (-T - p) (T - p)).comp_sub_right p
    simp only [sub_add_cancel] at this
    exact this.const_mul _
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ hii) ?_
  · filter_upwards [(ae_iff.2 (by simp) : ∀ᵐ t : ℝ, t ≠ p)] with t ht _
    have hu : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := kdiff_pow Kf f hdiff hle β hβ0.le (by linarith) p q t ht
    have h2 := hW t
    rw [abs_sub_comm t p] at h2 ⊢
    rw [show (p - t) ^ 2 = |p - t| ^ 2 by rw [sq_abs]] at h1
    calc ‖W t - W p‖ * |Kf p q t - Kf p (f p) t| ≤
          H * |p - t| ^ (2 * β) * ((2 / |p - t|) ^ (1 - β) * (|q - f p| / |p - t| ^ 2) ^ β) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = _ := pow_combine _ _ _ _ hu (abs_nonneg _) hH
  · rw [intervalIntegral.integral_const_mul]
    have := int_abs_sub_rpow_le (β - 1) hr (-T) T p (by linarith)
    rw [show β - 1 + 1 = β by ring] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- Dominated convergence for interval integrals with a moving singularity at `σ`. -/
lemma shift_cont1 (F : ℝ → ℝ → ℂ) (a b s : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) (hg : Integrable g)
    (hg0 : ∀ u, 0 ≤ g u)
    (hmeas : ∀ᶠ σ in 𝓝 s, AEStronglyMeasurable (F σ) volume)
    (hb : ∀ᶠ σ in 𝓝 s, ∀ᵐ u, σ + u ∈ Ioc a b → ‖F σ (σ + u)‖ ≤ g u)
    (hlim : ∀ᵐ u, Tendsto (fun σ => F σ (σ + u)) (𝓝 s) (𝓝 (F s (s + u)))) :
    Tendsto (fun σ => ∫ t in a..b, F σ t) (𝓝 s) (𝓝 (∫ t in a..b, F s t)) := by
  have e1 : ∀ σ, ∫ t in a..b, F σ t = ∫ u, (Ioc a b).indicator (F σ) (σ + u) := fun σ => by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    exact (integral_add_left_eq_self _ σ).symm
  simp_rw [e1]
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
  · filter_upwards [hmeas] with σ hσ
    exact (hσ.indicator measurableSet_Ioc).comp_measurePreserving (measurePreserving_add_left volume σ)
  · filter_upwards [hb] with σ hσ
    filter_upwards [hσ] with u hu
    by_cases h : σ + u ∈ Ioc a b
    · rw [indicator_of_mem h]; exact hu h
    · rw [indicator_of_notMem h, norm_zero]; exact hg0 u
  · have hfin : ∀ᵐ u : ℝ, s + u ≠ a ∧ s + u ≠ b := by
      have h1 : ∀ᵐ u : ℝ, u ≠ a - s := ae_iff.2 (by simp)
      have h2 : ∀ᵐ u : ℝ, u ≠ b - s := ae_iff.2 (by simp)
      filter_upwards [h1, h2] with u hu1 hu2
      exact ⟨fun h => hu1 (by linarith), fun h => hu2 (by linarith)⟩
    filter_upwards [hlim, hfin] with u hu ⟨ha, hb'⟩
    have hc : Continuous fun σ : ℝ => σ + u := continuous_id.add continuous_const
    by_cases hin : s + u ∈ Ioo a b
    · have hev : ∀ᶠ σ in 𝓝 s, σ + u ∈ Ioo a b := hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hin)
      rw [indicator_of_mem (Ioo_subset_Ioc_self hin)]
      refine hu.congr' ?_
      filter_upwards [hev] with σ hσ
      rw [indicator_of_mem (Ioo_subset_Ioc_self hσ)]
    · have hout : s + u ∉ Icc a b := fun h => hin ⟨lt_of_le_of_ne h.1 (Ne.symm ha), lt_of_le_of_ne h.2 hb'⟩
      have hev : ∀ᶠ σ in 𝓝 s, σ + u ∉ Icc a b :=
        hc.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hout)
      rw [indicator_of_notMem (fun h => hout (Ioc_subset_Icc_self h))]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with σ hσ
      rw [indicator_of_notMem (fun h => hσ (Ioc_subset_Icc_self h))]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

theorem Gq_cont (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|)
    (hKt : ∀ σ t, t ≠ σ → ContinuousAt (Kf σ (f σ)) t)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 ≤ T)
    (hKc : ∀ u, u ≠ 0 → ContinuousAt (fun σ => Kf σ (f σ) (σ + u)) s) :
    ContinuousAt (fun σ => ∫ t in (-T)..T, (W t - W σ) * ((Kf σ (f σ) t : ℝ) : ℂ)) s := by
  have hT1 : 1 ≤ T := by linarith [abs_nonneg s]
  set g : ℝ → ℝ := fun u => H * (Icc (-(3 * T)) (3 * T)).indicator (fun u => |u| ^ (α - 1)) u
  have hg : Integrable g := by
    have h := ii_abs_rpow (α - 1) (by linarith) (-(3 * T)) (3 * T)
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 h
    exact (h2.integrable_indicator measurableSet_Icc).const_mul H
  have hg0 : ∀ u, 0 ≤ g u := fun u =>
    mul_nonneg hH (indicator_nonneg (fun u _ => Real.rpow_nonneg (abs_nonneg _) _) u)
  refine shift_cont1 (fun σ t => (W t - W σ) * ((Kf σ (f σ) t : ℝ) : ℂ)) (-T) T s (by linarith) g hg hg0
    ?_ ?_ ?_
  · refine Eventually.of_forall fun σ => aesm_of_contAt_ne _ σ fun t ht =>
      (hWc.continuousAt.sub continuousAt_const).mul
        (Complex.continuous_ofReal.continuousAt.comp (hKt σ t ht))
  · have hn : ∀ᶠ σ in 𝓝 s, |σ - s| < 1 := by
      filter_upwards [Metric.ball_mem_nhds s one_pos] with σ hσ
      rwa [mem_ball, Real.dist_eq] at hσ
    filter_upwards [hn] with σ hσ
    filter_upwards [ae_ne0] with u hu hin
    have hσu : σ + u ≠ σ := by intro h; apply hu; linarith
    have hup : 0 < |u| := abs_pos.2 hu
    have hu3 : u ∈ Icc (-(3 * T)) (3 * T) := by
      have h1 := hin.1; have h2 := hin.2
      have := abs_lt.1 hσ; have := abs_nonneg s; have := le_abs_self s; have := neg_abs_le s
      constructor <;> linarith
    simp only [g, indicator_of_mem hu3]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW (σ + u) σ
    rw [show σ + u - σ = u by ring] at h1
    have h2 := hle σ (f σ) (σ + u) hσu
    rw [show σ - (σ + u) = -u by ring, abs_neg] at h2
    calc ‖W (σ + u) - W σ‖ * |Kf σ (f σ) (σ + u)| ≤ H * |u| ^ α * (1 / |u|) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = H * |u| ^ (α - 1) := by
          rw [Real.rpow_sub hup, Real.rpow_one]; ring
  · filter_upwards [ae_ne0] with u hu
    have h1 : ContinuousAt (fun σ => W (σ + u) - W σ) s :=
      ((hWc.comp (continuous_id.add continuous_const)).sub hWc).continuousAt
    exact (h1.mul (Complex.continuous_ofReal.continuousAt.comp (hKc u hu))).tendsto

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def Ea (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (deriv f t - deriv f p) * KQ f p q t
noncomputable def Eb (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (deriv f t - deriv f p) * KP f p q t
noncomputable def Lg (f : ℝ → ℝ) (p q t : ℝ) : ℝ := KP f p q t + deriv f t * KQ f p q t

lemma kA_KP (f : ℝ → ℝ) (p q t : ℝ) : kA f p q t = -deriv f t * KP f p q t + KQ f p q t := by
  unfold kA KP KQ; ring

lemma KP_dec (f : ℝ → ℝ) (p q t : ℝ) :
    (1 + deriv f p ^ 2) * KP f p q t =
      Lg f p q t - Ea f p q t - deriv f p * (kA f p q t + Eb f p q t) := by
  rw [kA_KP]; unfold Lg Ea Eb; ring

lemma KQ_dec (f : ℝ → ℝ) (p q t : ℝ) :
    (1 + deriv f p ^ 2) * KQ f p q t =
      deriv f p * (Lg f p q t - Ea f p q t) + (kA f p q t + Eb f p q t) := by
  rw [kA_KP]; unfold Lg Ea Eb; ring

lemma E_le (f : ℝ → ℝ) (Lf : ℝ) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (p q t : ℝ) :
    |Ea f p q t| ≤ Lf ∧ |Eb f p q t| ≤ Lf := by
  have hLf := Lf_nonneg hL
  rcases eq_or_ne t p with h | h
  · subst h; simp [Ea, Eb, hLf]
  have hu : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h))
  have h1 := hL t p
  rw [abs_sub_comm t p] at h1
  constructor
  · rw [Ea, abs_mul]
    calc |deriv f t - deriv f p| * |KQ f p q t| ≤ Lf * |p - t| * (1 / |p - t|) :=
          mul_le_mul h1 (KQ_le f p q t h) (abs_nonneg _) (by positivity)
      _ = Lf := by field_simp
  · rw [Eb, abs_mul]
    calc |deriv f t - deriv f p| * |KP f p q t| ≤ Lf * |p - t| * (1 / |p - t|) :=
          mul_le_mul h1 (KP_le f p q t h) (abs_nonneg _) (by positivity)
      _ = Lf := by field_simp

lemma Lg_int (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (p q a b : ℝ)
    (hg : ∀ t, 0 < gg f p q t) :
    ∫ t in a..b, Lg f p q t = -(1 / 2) * (Real.log (gg f p q b) - Real.log (gg f p q a)) := by
  have hder : ∀ t, HasDerivAt (fun t => -(1 / 2) * Real.log (gg f p q t)) (Lg f p q t) t := fun t => by
    have h1 := (gg_hasDeriv f hfd p q t).log (hg t).ne'
    have h2 := h1.const_mul (-(1 / 2))
    refine h2.congr_deriv ?_
    have := (hg t).ne'
    unfold Lg KP KQ; field_simp
  have hc : Continuous (Lg f p q) := by
    unfold Lg KP KQ
    have hgc := gg_cont f p q hfd.continuous
    exact (continuous_const.sub continuous_id).div hgc (fun t => (hg t).ne') |>.add
      (hfc.mul ((continuous_const.sub (hfd.continuous)).div hgc (fun t => (hg t).ne')))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hc.intervalIntegrable _ _)]
  ring

lemma KPQ_contAt (f : ℝ → ℝ) (hf : Continuous f) (s t : ℝ) (ht : t ≠ s) :
    ContinuousAt (fun x : R2 => KP f (x 0) (x 1) t) (gpt f s) ∧
    ContinuousAt (fun x : R2 => KQ f (x 0) (x 1) t) (gpt f s) := by
  have h0 := c0; have h1 := c1
  have hg : gg f (gpt f s 0) (gpt f s 1) t ≠ 0 := by rw [gpt0, gpt1]; exact (gg_pos_on f s t ht).ne'
  unfold KP KQ gg at *
  exact ⟨ContinuousAt.div (by fun_prop) (by fun_prop) hg, ContinuousAt.div (by fun_prop) (by fun_prop) hg⟩

lemma KPQ_cont_t (f : ℝ → ℝ) (hf : Continuous f) (p q : ℝ) (hg : ∀ t, 0 < gg f p q t) :
    Continuous (KP f p q) ∧ Continuous (KQ f p q) := by
  have hgc := gg_cont f p q hf
  unfold KP KQ
  exact ⟨(continuous_const.sub continuous_id).div hgc (fun t => (hg t).ne'),
    (continuous_const.sub hf).div hgc (fun t => (hg t).ne')⟩

lemma KPQ_contAt_t (f : ℝ → ℝ) (hf : Continuous f) (p q t : ℝ) (ht : t ≠ p) :
    ContinuousAt (KP f p q) t ∧ ContinuousAt (KQ f p q) t := by
  have hg : gg f p q t ≠ 0 := by
    unfold gg; have := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm ht)); positivity
  have hgc := (gg_cont f p q hf).continuousAt (x := t)
  unfold KP KQ
  exact ⟨ContinuousAt.div (by fun_prop) hgc hg, ContinuousAt.div (by fun_prop) hgc hg⟩

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma E_lim (f : ℝ → ℝ) (E : ℝ → ℝ → ℝ → ℝ) (C : ℝ) (hC : ∀ p q t, |E p q t| ≤ C)
    (hEc : ∀ p q, q - f p ≠ 0 → Continuous (E p q)) (s T : ℝ)
    (hEx : ∀ t, t ≠ s → ContinuousAt (fun x : R2 => E (x 0) (x 1) t) (gpt f s))
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s))
    (hev : ∀ᶠ x in l, x 1 - f (x 0) ≠ 0) :
    Tendsto (fun x : R2 => ∫ t in (-T)..T, E (x 0) (x 1) t) l (𝓝 (∫ t in (-T)..T, E s (f s) t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hev] with x hx; exact (hEc _ _ hx).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => Eventually.of_forall (fun t _ => by
      rw [Real.norm_eq_abs]; exact hC _ _ t))
  · have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
    filter_upwards [hae] with t ht _
    have := (hEx t ht).tendsto.mono_left hl
    simpa [gpt0, gpt1] using this

theorem J_lim (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (s T : ℝ) (hT : |s| + 1 < T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) :
    ∃ LP LQ : ℝ, Tendsto (fun x : R2 => ∫ t in (-T)..T, KP f (x 0) (x 1) t) l (𝓝 LP) ∧
      Tendsto (fun x : R2 => ∫ t in (-T)..T, KQ f (x 0) (x 1) t) l (𝓝 LQ) := by
  have hf := hfd.continuous
  have hev := ev_ne f l σ hσ he
  have h0 := c0; have h1 := c1
  have hs1 := le_abs_self s; have hs2 := neg_abs_le s
  -- log term
  have hgT : ∀ b, b ≠ s → ContinuousAt (fun x : R2 => Real.log (gg f (x 0) (x 1) b)) (gpt f s) :=
    fun b hb => by
      have hc : Continuous (fun x : R2 => gg f (x 0) (x 1) b) := by unfold gg; fun_prop
      refine hc.continuousAt.log ?_
      simp only [gpt0, gpt1]; exact (gg_pos_on f s b hb).ne'
  have hLg := ((continuousAt_const.mul ((hgT T (by linarith : s < T).ne').sub
    (hgT (-T) (by linarith : -T < s).ne))).tendsto.mono_left hl :
    Tendsto (fun x : R2 => -(1 / 2 : ℝ) * (Real.log (gg f (x 0) (x 1) T) -
      Real.log (gg f (x 0) (x 1) (-T)))) l _)
  -- angle term
  obtain ⟨A, hA⟩ : ∃ A, Tendsto (fun x : R2 => ∫ t in (-T)..T, kA f (x 0) (x 1) t) l (𝓝 A) := by
    have h := AW_lim f hfd hfc B Lf hB hL (fun _ => (1 : ℂ)) continuous_const 0 le_rfl
      (fun s t => by simp) s T hT l hl σ hσ he
    have h2 := (Complex.continuous_re.tendsto _).comp h
    refine ⟨_, h2.congr (fun x => ?_)⟩
    simp [Function.comp, intervalIntegral.integral_ofReal]
  -- error terms
  have hEi := E_le f Lf hL
  have hcEa : ∀ p q, q - f p ≠ 0 → Continuous (Ea f p q) := fun p q hq => by
    have := (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).2
    unfold Ea; exact (hfc.sub continuous_const).mul this
  have hcEb : ∀ p q, q - f p ≠ 0 → Continuous (Eb f p q) := fun p q hq => by
    have := (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).1
    unfold Eb; exact (hfc.sub continuous_const).mul this
  have hmc : Continuous (fun x : R2 => deriv f (x 0)) := hfc.comp c0
  have hEa := E_lim f (Ea f) Lf (fun p q t => (hEi p q t).1) hcEa s T (fun t ht => by
      have := (KPQ_contAt f hf s t ht).2
      unfold Ea; exact (continuousAt_const.sub hmc.continuousAt).mul this) l hl hev
  have hEb := E_lim f (Eb f) Lf (fun p q t => (hEi p q t).2) hcEb s T (fun t ht => by
      have := (KPQ_contAt f hf s t ht).1
      unfold Eb; exact (continuousAt_const.sub hmc.continuousAt).mul this) l hl hev
  have hm : Tendsto (fun x : R2 => deriv f (x 0)) l (𝓝 (deriv f s)) := by
    have := (hmc.continuousAt (x := gpt f s)).tendsto.mono_left hl
    simpa [gpt0] using this
  have hden := (hm.pow 2).const_add 1
  have hpos : (1 : ℝ) + deriv f s ^ 2 ≠ 0 := by positivity
  -- integrated identities
  have key : ∀ x : R2, x 1 - f (x 0) ≠ 0 →
      (1 + deriv f (x 0) ^ 2) * (∫ t in (-T)..T, KP f (x 0) (x 1) t) =
        -(1 / 2 : ℝ) * (Real.log (gg f (x 0) (x 1) T) - Real.log (gg f (x 0) (x 1) (-T)))
          - (∫ t in (-T)..T, Ea f (x 0) (x 1) t)
          - deriv f (x 0) * ((∫ t in (-T)..T, kA f (x 0) (x 1) t) + ∫ t in (-T)..T, Eb f (x 0) (x 1) t) ∧
      (1 + deriv f (x 0) ^ 2) * (∫ t in (-T)..T, KQ f (x 0) (x 1) t) =
        deriv f (x 0) * (-(1 / 2 : ℝ) * (Real.log (gg f (x 0) (x 1) T) - Real.log (gg f (x 0) (x 1) (-T)))
          - (∫ t in (-T)..T, Ea f (x 0) (x 1) t))
          + ((∫ t in (-T)..T, kA f (x 0) (x 1) t) + ∫ t in (-T)..T, Eb f (x 0) (x 1) t) := by
    intro x hx
    have hg := fun t => gg_pos_of_e f (x 0) (x 1) t hx
    have cK := KPQ_cont_t f hf _ _ hg
    have cA := kA_cont f hf hfc _ _ hg
    have cEa := hcEa _ _ hx
    have cEb := hcEb _ _ hx
    have cLg : Continuous (Lg f (x 0) (x 1)) := by unfold Lg; exact cK.1.add (hfc.mul cK.2)
    rw [← Lg_int f hfd hfc _ _ _ _ hg]
    constructor
    · rw [← intervalIntegral.integral_const_mul]
      simp_rw [KP_dec]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add]
      all_goals (apply Continuous.intervalIntegrable; fun_prop)
    · rw [← intervalIntegral.integral_const_mul]
      simp_rw [KQ_dec]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_add]
      all_goals (apply Continuous.intervalIntegrable; fun_prop)
  refine ⟨_, _, (((hLg.sub hEa).sub (hm.mul (hA.add hEb))).div hden hpos).congr' ?_,
    ((((hm.mul (hLg.sub hEa)).add (hA.add hEb))).div hden hpos).congr' ?_⟩
  · filter_upwards [hev] with x hx
    have hp : (1 : ℝ) + deriv f (x 0) ^ 2 ≠ 0 := by positivity
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.add_apply]
    rw [← (key x hx).1]; field_simp
  · filter_upwards [hev] with x hx
    have hp : (1 : ℝ) + deriv f (x 0) ^ 2 ≠ 0 := by positivity
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.add_apply]
    rw [← (key x hx).2]; field_simp

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma g0_ii (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|)
    (hKt : ∀ σ t, t ≠ σ → ContinuousAt (Kf σ (f σ)) t)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (p a b : ℝ) :
    IntervalIntegrable (fun t => (W t - W p) * ((Kf p (f p) t : ℝ) : ℂ)) volume a b := by
  have hr : (-1 : ℝ) < α - 1 := by linarith
  have hii : IntervalIntegrable (fun t : ℝ => H * |t - p| ^ (α - 1)) volume a b := by
    have := (ii_abs_rpow (α - 1) hr (a - p) (b - p)).comp_sub_right p
    simp only [sub_add_cancel] at this
    exact this.const_mul _
  refine hii.mono_fun' ?_ (ae_of_all _ (fun t => ?_))
  · refine (aesm_of_contAt_ne _ p (fun t ht => ?_)).restrict
    exact ((hWc.sub continuous_const).continuousAt).mul
      (Complex.continuous_ofReal.continuousAt.comp (hKt p t ht))
  · rcases eq_or_ne t p with h | h
    · subst h; simp only [sub_self, zero_mul, norm_zero]; positivity
    have hu : 0 < |t - p| := abs_pos.2 (sub_ne_zero.2 h)
    show ‖(W t - W p) * ((Kf p (f p) t : ℝ) : ℂ)‖ ≤ H * |t - p| ^ (α - 1)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖W t - W p‖ * |Kf p (f p) t| ≤ H * |t - p| ^ α * (1 / |p - t|) :=
          mul_le_mul (hW t p) (hle p _ t h) (abs_nonneg _) (by positivity)
      _ = H * |t - p| ^ (α - 1) := by
          rw [abs_sub_comm p t, Real.rpow_sub_one hu.ne']; field_simp

theorem priv_lim (Kf : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hdiff : ∀ p q t, t ≠ p → |Kf p q t - Kf p (f p) t| ≤ |q - f p| / (p - t) ^ 2)
    (hle : ∀ p q t, t ≠ p → |Kf p q t| ≤ 1 / |p - t|)
    (hKt : ∀ σ t, t ≠ σ → ContinuousAt (Kf σ (f σ)) t)
    (hKx : ∀ p q, q - f p ≠ 0 → Continuous (Kf p q))
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 < T)
    (hKc : ∀ u, u ≠ 0 → ContinuousAt (fun σ => Kf σ (f σ) (σ + u)) s)
    (l : Filter R2) (hl : l ≤ 𝓝 (gpt f s))
    (hev : ∀ᶠ x in l, x 1 - f (x 0) ≠ 0)
    (he0 : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝 0))
    (hJ : ∃ L, Tendsto (fun x : R2 => ∫ t in (-T)..T, Kf (x 0) (x 1) t) l (𝓝 L)) :
    ∃ L, Tendsto (fun x : R2 => ∫ t in (-T)..T, W t * ((Kf (x 0) (x 1) t : ℝ) : ℂ)) l (𝓝 L) := by
  obtain ⟨LJ, hLJ⟩ := hJ
  have hx0 : Tendsto (fun x : R2 => x 0) l (𝓝 s) := by
    have := (c0.continuousAt (x := gpt f s)).tendsto.mono_left hl
    simpa [gpt0] using this
  set β := α / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := by rw [hβ]; linarith
  have hT0 : 0 ≤ T := by have := abs_nonneg s; linarith
  -- I1 → 0
  set C := H * 2 ^ (1 - β)
  have hI1 : Tendsto (fun x : R2 => ∫ t in (-T)..T,
      (W t - W (x 0)) * ((Kf (x 0) (x 1) t - Kf (x 0) (f (x 0)) t : ℝ) : ℂ)) l (𝓝 0) := by
    have hb : Tendsto (fun x : R2 => C * |x 1 - f (x 0)| ^ β *
        (2 * (|-T - x 0| + |T - x 0|) ^ β / β)) l (𝓝 (C * 0 ^ β * (2 * (|-T - s| + |T - s|) ^ β / β))) := by
      refine (tendsto_const_nhds.mul ((he0.abs.rpow_const (Or.inr hβ0.le)).congr' ?_ |>.mono_right ?_)).mul ?_
      · exact Eventually.of_forall (fun _ => rfl)
      · simp
      · refine ((((tendsto_const_nhds.sub hx0).abs.add (tendsto_const_nhds.sub hx0).abs).rpow_const
          (Or.inr hβ0.le)).const_mul 2).div_const β
    rw [Real.zero_rpow hβ0.ne', mul_zero, zero_mul] at hb
    refine squeeze_zero_norm (fun x => ?_) hb
    have := privA Kf f hdiff hle W H β hH hβ0 hβ1 T (x 0) (x 1) hT0
      (fun t => by rw [show 2 * β = α by rw [hβ]; ring]; exact hW t (x 0))
    simpa [C, mul_assoc] using this
  -- I2 continuity
  have hG := Gq_cont Kf f hle hKt W hWc H α hH hα0 hα1 hW s T hT.le hKc
  have hI2 := hG.tendsto.comp hx0
  have hWx := (hWc.continuousAt (x := s)).tendsto.comp hx0
  refine ⟨_, ((hI1.add hI2).add (hWx.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hLJ))).congr' ?_⟩
  filter_upwards [hev] with x hx
  simp only [Function.comp]
  have hK := hKx _ _ hx
  have cK : Continuous (fun t => ((Kf (x 0) (x 1) t : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hK
  have i0 := g0_ii Kf f hle hKt W hWc H α hH hα0 hW (x 0) (-T) T
  have i1 : IntervalIntegrable (fun t => (W t - W (x 0)) * ((Kf (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T :=
    ((hWc.sub continuous_const).mul cK).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => (W t - W (x 0)) *
      ((Kf (x 0) (x 1) t - Kf (x 0) (f (x 0)) t : ℝ) : ℂ)) volume (-T) T := by
    refine (i1.sub i0).congr ?_
    intro t _
    simp only [Complex.ofReal_sub]; ring
  have i3 : IntervalIntegrable (fun t => W (x 0) * ((Kf (x 0) (x 1) t : ℝ) : ℂ)) volume (-T) T :=
    (continuous_const.mul cK).intervalIntegrable _ _
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i2 i0, ← intervalIntegral.integral_add (i2.add i0) i3]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [Complex.ofReal_sub]; ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def Nf (f : ℝ → ℝ) (k a : ℝ) (x : R2) (t : ℝ) : R2 →L[ℝ] ℂ :=
  fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x

lemma Nf_contAt (f : ℝ → ℝ) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : ∀ t, a < f t)
    (s t : ℝ) (ht : t ≠ s) : ContinuousAt (fun x : R2 => Nf f k a x t) (gpt f s) := by
  have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact ht)
  have hw : 0 < (gpt f s - refl a (gpt f t)) 1 := by rw [refl_gpt1, gpt1]; linarith [ha s, ha t]
  have h := Dx_contAt k hk a _ _ hne hw
  have hin : Continuous fun x : R2 => (x, gpt f t) := continuous_id.prodMk continuous_const
  have h2 := ContinuousAt.comp_of_eq h hin.continuousAt rfl
  exact h2

lemma refl_gpt0 (f : ℝ → ℝ) (a : ℝ) (x : R2) (t : ℝ) :
    (x - refl a (gpt f t)) 0 = x 0 - t := by rw [refl_gpt]; simp [pt]

lemma N_local (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : a < finf f)
    (s T : ℝ) (hT : |s| + 2 ≤ T) :
    ∃ r > 0, ∃ CH Cd : ℝ, 0 ≤ CH ∧ 0 ≤ Cd ∧ ∀ x : R2, dist x (gpt f s) < r →
      a < x 1 ∧ |x 0 - s| < 1 ∧
      (∀ t, |t| ≤ T → x ≠ gpt f t → ‖Nf f k a x t - L0' (x - gpt f t)‖ ≤ CH) ∧
      (∀ t, T < |t| → ‖Nf f k a x t‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hfm : ∀ t, finf f ≤ f t := finf_le f Bf hBf
  set δ := finf f - a
  have hδ : 0 < δ := by simp only [δ]; linarith
  set r := min 1 (δ / 2)
  have hr : 0 < r := lt_min one_pos (by linarith)
  set Z := 2 * T + 4 + 4 * Bf + 2 * |a|
  have hZ : 0 ≤ Z := by have := abs_nonneg s; have := abs_nonneg a; simp only [Z]; linarith
  obtain ⟨CH, hCH⟩ := H_bound k hk a δ Z hδ hZ
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (Bf + 1) 1 one_pos
  refine ⟨r, hr, max CH 0, max Cd 0 * 2 ^ (3 / 2 : ℝ), le_max_right _ _, by positivity, ?_⟩
  intro x hx
  have hxs : ‖x - gpt f s‖ < r := by rwa [← dist_eq_norm]
  have hx0 : |x 0 - s| < 1 := by
    have := (comp_le (x - gpt f s)).1; simp only [PiLp.sub_apply, gpt0] at this
    linarith [min_le_left 1 (δ / 2)]
  have hx1 : |x 1 - f s| < r := by
    have := (comp_le (x - gpt f s)).2; simp only [PiLp.sub_apply, gpt1] at this; linarith
  have hr2 : r ≤ δ / 2 := min_le_right _ _
  have hr1 : r ≤ 1 := min_le_left _ _
  have hxa : a < x 1 := by linarith [(abs_le.1 hx1.le).1, hfm s]
  have hxB : x 1 ≤ Bf + 1 := by linarith [(abs_le.1 hx1.le).2, (abs_le.1 (hBf s)).2]
  have hx1a : |x 1| ≤ Bf + 1 := by
    have := abs_sub_abs_le_abs_sub (x 1) (f s); linarith [hBf s]
  refine ⟨hxa, hx0, ?_, ?_⟩
  · intro t htT hne
    have hs1 : |x 0| ≤ |s| + 1 := by have := abs_sub_abs_le_abs_sub (x 0) s; linarith
    have hft := hBf t
    have n1 : ‖x - gpt f t‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      simp only [PiLp.sub_apply, gpt0, gpt1]
      have := abs_sub (x 0) t; have := abs_sub (x 1) (f t)
      simp only [Z]; linarith [abs_nonneg a]
    have n2 : ‖x - refl a (gpt f t)‖ ≤ Z := by
      refine le_trans (norm_le_coords _) ?_
      rw [refl_gpt0, refl_gpt1]
      have := abs_sub (x 0) t
      have h3 : |x 1 + f t - 2 * a| ≤ |x 1| + |f t| + 2 * |a| := by
        have := abs_sub (x 1 + f t) (2 * a); have := abs_add_le (x 1) (f t)
        rw [abs_mul, abs_two] at *; linarith
      simp only [Z]; linarith
    have n3 : δ ≤ (x - refl a (gpt f t)) 1 := by
      rw [refl_gpt1]; simp only [δ]; linarith [hfm t, (abs_le.1 hx1.le).1, hfm s]
    have hb := hCH x (gpt f t) hne n1 n2 n3
    rw [fderiv_phi0 x _ hne] at hb
    exact le_trans hb (le_max_left _ _)
  · intro t ht
    have hfar : 1 ≤ ‖x - gpt f t‖ := by
      refine le_trans ?_ (comp_le (x - gpt f t)).1
      simp only [PiLp.sub_apply, gpt0]
      have := abs_sub_abs_le_abs_sub t (x 0)
      have := abs_sub_abs_le_abs_sub (x 0) s
      rw [abs_sub_comm]; linarith
    have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfm t]
    have hy2 : gpt f t 1 ≤ Bf + 1 := by rw [gpt1]; linarith [(abs_le.1 (hBf t)).2]
    have hC := (hCd x (gpt f t) hxa hxB hy1 hy2 hfar 0 (by simp)).2.1
    rw [gpt0] at hC
    unfold Nf
    have hw0 : 0 ≤ (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc _ ≤ max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) :=
          le_trans hC (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
      _ ≤ max Cd 0 * (2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (decay_shift _ _ _ hx0) (le_max_right _ _)
      _ = _ := by ring

lemma clm_tendsto_basis {ι : Type*} (F : ι → (R2 →L[ℝ] ℂ)) (l : Filter ι) (c0 c1 : ℂ)
    (h0 : Tendsto (fun x => F x (EuclideanSpace.single 0 1)) l (𝓝 c0))
    (h1 : Tendsto (fun x => F x (EuclideanSpace.single 1 1)) l (𝓝 c1)) :
    ∃ L, Tendsto F l (𝓝 L) := by
  set e0 : R2 := EuclideanSpace.single 0 1
  set e1 : R2 := EuclideanSpace.single 1 1
  set L : R2 →L[ℝ] ℂ := ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight c0) +
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight c1)
  have L0e : L e0 = c0 := by simp [L, e0]
  have L1e : L e1 = c1 := by simp [L, e1]
  refine ⟨L, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hb : Tendsto (fun x => ‖(F x - L) e0‖ + ‖(F x - L) e1‖) l (𝓝 0) := by
    have a0 := (tendsto_iff_norm_sub_tendsto_zero.1 h0)
    have a1 := (tendsto_iff_norm_sub_tendsto_zero.1 h1)
    simpa [L0e, L1e] using a0.add a1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv : v = v 0 • e0 + v 1 • e1 := by
    ext i; fin_cases i <;> simp [e0, e1]
  have hc := comp_le v
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := norm_nonneg ((F x - L) e0); have := norm_nonneg ((F x - L) e1)
  nlinarith [hc.1, hc.2]

lemma closure_Dplus (f : ℝ → ℝ) (s : ℝ) : (𝓝[Dplus f] (gpt f s)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  set e1 : R2 := EuclideanSpace.single 1 1
  have hc : Tendsto (fun ε : ℝ => gpt f s + ε • e1) (𝓝[>] 0) (𝓝 (gpt f s)) := by
    have h2 := ((tendsto_id (x := 𝓝 (0:ℝ))).smul_const e1).const_add (gpt f s)
    simp only [id, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  show f ((gpt f s + ε • e1) 0) < (gpt f s + ε • e1) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, gpt0, gpt1, e1]
  simp; exact hε

lemma lim_cont {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (hf : Continuous f) (F : R2 → E)
    (g : ℝ → E) (hg : ∀ s, Tendsto F (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) : Continuous g := by
  rw [continuous_iff_continuousAt]; intro s
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have h1 := (Metric.tendsto_nhds.1 (hg s)) (ε / 2) (by positivity)
  obtain ⟨u, hu, hsu, hsub⟩ := mem_nhdsWithin.1 h1
  have hgc : ContinuousAt (gpt f) s := (gpt_cont f hf).continuousAt
  filter_upwards [hgc.preimage_mem_nhds (hu.mem_nhds hsu)] with s' hs'
  have := closure_Dplus f s'
  have hev : ∀ᶠ x in 𝓝[Dplus f] (gpt f s'), dist (F x) (g s) ≤ ε / 2 := by
    filter_upwards [inter_mem_nhdsWithin (Dplus f) (hu.mem_nhds hs'), self_mem_nhdsWithin] with x hx hxD
    exact (hsub ⟨hx.2, hxD⟩ : dist (F x) (g s) < ε / 2).le
  have := le_of_tendsto ((hg s').dist tendsto_const_nhds) hev
  linarith

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma W_hol (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (ψ : ℝ → ℂ) (M Hψ α : ℝ)
    (hM : ∀ t, ‖ψ t‖ ≤ M) (hHψ : 0 ≤ Hψ) (hψH : ∀ s t, ‖ψ s - ψ t‖ ≤ Hψ * ‖gpt f s - gpt f t‖ ^ α)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ H, 0 ≤ H ∧ ∀ t τ, ‖ψ t * (arcDen f t : ℂ) - ψ τ * (arcDen f τ : ℂ)‖ ≤ H * |t - τ| ^ α := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine ⟨Hψ * (1 + B) ^ α * (1 + B) + M * ((2 + 2 * B) ^ (1 - α) * Lf ^ α), by positivity, ?_⟩
  intro t τ
  have hu := abs_nonneg (t - τ)
  have hg : ‖gpt f t - gpt f τ‖ ≤ (1 + B) * |t - τ| := by
    refine le_trans (norm_le_coords _) ?_
    simp only [PiLp.sub_apply, gpt0, gpt1]
    have := lip_of_deriv f hfd B hB t τ; linarith
  have hga : ‖gpt f t - gpt f τ‖ ^ α ≤ (1 + B) ^ α * |t - τ| ^ α := by
    rw [← Real.mul_rpow (by positivity) hu]
    exact Real.rpow_le_rpow (norm_nonneg _) hg hα0.le
  have hρ : |arcDen f t - arcDen f τ| ≤ (2 + 2 * B) ^ (1 - α) * Lf ^ α * |t - τ| ^ α := by
    have h1 : |arcDen f t - arcDen f τ| ≤ 2 + 2 * B := by
      have := arcDen_le f B hB t; have := arcDen_le f B hB τ
      rw [abs_le]; constructor <;> linarith
    have h2 : |arcDen f t - arcDen f τ| ≤ Lf * |t - τ| := le_trans (arcDen_lip f t τ) (hL t τ)
    have := min_interp _ _ _ α (abs_nonneg _) h1 h2 hα0.le hα1
    rw [Real.mul_rpow hLf hu, ← mul_assoc] at this; exact this
  have hat := arcDen_le f B hB t
  have e : ψ t * (arcDen f t : ℂ) - ψ τ * (arcDen f τ : ℂ) =
      (ψ t - ψ τ) * (arcDen f t : ℂ) + ψ τ * ((arcDen f t - arcDen f τ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hat.1,
    Real.norm_eq_abs]
  have hpa := Real.rpow_nonneg hu α
  have k1 : ‖ψ t - ψ τ‖ * arcDen f t ≤ Hψ * ((1 + B) ^ α * |t - τ| ^ α) * (1 + B) :=
    mul_le_mul (le_trans (hψH t τ) (mul_le_mul_of_nonneg_left hga hHψ)) hat.2 hat.1 (by positivity)
  have k2 : ‖ψ τ‖ * |arcDen f t - arcDen f τ| ≤ M * ((2 + 2 * B) ^ (1 - α) * Lf ^ α * |t - τ| ^ α) :=
    mul_le_mul (hM τ) hρ (abs_nonneg _) hM0
  calc _ ≤ Hψ * ((1 + B) ^ α * |t - τ| ^ α) * (1 + B) +
        M * ((2 + 2 * B) ^ (1 - α) * Lf ^ α * |t - τ| ^ α) := add_le_add k1 k2
    _ = _ := by ring

lemma K_shift_cont (f : ℝ → ℝ) (hf : Continuous f) (s u : ℝ) (hu : u ≠ 0) :
    ContinuousAt (fun σ => KP f σ (f σ) (σ + u)) s ∧
    ContinuousAt (fun σ => KQ f σ (f σ) (σ + u)) s := by
  have hg : gg f s (f s) (s + u) ≠ 0 := by
    unfold gg; have h1 := sq_pos_of_ne_zero hu
    have h2 : (s - (s + u)) ^ 2 = u ^ 2 := by ring
    have h3 := sq_nonneg (f s - f (s + u))
    rw [h2]; exact (by linarith : (0:ℝ) < u ^ 2 + (f s - f (s + u)) ^ 2).ne'
  unfold KP KQ
  unfold gg at hg ⊢
  exact ⟨ContinuousAt.div (by fun_prop) (by fun_prop) hg, ContinuousAt.div (by fun_prop) (by fun_prop) hg⟩

theorem lap_lim (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 < T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s))
    (he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝[>] 0)) (v : R2) :
    ∃ L, Tendsto (fun x : R2 => ∫ t in (-T)..T, W t * L0' (x - gpt f t) v) l (𝓝 L) := by
  have hf := hfd.continuous
  have he' : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if (1 : ℝ) = 1 then 𝓝[>] 0 else 𝓝[<] 0) := by
    rw [if_pos rfl]; exact he
  obtain ⟨LP, LQ, hJP, hJQ⟩ := J_lim f hfd hfc B Lf hB hL s T hT l hl 1 (Or.inl rfl) he'
  have hev := ev_ne f l 1 (Or.inl rfl) he'
  have he0 := he.mono_right nhdsWithin_le_nhds
  obtain ⟨LP', hP⟩ := priv_lim (KP f) f hf (KP_diff f) (fun p q t ht => KP_le f p q t ht)
    (fun σ t ht => (KPQ_contAt_t f hf σ (f σ) t ht).1)
    (fun p q hq => (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).1)
    W hWc H α hH hα0 hα1 hW s T hT (fun u hu => (K_shift_cont f hf s u hu).1) l hl hev he0 ⟨LP, hJP⟩
  obtain ⟨LQ', hQ⟩ := priv_lim (KQ f) f hf (KQ_diff f) (fun p q t ht => KQ_le f p q t ht)
    (fun σ t ht => (KPQ_contAt_t f hf σ (f σ) t ht).2)
    (fun p q hq => (KPQ_cont_t f hf p q (fun t => gg_pos_of_e f p q t hq)).2)
    W hWc H α hH hα0 hα1 hW s T hT (fun u hu => (K_shift_cont f hf s u hu).2) l hl hev he0 ⟨LQ, hJQ⟩
  refine ⟨_, (((hP.const_mul ((v 0 : ℝ) : ℂ)).add (hQ.const_mul ((v 1 : ℝ) : ℂ))).const_mul
    (-(1 / (2 * Real.pi)) : ℂ)).congr' ?_⟩
  filter_upwards [hev] with x hx
  have hg := fun t => gg_pos_of_e f (x 0) (x 1) t hx
  have cK := KPQ_cont_t f hf _ _ hg
  have cP : Continuous fun t => W t * ((KP f (x 0) (x 1) t : ℝ) : ℂ) :=
    hWc.mul (Complex.continuous_ofReal.comp cK.1)
  have cQ : Continuous fun t => W t * ((KQ f (x 0) (x 1) t : ℝ) : ℂ) :=
    hWc.mul (Complex.continuous_ofReal.comp cK.2)
  have hpt : ∀ t, W t * L0' (x - gpt f t) v = (-(1 / (2 * Real.pi)) : ℂ) *
      (((v 0 : ℝ) : ℂ) * (W t * ((KP f (x 0) (x 1) t : ℝ) : ℂ)) +
        ((v 1 : ℝ) : ℂ) * (W t * ((KQ f (x 0) (x 1) t : ℝ) : ℂ))) := fun t => by
    rw [L0'_apply, gg_eq]
    simp only [PiLp.sub_apply, gpt0, gpt1, KP, KQ]
    push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((cP.const_mul _).intervalIntegrable _ _) ((cQ.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma L0'v_cont (f : ℝ → ℝ) (hf : Continuous f) (x : R2) (hx : ∀ t, 0 < gg f (x 0) (x 1) t) (v : R2) :
    Continuous fun t => L0' (x - gpt f t) v := by
  have e : (fun t => L0' (x - gpt f t) v) = fun t =>
      (((-(1 / (2 * Real.pi)) * (((x 0 - t) * v 0 + (x 1 - f t) * v 1) / gg f (x 0) (x 1) t)) : ℝ) : ℂ) := by
    funext t; rw [L0'_apply, gg_eq]; simp only [PiLp.sub_apply, gpt0, gpt1]
  rw [e]
  exact Complex.continuous_ofReal.comp (continuous_const.mul ((by fun_prop : Continuous fun t =>
    (x 0 - t) * v 0 + (x 1 - f t) * v 1).div (gg_cont f _ _ hf) (fun t => (hx t).ne')))

lemma L0'v_contAt (f : ℝ → ℝ) (y z : R2) (hne : z ≠ y) (v : R2) :
    ContinuousAt (fun x : R2 => L0' (x - y) v) z := by
  have e : (fun x : R2 => L0' (x - y) v) = fun x =>
      (((-(1 / (2 * Real.pi)) * (((x - y) 0 * v 0 + (x - y) 1 * v 1) / ‖x - y‖ ^ 2)) : ℝ) : ℂ) := by
    funext x; rw [L0'_apply]
  rw [e]
  have h0 : Continuous fun x : R2 => (x - y) 0 := c0.comp (continuous_sub_right y)
  have h1 : Continuous fun x : R2 => (x - y) 1 := c1.comp (continuous_sub_right y)
  have hn : Continuous fun x : R2 => ‖x - y‖ ^ 2 := ((continuous_sub_right y).norm).pow 2
  have hz : ‖z - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
  exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
    (ContinuousAt.div (((h0.mul continuous_const).add (h1.mul continuous_const)).continuousAt)
      hn.continuousAt hz))

theorem sl_grad_lim (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (haf : a < finf f) (ψ : ℝ → ℂ)
    (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    ∃ L, Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x)
      (𝓝[Dplus f] (gpt f s)) (𝓝 L) := by
  set l := 𝓝[Dplus f] (gpt f s)
  have hl : l ≤ 𝓝 (gpt f s) := nhdsWithin_le_nhds
  have hfd := hf.1
  have hfc := hf.2.1
  have hf0 := hfd.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set T := |s| + 2
  have hT : |s| + 1 < T := by simp only [T]; linarith
  obtain ⟨r, hr, CH, Cd, hCH0, hCd0, hloc⟩ := N_local f hf k hk a haf s T le_rfl
  set M := holderNorm0 f α ψ
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hn_sup hψ 0)
  set Wt : ℝ → ℂ := fun t => ψ t * (arcDen f t : ℂ) with hWt
  have hWb : ∀ t, ‖Wt t‖ ≤ (1 + B) * M := fun t => by
    simp only [Wt]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (arcDen_le f B hB t).1]
    rw [mul_comm (1 + B)]
    exact mul_le_mul (hn_sup hψ t) (arcDen_le f B hB t).2 (arcDen_le f B hB t).1 hM0
  have hWc : Continuous Wt := hψ.1.mul (Complex.continuous_ofReal.comp (arcDen_cont f hfc))
  obtain ⟨H, hH, hW⟩ := W_hol f hfd B Lf hB hL ψ M M α (hn_sup hψ) hM0 (hn_hol hα0 hψ) hα0 hα1.le
  have he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun x : R2 => x 1 - f (x 0)) := c1.sub (hf0.comp c0)
      have := (hc.continuousAt (x := gpt f s)).tendsto.mono_left hl
      simpa [gpt0, gpt1] using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      show 0 < x 1 - f (x 0)
      have : f (x 0) < x 1 := hx
      linarith
  have hev : ∀ᶠ x in l, x ∈ Dplus f ∧ dist x (gpt f s) < r := by
    filter_upwards [self_mem_nhdsWithin, hl (Metric.ball_mem_nhds _ hr)] with x hx hx2
    exact ⟨hx, hx2⟩
  have hgpos : ∀ x ∈ Dplus f, ∀ t, 0 < gg f (x 0) (x 1) t := fun x hx t => by
    have : f (x 0) < x 1 := hx
    exact gg_pos_of_e f _ _ t (by linarith)
  have hxne : ∀ x ∈ Dplus f, ∀ t, x ≠ gpt f t := fun x hx t heq => by
    have := hgpos x hx t
    rw [← gg_eq, heq, sub_self, norm_zero] at this; simp at this
  suffices hv : ∀ v : R2, ∃ c, Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x v) l (𝓝 c) by
    obtain ⟨c0', h0⟩ := hv (EuclideanSpace.single 0 1)
    obtain ⟨c1', h1⟩ := hv (EuclideanSpace.single 1 1)
    exact clm_tendsto_basis _ l c0' c1' h0 h1
  intro v
  obtain ⟨LA, hA⟩ := lap_lim f hfd hfc B Lf hB hL Wt hWc H α hH hα0 hα1.le hW s T hT l hl he v
  set R : R2 → ℝ → ℂ := fun x t => Wt t * Nf f k a x t v -
    (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t with hR
  have hRlim : Tendsto (fun x => ∫ t, R x t) l (𝓝 (∫ t, R (gpt f s) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => (1 + B) * M * ‖v‖ * domD s T CH Cd t) ?_ ?_ ((domD_int s T CH Cd).const_mul _) ?_
    · filter_upwards [hev] with x hx
      obtain ⟨_, hFi⟩ := sl_hasF f hf k hk α a haf ψ hψ x hx.1
      have h1 := (hFi.apply_continuousLinearMap v).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t => Wt t * Nf f k a x t v) volume :=
        h1.congr (Eventually.of_forall fun t => by
          simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nf, Wt])
      exact h2.sub ((hWc.mul (L0'v_cont f hf0 x (hgpos x hx.1) v)).aestronglyMeasurable.indicator
        measurableSet_Icc)
    · filter_upwards [hev] with x hx
      obtain ⟨_, _, hin, hout⟩ := hloc x hx.2
      refine Eventually.of_forall (fun t => ?_)
      have hd0 : 0 ≤ (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      by_cases ht : t ∈ Icc (-T) T
      · have hR' : R x t = Wt t * (Nf f k a x t - L0' (x - gpt f t)) v := by
          simp only [R, indicator_of_mem ht, ContinuousLinearMap.sub_apply]; ring
        rw [hR', norm_mul]
        have hb := hin t (abs_le.2 ht) (hxne x hx.1 t)
        have h3 : ‖(Nf f k a x t - L0' (x - gpt f t)) v‖ ≤ CH * ‖v‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        have h4 : CH ≤ domD s T CH Cd t := by
          simp only [domD, indicator_of_mem ht]; nlinarith
        calc ‖Wt t‖ * ‖(Nf f k a x t - L0' (x - gpt f t)) v‖ ≤ ((1 + B) * M) * (CH * ‖v‖) :=
              mul_le_mul (hWb t) h3 (norm_nonneg _) (by positivity)
          _ ≤ (1 + B) * M * ‖v‖ * domD s T CH Cd t := by
              have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + B) * M * ‖v‖)
              nlinarith
      · have hR' : R x t = Wt t * Nf f k a x t v := by simp only [R, indicator_of_notMem ht, sub_zero]
        have htT : T < |t| := by
          by_contra hc; push_neg at hc; exact ht (abs_le.1 hc)
        rw [hR', norm_mul]
        have hb := hout t htT
        have h3 : ‖Nf f k a x t v‖ ≤ Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖v‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        have h4 : Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) ≤ domD s T CH Cd t := by
          simp only [domD, indicator_of_notMem ht]; linarith
        calc ‖Wt t‖ * ‖Nf f k a x t v‖ ≤ ((1 + B) * M) * (Cd * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖v‖) :=
              mul_le_mul (hWb t) h3 (norm_nonneg _) (by positivity)
          _ ≤ (1 + B) * M * ‖v‖ * domD s T CH Cd t := by
              have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + B) * M * ‖v‖)
              nlinarith
    · have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
      filter_upwards [hae] with t ht
      have hN := ((Nf_contAt f k hk a ha s t ht).clm_apply (continuousAt_const : ContinuousAt (fun _ : R2 => v) (gpt f s))).tendsto.mono_left hl
      have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact ht)
      have hL0 := (L0'v_contAt f (gpt f t) (gpt f s) hne v).tendsto.mono_left hl
      by_cases hti : t ∈ Icc (-T) T
      · simp only [R, indicator_of_mem hti]
        exact (hN.const_mul (Wt t)).sub (hL0.const_mul (Wt t))
      · simp only [R, indicator_of_notMem hti, sub_zero]
        exact hN.const_mul (Wt t)
  refine ⟨_, (hRlim.add hA).congr' ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨hF, hFi⟩ := sl_hasF f hf k hk α a haf ψ hψ x hx.1
  have hfd' : fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x =
      ∫ t, (ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x := hF.fderiv
  rw [hfd', ContinuousLinearMap.integral_apply hFi v]
  have hFv := hFi.apply_continuousLinearMap v
  have hind : Integrable ((Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((hWc.mul (L0'v_cont f hf0 x (hgpos x hx.1) v)).integrableOn_Icc)
  have hFv' : Integrable (fun t => Wt t * Nf f k a x t v) :=
    hFv.congr (Eventually.of_forall fun t => by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nf, Wt])
  have e1 : ∫ t, R x t = (∫ t, Wt t * Nf f k a x t v) -
      ∫ t, (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t :=
    integral_sub hFv' hind
  have e2 : ∫ t, (Icc (-T) T).indicator (fun t => Wt t * L0' (x - gpt f t) v) t =
      ∫ t in (-T)..T, Wt t * L0' (x - gpt f t) v := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by have := abs_nonneg s; simp only [T]; linarith)]
  have e3 : ∫ t, ((ψ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x) v =
      ∫ t, Wt t * Nf f k a x t v := by
    congr 1
  rw [e3, e1, e2]; ring

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma gpt_shift (f : ℝ → ℝ) (c u : ℝ) : gpt f (u + c) = gpt (fun t => f (t + c)) u + pt c 0 := by
  ext i; fin_cases i <;> simp [gpt, pt]

lemma refl_add (a c : ℝ) (y : R2) : refl a (y + pt c 0) = refl a y + pt c 0 := by
  ext i; fin_cases i <;> simp [RoughSurfaceScattering.refl, pt]

lemma Phi_shift (k : ℝ) (x y v : R2) : Phi k x (y + v) = Phi k (x - v) y := by
  unfold Phi; rw [show x - (y + v) = x - v - y by abel]

lemma Gimp_shift (k a σ c : ℝ) (x y : R2) :
    Gimp k a σ x (y + pt c 0) = Gimp k a σ (x - pt c 0) y := by
  unfold Gimp
  rw [refl_add, Phi_shift, Phi_shift, show x - (refl a y + pt c 0) = x - pt c 0 - refl a y by abel]

lemma deriv_shift (f : ℝ → ℝ) (c u : ℝ) : deriv (fun t => f (t + c)) u = deriv f (u + c) :=
  deriv_comp_add_const f c u

lemma arcDen_shift (f : ℝ → ℝ) (c u : ℝ) : arcDen (fun t => f (t + c)) u = arcDen f (u + c) := by
  unfold arcDen; rw [deriv_shift]

lemma normalUp_shift (f : ℝ → ℝ) (c u : ℝ) : normalUp (fun t => f (t + c)) u = normalUp f (u + c) := by
  unfold normalUp normal; rw [arcDen_shift, deriv_shift]

lemma sl_shift (f : ℝ → ℝ) (k a σ c : ℝ) (ψ : ℝ → ℂ) (x : R2) :
    singleLayer f k a σ ψ x =
      singleLayer (fun t => f (t + c)) k a σ (fun t => ψ (t + c)) (x - pt c 0) := by
  unfold singleLayer
  rw [← integral_add_right_eq_self _ c]
  congr 1; funext u
  rw [gpt_shift, Gimp_shift, arcDen_shift]

lemma dl_shift (f : ℝ → ℝ) (k a σ c : ℝ) (φ : ℝ → ℂ) (x : R2) :
    doubleLayer f k a σ φ x =
      doubleLayer (fun t => f (t + c)) k a σ (fun t => φ (t + c)) (x - pt c 0) := by
  unfold doubleLayer
  rw [← integral_add_right_eq_self _ c]
  congr 1; funext u
  rw [gpt_shift, arcDen_shift, normalUp_shift]
  congr 3
  have : (fun y => Gimp k a σ (x - pt c 0) y) = fun y => Gimp k a σ x (y + pt c 0) := by
    funext y; rw [Gimp_shift]
  rw [this, fderiv_comp_add_right]

lemma fderiv_shift (F G : R2 → ℂ) (v : R2) (h : ∀ x, F x = G (x - v)) (x : R2) :
    fderiv ℝ F x = fderiv ℝ G (x - v) := by
  have : F = fun x => G (x - v) := funext h
  rw [this]; simp_rw [sub_eq_add_neg]; rw [fderiv_comp_add_right]

lemma finf_shift (f : ℝ → ℝ) (c : ℝ) : finf (fun t => f (t + c)) = finf f := by
  unfold finf; exact (Equiv.addRight c).iInf_comp (g := f)

lemma fsup_shift (f : ℝ → ℝ) (c : ℝ) : fsup (fun t => f (t + c)) = fsup f := by
  unfold fsup; exact (Equiv.addRight c).iSup_comp (g := f)

lemma Dplus_shift (f : ℝ → ℝ) (c : ℝ) (x : R2) :
    x ∈ Dplus f ↔ x - pt c 0 ∈ Dplus (fun t => f (t + c)) := by
  show f (x 0) < x 1 ↔ f ((x - pt c 0) 0 + c) < (x - pt c 0) 1
  simp [pt]

lemma gpt_sub_shift (f : ℝ → ℝ) (c a b : ℝ) :
    gpt (fun t => f (t + c)) a - gpt (fun t => f (t + c)) b = gpt f (a + c) - gpt f (b + c) := by
  rw [gpt_shift, gpt_shift]; abel

lemma hn0_shift {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (α c : ℝ) (ψ : ℝ → E) :
    holderNorm0 (fun t => f (t + c)) α (fun t => ψ (t + c)) = holderNorm0 f α ψ := by
  unfold holderNorm0 supNormGam
  congr 1
  · exact (Equiv.addRight c).iSup_comp (g := fun s => ‖ψ s‖)
  · let e : {p : ℝ × ℝ // p.1 ≠ p.2} ≃ {p : ℝ × ℝ // p.1 ≠ p.2} :=
      Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.addRight c) (Equiv.addRight c)) (fun p => by simp)
    have := e.iSup_comp (g := fun p : {p : ℝ × ℝ // p.1 ≠ p.2} =>
      ‖ψ p.1.1 - ψ p.1.2‖ / ‖gpt f p.1.1 - gpt f p.1.2‖ ^ α)
    rw [← this]
    congr 1; funext p
    simp only [e, Equiv.subtypeEquiv_apply, Equiv.prodCongr_apply, Equiv.coe_addRight, Prod.map]
    rw [gpt_sub_shift]

lemma bc0_shift {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ) (α c : ℝ) (ψ : ℝ → E)
    (hψ : IsBC0AlphaGam f α ψ) : IsBC0AlphaGam (fun t => f (t + c)) α (fun t => ψ (t + c)) := by
  obtain ⟨h1, ⟨M, hM⟩, ⟨H, hH⟩⟩ := hψ
  refine ⟨h1.comp (continuous_add_const c), ⟨M, fun s => hM _⟩, ⟨H, fun s t => ?_⟩⟩
  rw [gpt_sub_shift]; exact hH _ _

lemma bc1_shift (f : ℝ → ℝ) (α c : ℝ) (hf : IsBC1Alpha α f) : IsBC1Alpha α (fun t => f (t + c)) := by
  obtain ⟨h1, h2, ⟨Bf, hBf⟩, ⟨B, hB⟩, ⟨L, hL⟩⟩ := hf
  refine ⟨h1.comp (differentiable_id.add_const c), ?_, ⟨Bf, fun t => hBf _⟩, ⟨B, fun t => ?_⟩,
    ⟨L, fun s t => ?_⟩⟩
  · have : deriv (fun t => f (t + c)) = fun u => deriv f (u + c) := funext (deriv_shift f c)
    rw [this]; exact h2.comp (continuous_add_const c)
  · rw [deriv_shift]; exact hB _
  · rw [deriv_shift, deriv_shift]; have := hL (s + c) (t + c); simpa using this

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

theorem grad_bound_u (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a R Bf B Lf δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) (hB0 : 0 ≤ B) (hBf0 : 0 ≤ Bf) :
    ∃ C, ∀ f : ℝ → ℝ, Differentiable ℝ f → Continuous (deriv f) → (∀ t, |f t| ≤ Bf) →
      (∀ t, |deriv f t| ≤ B) → (∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) →
      δ ≤ 2 * (finf f - a) →
      ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ Dplus f, ‖x‖ ≤ R →
      HasFDerivAt (singleLayer f k a 1 ψ) (fderiv ℝ (singleLayer f k a 1 ψ) x) x ∧
      ‖fderiv ℝ (singleLayer f k a 1 ψ) x‖ ≤ C * holderNorm0 f α ψ := by
  set T := TT R Bf with hTdef
  have hT : 2 * R + Bf + 2 = T := rfl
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
  intro f hfd hfc hBf hB hL hδf ψ hψ x hx hxR
  have hf : IsBC1Alpha 1 f := ⟨hfd, hfc, ⟨Bf, hBf⟩, ⟨B, hB⟩, ⟨Lf, fun s t => by
    simpa [Real.rpow_one] using hL s t⟩⟩
  have hfinf : ∀ t, finf f ≤ f t := fun t =>
    ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t
  have ha : a < finf f := by linarith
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
          rw [r3]; linarith [hfinf t, hfinf (x 0)]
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

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma far_value_u (k : ℝ) (hk : 0 < k) (α a Bf B Hh : ℝ) (hHa : a < Hh) :
    ∃ C, ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ Bf) → (∀ t, |deriv f t| ≤ B) → a < finf f →
      ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x : R2, x 1 = Hh →
      (∀ t, 1 ≤ ‖x - gpt f t‖) →
      ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ := by
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (max Hh Bf) 1 one_pos
  set wI := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hwI : Integrable fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  refine ⟨(1 + B) * max Cd 0 * wI, ?_⟩
  intro f hBf hB ha ψ hψ x hx1 hfar
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hfinf : ∀ t, finf f ≤ f t := fun t =>
    ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t
  set h := holderNorm0 f α ψ
  have hh : 0 ≤ h := le_trans (norm_nonneg _) (hn_sup hψ 0)
  have hxa : a < x 1 := hx1 ▸ hHa
  have hg : Integrable (fun t => (1 + B) * h * max Cd 0 * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ))) :=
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

set_option maxHeartbeats 1000000 in
lemma sl_strip_local (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a Bf B Lf δ h : ℝ)
    (hδ : 0 < δ) (hB0 : 0 ≤ B) (hBf0 : 0 ≤ Bf) :
    ∃ C, ∀ f : ℝ → ℝ, Differentiable ℝ f → Continuous (deriv f) → (∀ t, |f t| ≤ Bf) →
      (∀ t, |deriv f t| ≤ B) → (∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) →
      δ ≤ 2 * (finf f - a) →
      ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ Dplus f, x 0 = 0 → x 1 ≤ h →
      ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
      ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ := by
  set R := Bf + |h|
  have hR : 0 ≤ R := by positivity
  set Hh := R + Bf + 1 + |a|
  have hHa : a < Hh := by
    have := neg_abs_le a; have := le_abs_self a; simp only [Hh]; linarith
  obtain ⟨Cg, hCg⟩ := grad_bound_u k hk α hα0 hα1 a (2 * R + Hh) Bf B Lf δ (by positivity) hδ hB0 hBf0
  obtain ⟨Cv, hCv⟩ := far_value_u k hk α a Bf B Hh hHa
  set Cg' := max Cg 0
  set Cv' := max Cv 0
  refine ⟨Cg' + Cv' + Cg' * (Hh + R), ?_⟩
  intro f hfd hfc hBf hB hL hδf ψ hψ x hxD hx0' hxh
  have hfinf : ∀ t, finf f ≤ f t := fun t =>
    ciInf_le ⟨-Bf, by rintro _ ⟨s, rfl⟩; linarith [(abs_le.1 (hBf s)).1]⟩ t
  have haf : a < finf f := by linarith
  set hn := holderNorm0 f α ψ
  have hh : 0 ≤ hn := le_trans (norm_nonneg _) (hn_sup hψ 0)
  have hHh0 : 0 ≤ Hh := by positivity
  have hxq : f (x 0) < x 1 := hxD
  have hx1 : |x 1| ≤ R := by
    rw [abs_le]; have := (abs_le.1 (hBf (x 0))).1; have := le_abs_self h
    have := abs_nonneg h
    constructor <;> simp only [R] <;> linarith
  have hx0 : |x 0| ≤ R := by rw [hx0', abs_zero]; exact hR
  have hxR' : ‖x‖ ≤ R := by
    refine le_trans (norm_le_coords _) ?_; rw [hx0', abs_zero, zero_add]; exact hx1
  have hgrad : ∀ z ∈ Dplus f, ‖z‖ ≤ 2 * R + Hh →
      HasFDerivAt (singleLayer f k a 1 ψ) (fderiv ℝ (singleLayer f k a 1 ψ) z) z ∧
      ‖fderiv ℝ (singleLayer f k a 1 ψ) z‖ ≤ Cg' * hn := fun z hz hzR => by
    obtain ⟨h1, h2⟩ := hCg f hfd hfc hBf hB hL hδf ψ hψ z hz hzR
    exact ⟨h1, le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)⟩
  have hgx := hgrad x hxD (by linarith)
  have hfd' : ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ Cg' * hn := hgx.2
  refine ⟨?_, le_trans hfd' (by
    have h1 : 0 ≤ Cv' * hn := mul_nonneg (le_max_right _ _) hh
    have h2 : 0 ≤ Cg' * (Hh + R) * hn :=
      mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) hh
    nlinarith)⟩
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
  have hv := hCv f hBf hB haf ψ hψ x' x'1 hfar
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
    (f := singleLayer f k a 1 ψ) (f' := fderiv ℝ (singleLayer f k a 1 ψ)) (C := Cg' * hn)
    (fun z hz => (hgrad z (hseg z hz).1 (hseg z hz).2).1.hasFDerivWithinAt)
    (fun z hz => (hgrad z (hseg z hz).1 (hseg z hz).2).2)
    (left_mem_segment ℝ x x') (right_mem_segment ℝ x x')
  have hdist : ‖x' - x‖ ≤ Hh + R := by
    have : x' - x = (Hh - x 1) • e := by simp [x']
    rw [this, norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_eq_abs]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_nonneg hHh0]; linarith
  have hCg0 : 0 ≤ Cg' := le_max_right _ _
  have hv' : ‖singleLayer f k a 1 ψ x'‖ ≤ Cv' * hn :=
    le_trans hv (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
  calc ‖singleLayer f k a 1 ψ x‖ ≤ ‖singleLayer f k a 1 ψ x'‖ +
        ‖singleLayer f k a 1 ψ x' - singleLayer f k a 1 ψ x‖ := by
        have := norm_sub_le (singleLayer f k a 1 ψ x') (singleLayer f k a 1 ψ x' - singleLayer f k a 1 ψ x)
        rw [sub_sub_cancel] at this; exact this
    _ ≤ Cv' * hn + Cg' * hn * (Hh + R) := add_le_add hv' (le_trans hmv
        (mul_le_mul_of_nonneg_left hdist (by positivity)))
    _ ≤ _ := by nlinarith

theorem sl_strip (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (haf : a < finf f) (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
      ‖singleLayer f k a 1 ψ x‖ ≤ C ∧
      ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C := by
  obtain ⟨hfd, hfc, ⟨Bf, hBf⟩, ⟨B, hB⟩, ⟨Lf, hL1⟩⟩ := hf
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  obtain ⟨C, hC⟩ := sl_strip_local k hk α hα0 hα1 a Bf B Lf (2 * (finf f - a)) h
    (by linarith) hB0 hBf0
  refine ⟨C * holderNorm0 f α ψ, fun x hx hxh => ?_⟩
  set c := x 0
  set fc : ℝ → ℝ := fun t => f (t + c)
  have hfc' := bc1_shift f 1 c ⟨hfd, hfc, ⟨Bf, hBf⟩, ⟨B, hB⟩, ⟨Lf, hL1⟩⟩
  have hx' : x - pt c 0 ∈ Dplus fc := (Dplus_shift f c x).1 hx
  have hx0 : (x - pt c 0) 0 = 0 := by simp [pt, c]
  have hx1 : (x - pt c 0) 1 ≤ h := by simp [pt]; exact hxh
  have key := hC fc hfc'.1 hfc'.2.1 (fun t => hBf _) (fun t => by simp only [fc]; rw [deriv_shift]; exact hB _)
    (fun s t => by simp only [fc]; rw [deriv_shift, deriv_shift]; have := hL (s + c) (t + c); simpa using this)
    (by rw [finf_shift]) (fun t => ψ (t + c)) (bc0_shift f α c ψ hψ) _ hx' hx0 hx1
  rw [hn0_shift] at key
  have e1 := sl_shift f k a 1 c ψ x
  have e2 : fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x =
      fderiv ℝ (fun y => singleLayer fc k a 1 (fun t => ψ (t + c)) y) (x - pt c 0) :=
    fderiv_shift _ _ _ (fun y => sl_shift f k a 1 c ψ y) x
  rw [e1, e2]; exact key

end BB

open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

theorem sl_final (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f → ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ →
      (∀ s : ℝ, Tendsto (fun x => singleLayer f k a 1 ψ x)
        (𝓝[Dplus f] (gpt f s)) (𝓝 (singleLayer f k a 1 ψ (gpt f s)))) ∧
      (∀ s : ℝ, Tendsto (fun x => singleLayer f k a 1 ψ x)
        (𝓝[Dminus f] (gpt f s)) (𝓝 (singleLayer f k a 1 ψ (gpt f s)))) ∧
      Continuous (fun t => singleLayer f k a 1 ψ (gpt f t)) ∧
      (∀ x ∈ Dplus f, DifferentiableAt ℝ (fun y => singleLayer f k a 1 ψ y) x) ∧
      (∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
        Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x)
          (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) ∧
      (∀ h : ℝ, fsup f < h → ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
        ‖singleLayer f k a 1 ψ x‖ ≤ C ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C) := by
  intro haf ψ hψ
  obtain ⟨M, hM⟩ := hψ.2.1
  have hc := fun s => sl_contAt f hf k hk a haf ψ hψ.1 M hM s
  refine ⟨fun s => (hc s).tendsto.mono_left nhdsWithin_le_nhds,
    fun s => (hc s).tendsto.mono_left nhdsWithin_le_nhds,
    continuous_iff_continuousAt.2 (fun s => by
      have h3 := ContinuousAt.comp (g := singleLayer f k a 1 ψ) (f := gpt f) (hc s)
        (gpt_cont f hf.1.continuous).continuousAt
      exact h3),
    fun x hx => (sl_hasF f hf k hk α a haf ψ hψ x hx).1.differentiableAt, ?_,
    fun h _ => sl_strip f hf k hk α hα0 hα1 a haf ψ hψ h⟩
  have hlim := fun s => sl_grad_lim f hf k hk α hα0 hα1 a ha haf ψ hψ s
  set g : ℝ → (R2 →L[ℝ] ℂ) := fun s => limUnder (𝓝[Dplus f] (gpt f s))
    (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x)
  have hg : ∀ s, Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x)
      (𝓝[Dplus f] (gpt f s)) (𝓝 (g s)) := fun s => by
    have := closure_Dplus f s
    obtain ⟨L, hL⟩ := hlim s
    exact tendsto_nhds_limUnder ⟨L, hL⟩
  exact ⟨g, lim_cont f hf.1.continuous _ g hg, hg⟩

end BB


open MeasureTheory Set Metric Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f → ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ →
      (∀ s : ℝ, Tendsto (fun x => singleLayer f k a 1 ψ x)
        (𝓝[Dplus f] (gpt f s)) (𝓝 (singleLayer f k a 1 ψ (gpt f s)))) ∧
      (∀ s : ℝ, Tendsto (fun x => singleLayer f k a 1 ψ x)
        (𝓝[Dminus f] (gpt f s)) (𝓝 (singleLayer f k a 1 ψ (gpt f s)))) ∧
      Continuous (fun t => singleLayer f k a 1 ψ (gpt f t)) ∧
      (∀ x ∈ Dplus f, DifferentiableAt ℝ (fun y => singleLayer f k a 1 ψ y) x) ∧
      (∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
        Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x)
          (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) ∧
      (∀ h : ℝ, fsup f < h → ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
        ‖singleLayer f k a 1 ψ x‖ ≤ C ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C) :=
  BB.sl_final f hf k hk α hα0 hα1 a ha
