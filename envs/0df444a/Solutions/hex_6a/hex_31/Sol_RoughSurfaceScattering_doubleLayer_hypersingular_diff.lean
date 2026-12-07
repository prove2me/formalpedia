-- Prove2me | solution 1 for RoughSurfaceScattering.doubleLayer_hypersingular_diff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:35:15.091342+00:00
-- url     : https://prove2.me/submissions/09eaf85f-5f3d-435c-bee8-6e1f3195f381

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d0.hex_7e.Thm_RoughSurfaceScattering_impedance_kernel_bounds
import Theorems.hex_55.hex_b8.Thm_RoughSurfaceScattering_impedance_kernel_regularity_upper
import Theorems.hex_f8.hex_c5.Thm_RoughSurfaceScattering_Gimp_offdiag_decay
import Theorems.hex_b7.hex_ad.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2_upper
import Theorems.hex_ce.hex_12.Thm_RoughSurfaceScattering_Gimp_contDiffAt_offdiag
import Theorems.hex_fa.hex_53.Thm_RoughSurfaceScattering_upper_double_layer_boundary_behaviour
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
section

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

end

section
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

end

section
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

end SLN

end

section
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

end SLN

end

section
open MeasureTheory Set intervalIntegral

namespace SLN

def gg (f : ℝ → ℝ) (p q t : ℝ) : ℝ := (p - t) ^ 2 + (q - f t) ^ 2

lemma gg_hasDeriv (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (p q t : ℝ) :
    HasDerivAt (gg f p q) (-2 * ((p - t) + (q - f t) * deriv f t)) t := by
  unfold gg
  have h1 := (hasDerivAt_pow 2 (p - t)).comp t ((hasDerivAt_id t).const_sub p)
  have h2 := (hasDerivAt_pow 2 (q - f t)).comp t ((hfd t).hasDerivAt.const_sub q)
  refine (h1.add h2).congr_deriv ?_
  simp only [id, Nat.cast_ofNat]; ring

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

end

section
open MeasureTheory Set intervalIntegral

namespace SLN

section
variable (f : ℝ → ℝ) (p q : ℝ)

lemma gg_cont (hf : Continuous f) : Continuous (gg f p q) := by unfold gg; fun_prop

variable {f p q}

end

lemma Lf_nonneg {f : ℝ → ℝ} {Lf : ℝ} (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) :
    0 ≤ Lf := by
  have h3 := hL 0 1; have h4 := abs_nonneg (deriv f 0 - deriv f 1); norm_num at h3; linarith

section
variable {f : ℝ → ℝ} {p q : ℝ}

end

end SLN

end

section
open MeasureTheory Set intervalIntegral

namespace SLN

section
variable {f : ℝ → ℝ} {p q : ℝ}

end

end SLN

end

section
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

lemma L0'_apply (z v : R2) :
    L0' z v = ((-(1 / (2 * Real.pi)) * ((z 0 * v 0 + z 1 * v 1) / ‖z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [L0', ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, Complex.ofRealCLM_apply]
  congr 1
  rw [show @inner ℝ R2 _ z v = z 0 * v 0 + z 1 * v 1 by
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring]
  ring

lemma arcDen_le (f : ℝ → ℝ) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (t : ℝ) :
    0 ≤ arcDen f t ∧ arcDen f t ≤ 1 + B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold arcDen
  rw [Real.sqrt_le_left (by linarith)]
  have := hB t
  nlinarith [sq_abs (deriv f t), abs_nonneg (deriv f t)]

end SLN

end

section
open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

end SLN

end

section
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

end SLN

end

section
open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma refl_gpt (f : ℝ → ℝ) (a t : ℝ) : refl a (gpt f t) = pt t (2 * a - f t) := by
  simp only [RoughSurfaceScattering.refl, gpt0, gpt1]

end SLN

end

section
open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

lemma norm_le_coords (z : R2) : ‖z‖ ≤ |z 0| + |z 1| := by
  have h := nsq z
  have h' : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
    rw [h]; nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), sq_abs (z 0), sq_abs (z 1)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h'

end SLN

end

section
open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace SLN

end SLN

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end DLN

end

section
open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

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

end DLN

end

section
open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

end

section
open MeasureTheory Set Metric RoughSurfaceScattering GCD

namespace DLN
open SLN

end DLN

end

section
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

end BB

end

section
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

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma ae_ne0 : ∀ᵐ u : ℝ, u ≠ 0 := ae_iff.2 (by simp)

lemma gpt_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (gpt f) := by unfold gpt pt; fun_prop

lemma refl_gpt1 (f : ℝ → ℝ) (a : ℝ) (x : R2) (t : ℝ) :
    (x - refl a (gpt f t)) 1 = x 1 + f t - 2 * a := by rw [refl_gpt]; simp [pt]; ring

lemma gpt_ne (f : ℝ → ℝ) (x : R2) (t : ℝ) (ht : t ≠ x 0) : x ≠ gpt f t := fun h => by
  apply ht; rw [h, gpt0]

end BB

end

section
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

end

section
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

end BB

end

section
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

end

section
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

end

section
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

end

section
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

lemma fy_eq (k a : ℝ) (x y0 : R2) :
    fderiv ℝ (fun y => Gimp k a 1 x y) y0 = fderiv ℝ (fun z => Gimp k a 1 z x) y0 := by
  congr 1; funext y; exact Gimp_symm k a x y

lemma normalUp0 (f : ℝ → ℝ) (t : ℝ) : normalUp f t 0 = -((arcDen f t)⁻¹ * deriv f t) := by
  simp [normalUp, normal, pt]
lemma normalUp1 (f : ℝ → ℝ) (t : ℝ) : normalUp f t 1 = (arcDen f t)⁻¹ := by
  simp [normalUp, normal, pt]

lemma arcDen_pos (f : ℝ → ℝ) (t : ℝ) : 0 < arcDen f t := by
  unfold arcDen; exact Real.sqrt_pos.2 (by positivity)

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

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- double-layer kernel -/
noncomputable def K1 (f : ℝ → ℝ) (k a : ℝ) (x : R2) (t : ℝ) : ℂ :=
  fderiv ℝ (fun y => Gimp k a 1 x y) (gpt f t) (normalUp f t)

lemma normalUp_cont (f : ℝ → ℝ) (hfc : Continuous (deriv f)) : Continuous (normalUp f) := by
  have hA := arcDen_cont f hfc
  have hinv : Continuous fun t => (arcDen f t)⁻¹ := hA.inv₀ (fun t => (arcDen_pos f t).ne')
  unfold normalUp normal pt; fun_prop

lemma decay_shift (x0 s t : ℝ) (h : |x0 - s| < 1) :
    (1 + |x0 - t|) ^ (-(3 / 2 : ℝ)) ≤ 2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
  have h1 : (1 + |s - t|) / 2 ≤ 1 + |x0 - t| := by
    have := abs_sub_le s x0 t; rw [abs_sub_comm s x0] at this; linarith [abs_nonneg (x0 - t)]
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
  refine le_trans h2 (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num)]
  field_simp

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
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

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma refl_gpt0 (f : ℝ → ℝ) (a : ℝ) (x : R2) (t : ℝ) :
    (x - refl a (gpt f t)) 0 = x 0 - t := by rw [refl_gpt]; simp [pt]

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

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma off_ne (f : ℝ → ℝ) (z : R2) (hz : z 1 ≠ f (z 0)) (t : ℝ) : z ≠ gpt f t := fun h => by
  apply hz; rw [h, gpt0, gpt1]

lemma off_open (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
    IsOpen {z : R2 | a < z 1 ∧ z 1 ≠ f (z 0)} :=
  (isOpen_lt continuous_const c1).inter (isOpen_ne_fun c1 (hf.comp c0))

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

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

end

section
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

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

theorem lap_lim_s (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 < T)
    (l : Filter R2) [l.IsCountablyGenerated] (hl : l ≤ 𝓝 (gpt f s))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (he' : Tendsto (fun x : R2 => x 1 - f (x 0)) l (if σ = 1 then 𝓝[>] 0 else 𝓝[<] 0)) (v : R2) :
    ∃ L, Tendsto (fun x : R2 => ∫ t in (-T)..T, W t * L0' (x - gpt f t) v) l (𝓝 L) := by
  have hf := hfd.continuous
  obtain ⟨LP, LQ, hJP, hJQ⟩ := J_lim f hfd hfc B Lf hB hL s T hT l hl σ hσ he'
  have hev := ev_ne f l σ hσ he'
  have he0 : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝 0) := by
    split_ifs at he' <;> exact he'.mono_right nhdsWithin_le_nhds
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

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- The point at signed distance `h` from `γ(s)` along the upward unit normal. -/
noncomputable def xr (f : ℝ → ℝ) (s h : ℝ) : R2 := gpt f s + h • normalUp f s

lemma arcDen_ge1 (f : ℝ → ℝ) (s : ℝ) : 1 ≤ arcDen f s := by
  unfold arcDen; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (deriv f s)]

lemma xr0 (f : ℝ → ℝ) (s h : ℝ) : xr f s h 0 = s - h * ((arcDen f s)⁻¹ * deriv f s) := by
  simp only [xr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gpt0, normalUp0]; ring

lemma xr1 (f : ℝ → ℝ) (s h : ℝ) : xr f s h 1 = f s + h * (arcDen f s)⁻¹ := by
  simp only [xr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gpt1, normalUp1]

lemma xr_zero (f : ℝ → ℝ) (s : ℝ) : xr f s 0 = gpt f s := by simp [xr]

lemma xr_cont (f : ℝ → ℝ) (s : ℝ) : Continuous (xr f s) := by
  unfold xr; fun_prop

section
variable (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
  (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)

include hB in
lemma dN_le (s : ℝ) : |(arcDen f s)⁻¹ * deriv f s| ≤ B := by
  have h1 := arcDen_ge1 f s
  rw [abs_mul, abs_inv, abs_of_pos (by linarith : 0 < arcDen f s)]
  calc (arcDen f s)⁻¹ * |deriv f s| ≤ 1 * |deriv f s| :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (abs_nonneg _)
    _ ≤ B := by rw [one_mul]; exact hB s

include hfd hB hL in
lemma ray_sep (s : ℝ) : ∃ h0 > 0, ∀ h, |h| ≤ h0 → ∀ t,
    |t - s| / (2 * (1 + B)) ≤ ‖xr f s h - gpt f t‖ := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  set ρ := 1 / (2 * (B * Lf + 1))
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ / (2 * (B + 1)), by positivity, fun h hh t => ?_⟩
  set z := xr f s h - gpt f t
  have hz0 : z 0 = s - h * ((arcDen f s)⁻¹ * deriv f s) - t := by
    simp only [z, PiLp.sub_apply, xr0, gpt0]
  have hz1 : z 1 = f s + h * (arcDen f s)⁻¹ - f t := by
    simp only [z, PiLp.sub_apply, xr1, gpt1]
  have hc := comp_le z
  have hd := hB s
  have hdN := dN_le f B hB s
  have hN1 := arcDen_ge1 f s
  have h1B : 0 < 1 + B := by linarith
  by_cases hts : |t - s| ≤ ρ
  · -- tangential projection
    set d := deriv f s
    have htay := tay_p f hfd Lf hL s t
    have hproj : z 0 + d * z 1 = (s - t) + d * (f s - f t) := by
      rw [hz0, hz1]
      have hN : arcDen f s ≠ 0 := by linarith
      field_simp; ring
    have hlow : |t - s| / 2 ≤ |z 0 + d * z 1| := by
      rw [hproj]
      set e := (f t - f s) - d * (t - s)
      have he : |e| ≤ Lf * (t - s) ^ 2 := htay
      have hrw : (s - t) + d * (f s - f t) = (s - t) * (1 + d ^ 2) - d * e := by simp only [e]; ring
      rw [hrw]
      have hde : |d * e| ≤ B * (Lf * (t - s) ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hd he (abs_nonneg _) hB0
      have hsq : (t - s) ^ 2 = |t - s| * |t - s| := by rw [← sq_abs, sq]
      have hq : B * (Lf * (t - s) ^ 2) ≤ |t - s| / 2 := by
        rw [hsq]
        have : B * Lf * |t - s| ≤ 1 / 2 := by
          calc B * Lf * |t - s| ≤ B * Lf * ρ := mul_le_mul_of_nonneg_left hts (by positivity)
            _ ≤ 1 / 2 := by
              simp only [ρ]; rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
        nlinarith [abs_nonneg (t - s)]
      have h2 : |(s - t) * (1 + d ^ 2)| ≥ |t - s| := by
        rw [abs_mul, abs_sub_comm, abs_of_pos (by positivity : (0:ℝ) < 1 + d ^ 2)]
        nlinarith [sq_nonneg d, abs_nonneg (t - s)]
      have := abs_sub_abs_le_abs_sub ((s - t) * (1 + d ^ 2)) (d * e)
      linarith
    have hup : |z 0 + d * z 1| ≤ (1 + B) * ‖z‖ := by
      calc |z 0 + d * z 1| ≤ |z 0| + |d| * |z 1| := by
            have := abs_add_le (z 0) (d * z 1); rw [abs_mul] at this; exact this
        _ ≤ ‖z‖ + B * ‖z‖ := add_le_add hc.1 (mul_le_mul hd hc.2 (abs_nonneg _) hB0)
        _ = (1 + B) * ‖z‖ := by ring
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg z]
  · push_neg at hts
    have hh' : |h| * B ≤ ρ / 2 := by
      have : |h| * B ≤ ρ / (2 * (B + 1)) * B := mul_le_mul_of_nonneg_right hh hB0
      have h2 : ρ / (2 * (B + 1)) * B ≤ ρ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hhd : |h * ((arcDen f s)⁻¹ * deriv f s)| ≤ ρ / 2 := by
      rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hdN (abs_nonneg _)) hh'
    have h3 : |t - s| / 2 ≤ |z 0| := by
      rw [hz0]
      have := abs_sub_abs_le_abs_sub (s - t) (h * ((arcDen f s)⁻¹ * deriv f s))
      rw [abs_sub_comm s t] at this
      have e : s - h * ((arcDen f s)⁻¹ * deriv f s) - t = s - t - h * ((arcDen f s)⁻¹ * deriv f s) := by ring
      rw [e]; linarith
    have h4 : |t - s| / (2 * (1 + B)) ≤ |t - s| / 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
    linarith [hc.1]

include hfd hB hL in
lemma ray_side (s : ℝ) : ∃ h1 > 0, ∀ h, |h| ≤ h1 →
    (0 < h → xr f s h ∈ Dplus f) ∧ (h < 0 → xr f s h ∈ Dminus f) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  refine ⟨1 / (2 * (Lf * B ^ 2 + 1)), by positivity, fun h hh => ?_⟩
  set N := arcDen f s
  set d := deriv f s
  have hN1 : 1 ≤ N := arcDen_ge1 f s
  have hNN : N * N = 1 + d ^ 2 := by
    simp only [N, d, arcDen]; rw [Real.mul_self_sqrt (by positivity)]
  set u := xr f s h 0
  have hu : u - s = -(h * (N⁻¹ * d)) := by simp only [u, xr0]; ring
  have htay := tay_p f hfd Lf hL s u
  rw [hu] at htay
  have hdN : |N⁻¹ * d| ≤ B := dN_le f B hB s
  have hsq : (-(h * (N⁻¹ * d))) ^ 2 ≤ h ^ 2 * B ^ 2 := by
    rw [neg_sq, mul_pow]
    exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdN 2)
      (sq_nonneg h)
  have hkey : f s + h * N⁻¹ - f u = h * N - (f u - f s - d * (-(h * (N⁻¹ * d)))) := by
    have hN : N ≠ 0 := by linarith
    have e1 : h * N - d * (h * (N⁻¹ * d)) - h * N⁻¹ = h * N⁻¹ * (N * N - d ^ 2 - 1) := by
      field_simp
    have e2 : h * N - d * (h * (N⁻¹ * d)) - h * N⁻¹ = 0 := by rw [e1, hNN]; ring
    linear_combination (-1 : ℝ) * e2
  have he := abs_le.1 htay
  have hh2 : h ^ 2 * (Lf * B ^ 2) ≤ |h| / 2 := by
    have h0 : |h| * (Lf * B ^ 2) ≤ 1 / 2 := by
      calc |h| * (Lf * B ^ 2) ≤ 1 / (2 * (Lf * B ^ 2 + 1)) * (Lf * B ^ 2) :=
            mul_le_mul_of_nonneg_right hh (by positivity)
        _ ≤ 1 / 2 := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [← sq_abs]; nlinarith [abs_nonneg h]
  have hLsq : Lf * (-(h * (N⁻¹ * d))) ^ 2 ≤ h ^ 2 * (Lf * B ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hLf]
  constructor
  · intro hpos
    show f (xr f s h 0) < xr f s h 1
    rw [xr1]
    have : 0 < f s + h * N⁻¹ - f u := by
      rw [hkey]; rw [abs_of_pos hpos] at hh2; nlinarith
    linarith
  · intro hneg
    show xr f s h 1 < f (xr f s h 0)
    rw [xr1]
    have : f s + h * N⁻¹ - f u < 0 := by
      rw [hkey]; rw [abs_of_neg hneg] at hh2; nlinarith
    linarith

include hfd hB hL in
lemma ray_tendsto (s : ℝ) :
    Tendsto (xr f s) (𝓝[>] 0) (𝓝[Dplus f] (gpt f s)) ∧
    Tendsto (xr f s) (𝓝[<] 0) (𝓝[Dminus f] (gpt f s)) := by
  obtain ⟨h1, hh1, hside⟩ := ray_side f hfd B Lf hB hL s
  have hc : Tendsto (xr f s) (𝓝 0) (𝓝 (gpt f s)) := by
    have := (xr_cont f s).tendsto 0; rwa [xr_zero] at this
  have hnb : ∀ᶠ h : ℝ in 𝓝 0, |h| ≤ h1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hh1] with h hh
    simpa [Real.dist_eq] using hh
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnb] with h hpos hh
    exact (hside h hh).1 hpos
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnb] with h hneg hh
    exact (hside h hh).2 hneg

include hL in
include hfd hL in
end

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma L0'_le (z w : R2) (hz : z ≠ 0) : ‖L0' z w‖ ≤ ‖w‖ / ‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  have h1 := L0'_norm z hz
  have h2 : 1 / (2 * Real.pi) / ‖z‖ ≤ 1 / ‖z‖ := by
    apply div_le_div_of_nonneg_right _ hp.le
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  calc ‖L0' z‖ * ‖w‖ ≤ 1 / ‖z‖ * ‖w‖ := mul_le_mul_of_nonneg_right (le_trans h1 h2) (norm_nonneg _)
    _ = ‖w‖ / ‖z‖ := by ring

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

/-- Lift `f` far from `s` so that it stays above `a` uniformly, keeping it unchanged near `s`. -/
lemma local_mod (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (a : ℝ) (ha : ∀ t, a < f t) (s : ℝ) :
    ∃ g : ℝ → ℝ, IsBC1Alpha 1 g ∧ (∀ t, |t - s| < 2 → g t = f t) ∧ (∀ t, a < g t) ∧
      a < finf g ∧ (∀ t, |t - s| < 2 → deriv g t = deriv f t) := by
  have hf0 := hf.1.continuous
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  let χ : ContDiffBump s := ⟨2, 3, by norm_num, by norm_num⟩
  have hχd := χ.contDiff (n := ⊤)
  obtain ⟨hχdiff, hχ'cd⟩ := contDiff_infty_iff_deriv.1 hχd
  obtain ⟨hχ'diff, hχ''cd⟩ := contDiff_infty_iff_deriv.1 hχ'cd
  have hcs : HasCompactSupport (χ : ℝ → ℝ) := χ.hasCompactSupport
  obtain ⟨B1, hB1⟩ := hχ'cd.continuous.bounded_above_of_compact_support hcs.deriv
  obtain ⟨B2, hB2⟩ := hχ''cd.continuous.bounded_above_of_compact_support hcs.deriv.deriv
  have hlip := lip_of_deriv (deriv χ) hχ'diff B2 (fun t => by simpa [Real.norm_eq_abs] using hB2 t)
  set C0 := Bf + |a| + 1
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hC0 : 0 ≤ C0 := by positivity
  set g : ℝ → ℝ := fun t => f t + C0 * (1 - χ t) with hg
  have hnear : ∀ t, |t - s| ≤ 2 → χ t = 1 := fun t ht =>
    χ.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq]; exact ht)
  have hfar : ∀ t, 3 ≤ |t - s| → χ t = 0 := fun t ht => by
    apply Function.notMem_support.1
    rw [χ.support_eq, mem_ball, Real.dist_eq, not_lt]; exact ht
  have h01 : ∀ t, 0 ≤ 1 - χ t ∧ 1 - χ t ≤ 1 := fun t => ⟨by linarith [χ.le_one (x := t)],
    by linarith [χ.nonneg (x := t)]⟩
  have hdg : ∀ t, HasDerivAt g (deriv f t + C0 * (0 - deriv χ t)) t := fun t =>
    (hf.1 t).hasDerivAt.add (((hasDerivAt_const t (1 : ℝ)).sub (hχdiff t).hasDerivAt).const_mul C0)
  have hdg' : deriv g = fun t => deriv f t + C0 * (0 - deriv χ t) := funext fun t => (hdg t).deriv
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : s - 3 ≤ s + 3))
    hf0.continuousOn
  set m := min (f t0) (|a| + 1)
  have hm : a < m := lt_min (ha t0) (by linarith [le_abs_self a])
  have hlow : ∀ t, m ≤ g t := fun t => by
    by_cases ht : |t - s| ≤ 3
    · have hti : t ∈ Icc (s - 3) (s + 3) := by
        constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
      have := hmin hti
      simp only [g]
      nlinarith [(h01 t).1, min_le_left (f t0) (|a| + 1), show f t0 ≤ f t from this]
    · push_neg at ht
      simp only [g, hfar t ht.le, sub_zero, mul_one]
      have := (abs_le.1 (hBf t)).1
      have : m ≤ |a| + 1 := min_le_right _ _
      simp only [C0]; linarith
  refine ⟨g, ⟨fun t => (hdg t).differentiableAt, ?_, ⟨Bf + C0, fun t => ?_⟩, ⟨B + C0 * B1, fun t => ?_⟩,
    ⟨Lf + C0 * B2, fun u v => ?_⟩⟩, fun t ht => ?_, fun t => lt_of_lt_of_le hm (hlow t), ?_, fun t ht => ?_⟩
  · rw [hdg']; exact hf.2.1.add (continuous_const.mul (continuous_const.sub hχ'cd.continuous))
  · simp only [g]
    have := hBf t
    have h1 : |C0 * (1 - χ t)| ≤ C0 := by
      rw [abs_mul, abs_of_nonneg hC0, abs_of_nonneg (h01 t).1]
      exact mul_le_of_le_one_right hC0 (h01 t).2
    exact le_trans (abs_add_le _ _) (by linarith)
  · rw [hdg']
    simp only
    have h1 : |C0 * (0 - deriv χ t)| ≤ C0 * B1 := by
      rw [abs_mul, abs_of_nonneg hC0, zero_sub, abs_neg]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB1 t) hC0
    exact le_trans (abs_add_le _ _) (by linarith [hB t])
  · rw [hdg', Real.rpow_one]
    simp only
    have h1 := hL1 u v
    rw [Real.rpow_one] at h1
    have h2 := hlip u v
    have e : deriv f u + C0 * (0 - deriv χ u) - (deriv f v + C0 * (0 - deriv χ v)) =
        (deriv f u - deriv f v) - C0 * (deriv χ u - deriv χ v) := by ring
    rw [e]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_of_nonneg hC0]
    nlinarith [mul_le_mul_of_nonneg_left h2 hC0]
  · simp only [g, hnear t ht.le, sub_self, mul_zero, add_zero]
  · exact lt_of_lt_of_le hm (le_ciInf hlow)
  · have hev : g =ᶠ[𝓝 t] f := by
      have ho : IsOpen {u : ℝ | |u - s| < 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [ho.mem_nhds ht] with u hu
      simp only [g, hnear u (le_of_lt hu), sub_self, mul_zero, add_zero]
    exact hev.deriv_eq

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma mixed_cont (g : E × F → G) (p0 : E × F) (hg : ContDiffAt ℝ 2 g p0) (n0 : F) :
    ContinuousAt (fun q : (E × F) × F =>
      fderiv ℝ (fun z => fderiv ℝ (fun y => g (z, y)) q.1.2 q.2) q.1.1) (p0, n0) := by
  set Ψ : (E × F) × F → (E →L[ℝ] G) := fun q =>
    (ContinuousLinearMap.apply ℝ G (ContinuousLinearMap.inr ℝ E F q.2)).comp
      ((fderiv ℝ (fderiv ℝ g) q.1).comp (ContinuousLinearMap.inl ℝ E F))
  have hev : ∀ᶠ p in 𝓝 p0, ContDiffAt ℝ 2 g p := hg.eventually (by simp)
  obtain ⟨V, hVsub', hVo, hpV⟩ := _root_.mem_nhds_iff.1 hev
  have hVsub : ∀ p ∈ V, ContDiffAt ℝ 2 g p := fun p hp => hVsub' hp
  have key : ∀ q : (E × F) × F, q.1 ∈ V →
      fderiv ℝ (fun z => fderiv ℝ (fun y => g (z, y)) q.1.2 q.2) q.1.1 = Ψ q := by
    rintro ⟨⟨z0, y0⟩, n⟩ hq
    simp only at hq ⊢
    have hzs : ∀ᶠ z in 𝓝 z0, (z, y0) ∈ V :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hVo.mem_nhds hq)
    have hloc : (fun z => fderiv ℝ (fun y => g (z, y)) y0 n) =ᶠ[𝓝 z0]
        fun z => fderiv ℝ g (z, y0) (ContinuousLinearMap.inr ℝ E F n) := by
      filter_upwards [hzs] with z hz
      have hd : DifferentiableAt ℝ g (z, y0) := (hVsub _ hz).differentiableAt (by norm_num)
      have h' : HasFDerivAt (fun y => g (z, y)) _ y0 :=
        hd.hasFDerivAt.comp y0 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z y0)
      rw [h'.fderiv]; rfl
    have hD : DifferentiableAt ℝ (fderiv ℝ g) (z0, y0) :=
      ((hVsub _ hq).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 := hD.hasFDerivAt.comp z0 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z0 y0)
    have h2 : HasFDerivAt (fun z => fderiv ℝ g (z, y0) (ContinuousLinearMap.inr ℝ E F n)) _ z0 :=
      h1.clm_apply (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E F n) z0)
    rw [hloc.fderiv_eq, h2.fderiv]
    ext v; simp [Ψ]
  have hc : ContinuousAt Ψ (p0, n0) := by
    have h0 : ContinuousAt (fun q : (E × F) × F => fderiv ℝ (fderiv ℝ g) q.1) (p0, n0) :=
      ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ g)) (f := Prod.fst)
        (((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt)
        continuous_fst.continuousAt
    have h1 : Continuous (fun q : (E × F) × F =>
        ContinuousLinearMap.apply ℝ G (ContinuousLinearMap.inr ℝ E F q.2)) :=
      (ContinuousLinearMap.apply ℝ G).continuous.comp
        ((ContinuousLinearMap.inr ℝ E F).continuous.comp continuous_snd)
    exact h1.continuousAt.clm_comp (h0.clm_comp continuousAt_const)
  refine hc.congr ?_
  filter_upwards [(continuous_fst.continuousAt (x := (p0, n0))).preimage_mem_nhds (hVo.mem_nhds hpV)]
    with q hq
  exact (key q hq).symm
end

lemma Gimp_cd2 (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y) (hw : 0 < (x - refl a y) 1) :
    ContDiffAt ℝ 2 (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (x, y) := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (Gimp_ev k hk a x y hxy hw)
  have c1 : ContDiffAt ℝ 2 (fun p : R2 × R2 => PhiZ k (p.1 - p.2)) (x, y) :=
    ContDiffAt.comp (g := PhiZ k) (f := fun p : R2 × R2 => p.1 - p.2) (x, y)
      ((contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)).of_le (by norm_num))
      (contDiff_fst.sub contDiff_snd).contDiffAt
  have c2 : ContDiffAt ℝ 2 (fun p : R2 × R2 => QQ k (p.1 - refl a p.2)) (x, y) :=
    ContDiffAt.comp (g := QQ k) (f := fun p : R2 × R2 => p.1 - refl a p.2) (x, y)
      (QQ_cd k hk _ hw) (contDiff_fst.sub ((contDiff_refl a).comp contDiff_snd)).contDiffAt
  exact c1.add c2

noncomputable def Mf (f : ℝ → ℝ) (k a : ℝ) (x : R2) (t : ℝ) : R2 →L[ℝ] ℂ :=
  fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) x

lemma Mf_shift_contAt (f : ℝ → ℝ) (hf : Continuous f) (hfc : Continuous (deriv f)) (k : ℝ)
    (hk : 0 < k) (a : ℝ) (ha : ∀ t, a < f t) (s u : ℝ) (hu : u ≠ 0) :
    ContinuousAt (fun x : R2 => Mf f k a x (x 0 + u)) (gpt f s) := by
  have hne : gpt f s ≠ gpt f (s + u) := gpt_ne f _ _ (by rw [gpt0]; intro h; apply hu; linarith)
  have hw : 0 < (gpt f s - refl a (gpt f (s + u))) 1 := by
    rw [refl_gpt1, gpt1]; linarith [ha s, ha (s + u)]
  have h := mixed_cont (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) _ (Gimp_cd2 k hk a _ _ hne hw)
    (normalUp f (s + u))
  have hin : ContinuousAt (fun x : R2 => ((x, gpt f (x 0 + u)), normalUp f (x 0 + u))) (gpt f s) := by
    have h0 : Continuous (fun x : R2 => x 0 + u) := c0.add continuous_const
    exact (continuous_id.prodMk ((gpt_cont f hf).comp h0)).prodMk
      ((normalUp_cont f hfc).comp h0) |>.continuousAt
  have h2 := ContinuousAt.comp_of_eq h hin (by simp [gpt0])
  exact h2

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def M0 (f : ℝ → ℝ) (x : R2) (t : ℝ) : R2 →L[ℝ] ℂ :=
  fderiv ℝ (fun x' => fderiv ℝ (fun y' => Phi 0 x' y') (gpt f t) (normalUp f t)) x

noncomputable def Rd (f : ℝ → ℝ) (k a T : ℝ) (φ : ℝ → ℂ) (v : R2) (x : R2) (t : ℝ) : ℂ :=
  φ t * (arcDen f t : ℂ) * Mf f k a x t v -
    (Icc (-T) T).indicator (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) t

lemma Rd_in (f : ℝ → ℝ) (k a T : ℝ) (φ : ℝ → ℂ) (v x : R2) (t : ℝ) (ht : t ∈ Icc (-T) T)
    (hx : x ≠ gpt f t) :
    Rd f k a T φ v x t = φ t * (arcDen f t : ℂ) * (Mf f k a x t - M0 f x t) v := by
  unfold Rd
  rw [indicator_of_mem ht, ← lap_bridge f x t hx v]
  simp only [M0, ContinuousLinearMap.sub_apply]; ring

lemma Rd_out (f : ℝ → ℝ) (k a T : ℝ) (φ : ℝ → ℂ) (v x : R2) (t : ℝ) (ht : t ∉ Icc (-T) T) :
    Rd f k a T φ v x t = φ t * (arcDen f t : ℂ) * Mf f k a x t v := by
  unfold Rd; rw [indicator_of_notMem ht, sub_zero]

set_option maxHeartbeats 1600000 in
lemma Rd_dom (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (a : ℝ) (ha : a < finf f)
    (s T : ℝ) (hT : |s| + 2 ≤ T) (φ : ℝ → ℂ) (M : ℝ) (hM0 : 0 ≤ M) (hφM : ∀ t, ‖φ t‖ ≤ M) :
    ∃ r0 > 0, ∃ A, ∀ x : R2, dist x (gpt f s) < r0 → ∀ v : R2, ‖v‖ ≤ 1 → ∀ u, u ≠ 0 →
      x ≠ gpt f (x 0 + u) → ‖Rd f k a T φ v x (x 0 + u)‖ ≤ A * domF u := by
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hBf0 : 0 ≤ Bf := le_trans (abs_nonneg _) (hBf 0)
  have hfm : ∀ t, finf f ≤ f t := finf_le f Bf hBf
  set δ := finf f - a
  have hδ : 0 < δ := by simp only [δ]; linarith
  set r0 := min 1 (δ / 2)
  have hr0 : 0 < r0 := lt_min one_pos (by linarith)
  set Z := 2 * T + 4 + 4 * Bf + 2 * |a|
  have hT0 : 0 ≤ T := by have := abs_nonneg s; linarith
  have hZ : 0 ≤ Z := by have := abs_nonneg a; simp only [Z]; linarith
  have hZ1 : 1 ≤ Z := by have := abs_nonneg a; simp only [Z]; linarith
  obtain ⟨K, hK⟩ := D2_bound k hk a δ Z hδ hZ
  obtain ⟨Cd, hCd⟩ := Gimp_offdiag_decay k hk a (Bf + 1) 1 one_pos
  set K' := max K 0
  set Cd' := max Cd 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hCd' : 0 ≤ Cd' := le_max_right _ _
  set P := (1 + 2 * T) ^ (3 / 2 : ℝ)
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨r0, hr0, M * (1 + B) * (K' * (1 + Z + 2) + K' * (1 + Z) * P + Cd'), ?_⟩
  intro x hx v hv u hu hne
  set t := x 0 + u
  have hxs : ‖x - gpt f s‖ < r0 := by rwa [← dist_eq_norm]
  have hx0 : |x 0 - s| < 1 := by
    have := (comp_le (x - gpt f s)).1; simp only [PiLp.sub_apply, gpt0] at this
    linarith [min_le_left 1 (δ / 2)]
  have hx1 : |x 1 - f s| < r0 := by
    have := (comp_le (x - gpt f s)).2; simp only [PiLp.sub_apply, gpt1] at this; linarith
  have hr2 : r0 ≤ δ / 2 := min_le_right _ _
  have hr1 : r0 ≤ 1 := min_le_left _ _
  have hxa : a < x 1 := by linarith [(abs_le.1 hx1.le).1, hfm s]
  have hxB : x 1 ≤ Bf + 1 := by linarith [(abs_le.1 hx1.le).2, (abs_le.1 (hBf s)).2]
  have hx1a : |x 1| ≤ Bf + 1 := by
    have := abs_sub_abs_le_abs_sub (x 1) (f s); linarith [hBf s]
  have hs1 : |x 0| ≤ |s| + 1 := by have := abs_sub_abs_le_abs_sub (x 0) s; linarith
  have hd0 : (x - gpt f t) 0 = -u := by simp [t, gpt0]
  have hdu : |u| ≤ ‖x - gpt f t‖ := by
    have := (comp_le (x - gpt f t)).1; rwa [hd0, abs_neg] at this
  have hA := arcDen_le f B hB t
  have hφρ : ‖φ t * (arcDen f t : ℂ)‖ ≤ M * (1 + B) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.1]
    exact mul_le_mul (hφM t) hA.2 hA.1 hM0
  have hpow : 0 ≤ (1 + |u|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hdn := domF_ge_far u
  have hdom : 0 ≤ domF u := le_trans hpow hdn
  by_cases htT : t ∈ Icc (-T) T
  · rw [Rd_in f k a T φ v x t htT hne, norm_mul]
    have htabs : |t| ≤ T := abs_le.2 htT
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
    have hb := hK x (gpt f t) (normalUp f t) hne n1 n2 n3 (le_of_eq (normalUp_norm f t))
    have hMv : ‖(Mf f k a x t - M0 f x t) v‖ ≤ K' * (1 + |Real.log ‖x - gpt f t‖|) := by
      refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      refine le_trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) ?_
      rw [mul_one]
      exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hup : 0 < |u| := abs_pos.2 hu
    have hlog : K' * (1 + |Real.log ‖x - gpt f t‖|) ≤
        (K' * (1 + Z + 2) + K' * (1 + Z) * P + Cd') * domF u := by
      rcases le_or_gt |u| 1 with hu1 | hu1
      · have hl := log_small _ u Z hup hu1 hdu n1
        have hd := domF_ge_near u hu1
        have hq : 0 ≤ |u| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
        calc K' * (1 + |Real.log ‖x - gpt f t‖|) ≤ K' * (1 + (Z + 2 * |u| ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (by linarith) hK'
          _ ≤ (K' * (1 + Z + 2)) * (1 + |u| ^ (-(1 / 2 : ℝ))) := by
              have : 0 ≤ K' * ((Z + 1) * |u| ^ (-(1 / 2 : ℝ))) := by positivity
              nlinarith
          _ ≤ (K' * (1 + Z + 2)) * domF u := mul_le_mul_of_nonneg_left hd (by positivity)
          _ ≤ _ := by
              have : 0 ≤ (K' * (1 + Z) * P + Cd') * domF u := by positivity
              nlinarith
      · have hr1' : 1 ≤ ‖x - gpt f t‖ := le_trans hu1.le hdu
        have hlr : |Real.log ‖x - gpt f t‖| ≤ Z := by
          rw [abs_of_nonneg (Real.log_nonneg hr1')]
          have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hr1'); linarith
        have huT : 1 + |u| ≤ 1 + 2 * T := by
          have : |u| ≤ |t| + |x 0| := by
            have h := abs_sub t (x 0); rwa [show t - x 0 = u by simp only [t]; ring] at h
          linarith
        have hPu : 1 ≤ P * (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
          have h1 : (1 + 2 * T) ^ (-(3 / 2 : ℝ)) ≤ (1 + |u|) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) huT (by norm_num)
          have h2 : P * (1 + 2 * T) ^ (-(3 / 2 : ℝ)) = 1 := by
            simp only [P]; rw [← Real.rpow_add (by linarith)]; norm_num
          have hP0 : 0 ≤ P := le_trans zero_le_one hP1
          nlinarith [mul_le_mul_of_nonneg_left h1 hP0]
        calc K' * (1 + |Real.log ‖x - gpt f t‖|) ≤ K' * (1 + Z) :=
              mul_le_mul_of_nonneg_left (by linarith) hK'
          _ ≤ K' * (1 + Z) * (P * (1 + |u|) ^ (-(3 / 2 : ℝ))) := by
              have : 0 ≤ K' * (1 + Z) := by positivity
              nlinarith
          _ ≤ K' * (1 + Z) * P * domF u := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hdn (by positivity)
          _ ≤ _ := by
              have : 0 ≤ (K' * (1 + Z + 2) + Cd') * domF u := by positivity
              nlinarith
    calc ‖φ t * (arcDen f t : ℂ)‖ * ‖(Mf f k a x t - M0 f x t) v‖ ≤
          (M * (1 + B)) * ((K' * (1 + Z + 2) + K' * (1 + Z) * P + Cd') * domF u) :=
          mul_le_mul hφρ (le_trans hMv hlog) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [Rd_out f k a T φ v x t htT, norm_mul]
    have htabs : T < |t| := by
      by_contra hc; push_neg at hc; exact htT (abs_le.1 hc)
    have hu1 : 1 ≤ |u| := by
      have : |t| ≤ |x 0| + |u| := by simp only [t]; exact abs_add_le _ _
      linarith
    have hfar : 1 ≤ ‖x - gpt f t‖ := le_trans hu1 hdu
    have hy1 : a < gpt f t 1 := by rw [gpt1]; linarith [hfm t]
    have hy2 : gpt f t 1 ≤ Bf + 1 := by rw [gpt1]; linarith [(abs_le.1 (hBf t)).2]
    have hC := (hCd x (gpt f t) hxa hxB hy1 hy2 hfar (normalUp f t)
      (le_of_eq (normalUp_norm f t))).2.2.2.2.1
    rw [gpt0, show x 0 - t = -u by simp [t], abs_neg] at hC
    have hMv : ‖Mf f k a x t v‖ ≤ Cd' * domF u := by
      refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
      refine le_trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) ?_
      rw [mul_one]
      exact le_trans hC (mul_le_mul (le_max_left _ _) hdn hpow hCd')
    calc ‖φ t * (arcDen f t : ℂ)‖ * ‖Mf f k a x t v‖ ≤ (M * (1 + B)) * (Cd' * domF u) :=
          mul_le_mul hφρ hMv (norm_nonneg _) (by positivity)
      _ ≤ _ := by
          have : 0 ≤ M * (1 + B) * ((K' * (1 + Z + 2) + K' * (1 + Z) * P) * domF u) := by positivity
          nlinarith

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma lap_shift_cont (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (v0 v1 u : ℝ)
    (hu : u ≠ 0) : Continuous (fun x : R2 => lap f (x 0) (x 1) v0 v1 (x 0 + u)) := by
  have hf := hfd.continuous
  have h0 := c0; have h1 := c1
  have hg : Continuous (fun x : R2 => gg f (x 0) (x 1) (x 0 + u)) := by unfold gg; fun_prop
  have hpos : ∀ x : R2, 0 < gg f (x 0) (x 1) (x 0 + u) := fun x => by
    unfold gg; have := sq_pos_of_ne_zero hu
    have e : (x 0 - (x 0 + u)) ^ 2 = u ^ 2 := by ring
    rw [e]; have := sq_nonneg (x 1 - f (x 0 + u)); linarith
  simp only [lap]
  refine Continuous.sub (Continuous.div (by fun_prop) hg (fun x => (hpos x).ne'))
    (Continuous.div (by fun_prop) (hg.pow 2) (fun x => (pow_pos (hpos x) 2).ne'))

theorem Rd_lim (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (a : ℝ)
    (ha : ∀ t, a < f t) (haf : a < finf f) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ)
    (s T : ℝ) (hT : |s| + 2 ≤ T) (v : R2) (hv : ‖v‖ ≤ 1) :
    Tendsto (fun x => ∫ t, Rd f k a T φ v x t) (𝓝[Dplus f] (gpt f s))
      (𝓝 (∫ t, Rd f k a T φ v (gpt f s) t)) := by
  set l := 𝓝[Dplus f] (gpt f s)
  have hl : l ≤ 𝓝 (gpt f s) := nhdsWithin_le_nhds
  have hfd := hf.1
  have hfc := hf.2.1
  have hf0 := hfd.continuous
  have hφc : Continuous φ := hφ.2.1.continuous
  obtain ⟨M, hM⟩ := hφ.1.2
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hAc := arcDen_cont f hfc
  obtain ⟨r0, hr0, A, hA⟩ := Rd_dom f hf k hk a haf s T hT φ M hM0 hM
  have hev : ∀ᶠ x in l, x ∈ Dplus f ∧ dist x (gpt f s) < r0 := by
    filter_upwards [self_mem_nhdsWithin, hl (Metric.ball_mem_nhds _ hr0)] with x hx hx2
    exact ⟨hx, hx2⟩
  have hgpos : ∀ x ∈ Dplus f, ∀ t, 0 < gg f (x 0) (x 1) t := fun x hx t => by
    have : f (x 0) < x 1 := hx
    exact gg_pos_of_e f _ _ t (by linarith)
  have hxne : ∀ x ∈ Dplus f, ∀ t, x ≠ gpt f t := fun x hx t heq => by
    have := hgpos x hx t
    rw [← gg_eq, heq, sub_self, norm_zero] at this; simp at this
  refine shift_tendsto (Rd f k a T φ v) (fun x => x 0) s (Rd f k a T φ v (gpt f s))
    (fun u => A * domF u) ?_ ?_ (domF_int.const_mul _) ?_
  · filter_upwards [hev] with x hx
    obtain ⟨_, hFi⟩ := dl_hasF f hf k hk α a haf φ hφ x hx.1
    have h1 := (hFi.apply_continuousLinearMap v).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun t => φ t * (arcDen f t : ℂ) * Mf f k a x t v) volume :=
      h1.congr (Eventually.of_forall fun t => by
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Mf])
    have h3 : Continuous (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) :=
      hφc.mul (Complex.continuous_ofReal.comp (continuous_const.mul
        (lap_cont f hfd hfc _ _ _ _ (hgpos x hx.1))))
    exact h2.sub (h3.aestronglyMeasurable.indicator measurableSet_Icc)
  · filter_upwards [hev] with x hx
    filter_upwards [ae_ne0] with u hu
    exact hA x hx.2 v hv u hu (hxne x hx.1 _)
  · have hT1 : ∀ᵐ u : ℝ, u ≠ T - s := ae_iff.2 (by simp)
    have hT2 : ∀ᵐ u : ℝ, u ≠ -T - s := ae_iff.2 (by simp)
    filter_upwards [ae_ne0, hT1, hT2] with u hu hu1 hu2
    have h0 : Continuous (fun x : R2 => x 0 + u) := c0.add continuous_const
    have hterm1 : ContinuousAt (fun x : R2 => φ (x 0 + u) * (arcDen f (x 0 + u) : ℂ) *
        Mf f k a x (x 0 + u) v) (gpt f s) :=
      (((hφc.comp h0).mul (Complex.continuous_ofReal.comp (hAc.comp h0))).continuousAt).mul
        ((Mf_shift_contAt f hf0 hfc k hk a ha s u hu).clm_apply continuousAt_const)
    have hterm2 : ContinuousAt (fun x : R2 => φ (x 0 + u) *
        ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) (x 0 + u) : ℝ) : ℂ)) (gpt f s) :=
      ((hφc.comp h0).mul (Complex.continuous_ofReal.comp (continuous_const.mul
        (lap_shift_cont f hfd hfc (v 0) (v 1) u hu)))).continuousAt
    have hx0 : Tendsto (fun x : R2 => x 0 + u) l (𝓝 (s + u)) := by
      have := (h0.continuousAt (x := gpt f s)).tendsto.mono_left hl
      simpa [gpt0] using this
    have hsT : |s + u| ≠ T := by
      intro h; rcases abs_eq (by linarith [abs_nonneg s] : (0:ℝ) ≤ T) |>.1 h with h' | h'
      · exact hu1 (by linarith)
      · exact hu2 (by linarith)
    rcases lt_or_gt_of_ne hsT with hlt | hgt
    · have hin : s + u ∈ Ioo (-T) T := abs_lt.1 hlt
      have hev2 : ∀ᶠ x in l, x 0 + u ∈ Ioo (-T) T := hx0.eventually (isOpen_Ioo.mem_nhds hin)
      have hlim := ((hterm1.sub hterm2).tendsto.mono_left hl)
      simp only [gpt0] at hlim
      have e0 : Rd f k a T φ v (gpt f s) (s + u) = φ (s + u) * (arcDen f (s + u) : ℂ) *
          Mf f k a (gpt f s) (s + u) v - φ (s + u) * ((1 / (2 * Real.pi) *
            lap f (gpt f s 0) (gpt f s 1) (v 0) (v 1) (s + u) : ℝ) : ℂ) := by
        unfold Rd; rw [indicator_of_mem (Ioo_subset_Icc_self hin)]
      rw [e0]
      refine hlim.congr' ?_
      filter_upwards [hev2] with x hx
      unfold Rd; rw [indicator_of_mem (Ioo_subset_Icc_self hx)]; rfl
    · have hout : s + u ∈ (Icc (-T) T)ᶜ := by
        intro h; have := abs_le.2 h; linarith
      have hev2 : ∀ᶠ x in l, x 0 + u ∈ (Icc (-T) T)ᶜ :=
        hx0.eventually (isClosed_Icc.isOpen_compl.mem_nhds hout)
      have hlim := hterm1.tendsto.mono_left hl
      simp only [gpt0] at hlim
      rw [Rd_out f k a T φ v _ _ hout]
      refine hlim.congr' ?_
      filter_upwards [hev2] with x hx
      rw [Rd_out f k a T φ v _ _ hx]

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma dphi_hol (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (α : ℝ) (φ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) :
    ∃ H, 0 ≤ H ∧ ∀ t τ, ‖deriv φ t - deriv φ τ‖ ≤ H * |t - τ| ^ α := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf := Lf_nonneg hL
  set h := holderNorm1 f α φ
  have hh := hn1_nonneg hφ
  set A1 := (1 + B ^ 2) * h * (1 + B) ^ α
  set A2 := 2 * B * Lf * h
  set A3 := (1 + B ^ 2) * h
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  refine ⟨A1 + A2 + 2 * A3, by positivity, fun t τ => ?_⟩
  have hu := abs_nonneg (t - τ)
  have hd := deriv_hol hφ hα0 B Lf hB hL t τ
  have hg : ‖gpt f t - gpt f τ‖ ^ α ≤ (1 + B) ^ α * |t - τ| ^ α := by
    rw [← Real.mul_rpow (by positivity) hu]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα0.le
    refine le_trans (norm_le_coords _) ?_
    simp only [PiLp.sub_apply, gpt0, gpt1]
    have := lip_of_deriv f hfd B hB t τ; linarith
  have hX1 : ‖deriv φ t - deriv φ τ‖ ≤ A1 * |t - τ| ^ α + A2 * |t - τ| := by
    have : (1 + B ^ 2) * h * ‖gpt f t - gpt f τ‖ ^ α ≤ A1 * |t - τ| ^ α := by
      simp only [A1]; rw [mul_assoc _ ((1 + B) ^ α)]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    simp only [A2]; linarith
  have hX2 : ‖deriv φ t - deriv φ τ‖ ≤ 2 * A3 := by
    have := norm_sub_le (deriv φ t) (deriv φ τ)
    have := deriv_bd hφ B hB t; have := deriv_bd hφ B hB τ
    simp only [A3]; linarith
  have hpa := Real.rpow_nonneg hu α
  rcases le_or_gt |t - τ| 1 with h1 | h1
  · have hle : |t - τ| ≤ |t - τ| ^ α := by
      rcases eq_or_lt_of_le hu with h0 | h0
      · rw [← h0]; exact le_refl _ |>.trans (by rw [Real.zero_rpow hα0.ne'])
      · have := Real.rpow_le_rpow_of_exponent_ge h0 h1 hα1
        rwa [Real.rpow_one] at this
    nlinarith
  · have h1' : 1 ≤ |t - τ| ^ α := Real.one_le_rpow h1.le hα0.le
    nlinarith

lemma Phv_L0' (f : ℝ → ℝ) (x : R2) (t : ℝ) (v : R2) :
    ((Phv f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ) =
      (-(2 * Real.pi) : ℂ) * L0' (x - gpt f t) (pt (v 1) (-(v 0))) := by
  rw [L0'_apply, gg_eq]
  simp only [PiLp.sub_apply, gpt0, gpt1, pt, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Phv]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast; field_simp; ring

theorem dl_grad_lim (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (haf : a < finf f) (φ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (s : ℝ) :
    ∃ L, Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x)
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
  have hφc : Continuous φ := hφ.2.1.continuous
  have hdφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t => (hφ.2.1 t).hasDerivAt
  have hdφc := deriv_cont hφ hfc
  set T := |s| + 2
  have hT : |s| + 1 < T := by simp only [T]; linarith
  obtain ⟨H, hH, hW⟩ := dphi_hol f hfd α φ hφ hα0 hα1.le B Lf hB hL
  have he : Tendsto (fun x : R2 => x 1 - f (x 0)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun x : R2 => x 1 - f (x 0)) := c1.sub (hf0.comp c0)
      have := (hc.continuousAt (x := gpt f s)).tendsto.mono_left hl
      simpa [gpt0, gpt1] using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      show 0 < x 1 - f (x 0)
      have : f (x 0) < x 1 := hx
      linarith
  have hgpos : ∀ x ∈ Dplus f, ∀ t, 0 < gg f (x 0) (x 1) t := fun x hx t => by
    have : f (x 0) < x 1 := hx
    exact gg_pos_of_e f _ _ t (by linarith)
  have hev : ∀ᶠ x in l, x ∈ Dplus f := self_mem_nhdsWithin
  suffices hv : ∀ v : R2, ‖v‖ ≤ 1 → ∃ c,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x v) l (𝓝 c) by
    obtain ⟨c0', h0⟩ := hv (EuclideanSpace.single 0 1) (by simp)
    obtain ⟨c1', h1⟩ := hv (EuclideanSpace.single 1 1) (by simp)
    exact clm_tendsto_basis _ l c0' c1' h0 h1
  intro v hv
  have hR := Rd_lim f hf k hk α a ha haf φ hφ s T le_rfl v hv
  obtain ⟨LA, hA⟩ := lap_lim f hfd hfc B Lf hB hL (deriv φ) hdφc H α hH hα0 hα1.le hW s T hT l hl he
    (pt (v 1) (-(v 0)))
  have hPc : ∀ b, b ≠ s → ContinuousAt (fun x : R2 => ((Phv f (x 0) (x 1) (v 0) (v 1) b : ℝ) : ℂ))
      (gpt f s) := fun b hb => by
    have h0 := c0; have h1 := c1
    have hg : gg f (gpt f s 0) (gpt f s 1) b ≠ 0 := by rw [gpt0, gpt1]; exact (gg_pos_on f s b hb).ne'
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    unfold Phv; unfold gg at hg ⊢
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hg
  have hs1 := le_abs_self s; have hs2 := neg_abs_le s
  have hPT := (hPc T (by linarith : s < T).ne').tendsto.mono_left hl
  have hPT' := (hPc (-T) (by linarith : -T < s).ne).tendsto.mono_left hl
  set c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  refine ⟨_, (hR.add ((((hPT.const_mul (φ T)).sub (hPT'.const_mul (φ (-T)))).sub
    (hA.const_mul (-(2 * Real.pi) : ℂ))).const_mul c)).congr' ?_⟩
  filter_upwards [hev] with x hx
  have hg := hgpos x hx
  obtain ⟨hF, hFi⟩ := dl_hasF f hf k hk α a haf φ hφ x hx
  have hfd' : fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x =
      ∫ t, (φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
        (gpt f t) (normalUp f t)) x := hF.fderiv
  rw [hfd', ContinuousLinearMap.integral_apply hFi v]
  have hFv := hFi.apply_continuousLinearMap v
  have hlc : Continuous (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) :=
    hφc.mul (Complex.continuous_ofReal.comp (continuous_const.mul (lap_cont f hfd hfc _ _ _ _ hg)))
  have hind : Integrable ((Icc (-T) T).indicator
      (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ))) :=
    (integrable_indicator_iff measurableSet_Icc).2 hlc.integrableOn_Icc
  have hFv' : Integrable (fun t => φ t * (arcDen f t : ℂ) * Mf f k a x t v) :=
    hFv.congr (Eventually.of_forall fun t => by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Mf])
  have e1 : ∫ t, Rd f k a T φ v x t = (∫ t, φ t * (arcDen f t : ℂ) * Mf f k a x t v) -
      ∫ t, (Icc (-T) T).indicator
        (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) t :=
    integral_sub hFv' hind
  have e2 : ∫ t, (Icc (-T) T).indicator
        (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) t =
      c * ∫ t in (-T)..T, φ t * ((lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by have := abs_nonneg s; simp only [T]; linarith),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [c]; push_cast; ring
  have e3 := ibp φ (deriv φ) hdφ hdφc (Phv f (x 0) (x 1) (v 0) (v 1))
    (lap f (x 0) (x 1) (v 0) (v 1)) (fun t => Phv_hasDeriv f (x 0) (x 1) (v 0) (v 1) hfd t (hg t))
    (lap_cont f hfd hfc _ _ _ _ hg) (-T) T
  have e4 : ∫ t in (-T)..T, deriv φ t * ((Phv f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ) =
      (-(2 * Real.pi) : ℂ) * ∫ t in (-T)..T, deriv φ t * L0' (x - gpt f t) (pt (v 1) (-(v 0))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only; rw [Phv_L0']; ring
  have e5 : ∫ t, ((φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
        (gpt f t) (normalUp f t)) x) v = ∫ t, φ t * (arcDen f t : ℂ) * Mf f k a x t v := by
    congr 1
  rw [e5, show (∫ t, φ t * (arcDen f t : ℂ) * Mf f k a x t v) =
    (∫ t, Rd f k a T φ v x t) + ∫ t, (Icc (-T) T).indicator
        (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) t by
      rw [e1]; ring, e2, e3, e4]

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma mixed_diff (g : E × F → G) (z0 : E) (y0 : F) (hg : ContDiffAt ℝ 2 g (z0, y0)) (n : F) :
    DifferentiableAt ℝ (fun z => fderiv ℝ (fun y => g (z, y)) y0 n) z0 := by
  have hev : ∀ᶠ p in 𝓝 (z0, y0), ContDiffAt ℝ 2 g p := hg.eventually (by simp)
  have hzs : ∀ᶠ z in 𝓝 z0, ContDiffAt ℝ 2 g (z, y0) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hev
  have hloc : (fun z => fderiv ℝ (fun y => g (z, y)) y0 n) =ᶠ[𝓝 z0]
      fun z => fderiv ℝ g (z, y0) (ContinuousLinearMap.inr ℝ E F n) := by
    filter_upwards [hzs] with z hz
    have hd : DifferentiableAt ℝ g (z, y0) := hz.differentiableAt (by norm_num)
    have h' : HasFDerivAt (fun y => g (z, y)) _ y0 :=
      hd.hasFDerivAt.comp y0 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z y0)
    rw [h'.fderiv]; rfl
  have hD : DifferentiableAt ℝ (fderiv ℝ g) (z0, y0) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := hD.hasFDerivAt.comp z0 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z0 y0)
  have h2 : HasFDerivAt (fun z => fderiv ℝ g (z, y0) (ContinuousLinearMap.inr ℝ E F n)) _ z0 :=
    h1.clm_apply (hasFDerivAt_const (ContinuousLinearMap.inr ℝ E F n) z0)
  exact h2.differentiableAt.congr_of_eventuallyEq hloc
end

set_option maxHeartbeats 1000000 in
/-- Differentiability of the double layer at any point above `a` off `Γ` (both sides). -/
lemma dl_hasF_off (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α a : ℝ)
    (ha : ∀ t, a < f t) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (x : R2) (hxa : a < x 1)
    (hxΓ : x 1 ≠ f (x 0)) :
    HasFDerivAt (doubleLayer f k a 1 φ)
      (∫ t, (φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
        (gpt f t) (normalUp f t)) x) x ∧
    Integrable (fun t => (φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
        (gpt f t) (normalUp f t)) x) := by
  have hf0 := hf.1.continuous
  have hfc := hf.2.1
  obtain ⟨r1, hr1, C, hK⟩ := Gimp_kernel_decay_c2_upper f hf k hk a ha x hxa hxΓ
  obtain ⟨r2, hr2, hsub⟩ := Metric.isOpen_iff.1 (off_open f hf0 a) x ⟨hxa, hxΓ⟩
  set r := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  have hzoff : ∀ z ∈ Metric.ball x r, a < z 1 ∧ z 1 ≠ f (z 0) := fun z hz =>
    hsub (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hzK : ∀ z ∈ Metric.ball x r, z ∈ Metric.ball x r1 := fun z hz =>
    Metric.ball_subset_ball (min_le_left _ _) hz
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  set w : ℝ → ℝ := fun t => (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) with hw_def
  have hw0 : ∀ t, 0 ≤ w t := fun t => Real.rpow_nonneg (by positivity) _
  have hwi : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left (x 0)
    simpa [w, Function.comp_def, Real.norm_eq_abs] using h2
  have hA := arcDen_le f B hB
  have hAc := arcDen_cont f hfc
  set C0 := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  have hCw : ∀ {v : ℝ} (t : ℝ), v ≤ C * w t → v ≤ C0 * w t := fun t h =>
    le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 t))
  obtain ⟨Mφ, hMφ⟩ := hφ.1.2
  set Mφ' := max Mφ 0
  have hMφ' : ∀ t, ‖φ t‖ ≤ Mφ' := fun t => le_trans (hMφ t) (le_max_left _ _)
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hw1 : ∀ z, a < z 1 → ∀ t, 0 < (z - refl a (gpt f t)) 1 := fun z hz t => by
    rw [refl_gpt1]; linarith [ha t]
  have hcd : ∀ z ∈ Metric.ball x r, ∀ t,
      ContDiffAt ℝ 2 (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (z, gpt f t) := fun z hz t =>
    Gimp_cd2 k hk a z (gpt f t) (off_ne f z (hzoff z hz).2 t) (hw1 z (hzoff z hz).1 t)
  have hKc : ∀ z ∈ Metric.ball x r, Continuous (fun t =>
      fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) := fun z hz => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    simp_rw [fy_eq]
    have hne : gpt f t ≠ z := Ne.symm (off_ne f z (hzoff z hz).2 t)
    have hw : 0 < (gpt f t - refl a z) 1 := by
      have : (gpt f t - refl a z) 1 = f t + z 1 - 2 * a := by
        simp [RoughSurfaceScattering.refl, pt, gpt]; ring
      rw [this]; linarith [ha t, (hzoff z hz).1]
    have h := Dx_contAt k hk a _ _ hne hw
    have hin : Continuous fun t : ℝ => (gpt f t, z) := (gpt_cont f hf0).prodMk continuous_const
    exact (h.comp (f := fun t : ℝ => (gpt f t, z)) hin.continuousAt).clm_apply
      (normalUp_cont f hfc).continuousAt
  have hK'c : Continuous (fun t => fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
      (gpt f t) (normalUp f t)) x) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h := mixed_cont (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) _ (hcd x hxb t) (normalUp f t)
    have hin : Continuous fun t : ℝ => ((x, gpt f t), normalUp f t) :=
      (continuous_const.prodMk (gpt_cont f hf0)).prodMk (normalUp_cont f hfc)
    exact h.comp (f := fun t : ℝ => ((x, gpt f t), normalUp f t)) hin.continuousAt
  have hKd : ∀ z ∈ Metric.ball x r, ∀ t, DifferentiableAt ℝ
      (fun z => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) z := fun z hz t =>
    mixed_diff (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) z (gpt f t) (hcd z hz t) (normalUp f t)
  have hD := lpf_hasFDeriv (fun z t => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t))
    φ (arcDen f) x r hr w hwi C0 Mφ' (1 + B) hC0 (le_max_right _ _) hMφ' hA
    hφ.1.1 hAc hKc hK'c
    (fun z hz t => hCw t (hK z (hzK z hz) t).2.1)
    (fun z hz t => hCw t (hK z (hzK z hz) t).2.2.1)
    hKd
  refine ⟨hD, ?_⟩
  have hρAφ : Continuous fun t => φ t * (arcDen f t : ℂ) :=
    hφ.1.1.mul (Complex.continuous_ofReal.comp hAc)
  refine Integrable.mono' ((hwi.const_mul C0).const_mul (Mφ' * (1 + B)))
    ((hρAφ.smul hK'c).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  refine le_trans (smul_norm' _ _) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA t).1]
  exact mul_le_mul (mul_le_mul (hMφ' t) (hA t).2 (hA t).1 (le_max_right _ _))
    (hCw t (hK x (hzK x hxb) t).2.2.1) (norm_nonneg _)
    (mul_nonneg (le_max_right _ _) (by linarith [(hA t).1, (hA t).2]))

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

set_option maxHeartbeats 1600000 in
theorem Rd_lim_m (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (a : ℝ)
    (ha : ∀ t, a < f t) (haf : a < finf f) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ)
    (s T : ℝ) (hT : |s| + 2 ≤ T) (v : R2) (hv : ‖v‖ ≤ 1) :
    Tendsto (fun x => ∫ t, Rd f k a T φ v x t) (𝓝[Dminus f] (gpt f s))
      (𝓝 (∫ t, Rd f k a T φ v (gpt f s) t)) := by
  set l := 𝓝[Dminus f] (gpt f s)
  have hl : l ≤ 𝓝 (gpt f s) := nhdsWithin_le_nhds
  have hfd := hf.1
  have hfc := hf.2.1
  have hf0 := hfd.continuous
  have hφc : Continuous φ := hφ.2.1.continuous
  obtain ⟨M, hM⟩ := hφ.1.2
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hAc := arcDen_cont f hfc
  obtain ⟨r0, hr0, A, hA⟩ := Rd_dom f hf k hk a haf s T hT φ M hM0 hM
  have hevA : ∀ᶠ x in l, a < x 1 := by
    have hc := (c1.tendsto (gpt f s)).mono_left hl
    rw [gpt1] at hc
    exact hc.eventually_const_lt (ha s)
  have hev : ∀ᶠ x in l, x ∈ Dminus f ∧ dist x (gpt f s) < r0 ∧ a < x 1 := by
    filter_upwards [self_mem_nhdsWithin, hl (Metric.ball_mem_nhds _ hr0), hevA] with x hx hx2 hx3
    exact ⟨hx, hx2, hx3⟩
  have hgpos : ∀ x ∈ Dminus f, ∀ t, 0 < gg f (x 0) (x 1) t := fun x hx t => by
    have : x 1 < f (x 0) := hx
    exact gg_pos_of_e f _ _ t (by linarith)
  have hxne : ∀ x ∈ Dminus f, ∀ t, x ≠ gpt f t := fun x hx t heq => by
    have := hgpos x hx t
    rw [← gg_eq, heq, sub_self, norm_zero] at this; simp at this
  refine shift_tendsto (Rd f k a T φ v) (fun x => x 0) s (Rd f k a T φ v (gpt f s))
    (fun u => A * domF u) ?_ ?_ (domF_int.const_mul _) ?_
  · filter_upwards [hev] with x hx
    obtain ⟨_, hFi⟩ := dl_hasF_off f hf k hk α a ha φ hφ x hx.2.2 (ne_of_lt (show x 1 < f (x 0) from hx.1))
    have h1 := (hFi.apply_continuousLinearMap v).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun t => φ t * (arcDen f t : ℂ) * Mf f k a x t v) volume :=
      h1.congr (Eventually.of_forall fun t => by
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Mf])
    have h3 : Continuous (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) :=
      hφc.mul (Complex.continuous_ofReal.comp (continuous_const.mul
        (lap_cont f hfd hfc _ _ _ _ (hgpos x hx.1))))
    exact h2.sub (h3.aestronglyMeasurable.indicator measurableSet_Icc)
  · filter_upwards [hev] with x hx
    filter_upwards [ae_ne0] with u hu
    exact hA x hx.2.1 v hv u hu (hxne x hx.1 _)
  · have hT1 : ∀ᵐ u : ℝ, u ≠ T - s := ae_iff.2 (by simp)
    have hT2 : ∀ᵐ u : ℝ, u ≠ -T - s := ae_iff.2 (by simp)
    filter_upwards [ae_ne0, hT1, hT2] with u hu hu1 hu2
    have h0 : Continuous (fun x : R2 => x 0 + u) := c0.add continuous_const
    have hterm1 : ContinuousAt (fun x : R2 => φ (x 0 + u) * (arcDen f (x 0 + u) : ℂ) *
        Mf f k a x (x 0 + u) v) (gpt f s) :=
      (((hφc.comp h0).mul (Complex.continuous_ofReal.comp (hAc.comp h0))).continuousAt).mul
        ((Mf_shift_contAt f hf0 hfc k hk a ha s u hu).clm_apply continuousAt_const)
    have hterm2 : ContinuousAt (fun x : R2 => φ (x 0 + u) *
        ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) (x 0 + u) : ℝ) : ℂ)) (gpt f s) :=
      ((hφc.comp h0).mul (Complex.continuous_ofReal.comp (continuous_const.mul
        (lap_shift_cont f hfd hfc (v 0) (v 1) u hu)))).continuousAt
    have hx0 : Tendsto (fun x : R2 => x 0 + u) l (𝓝 (s + u)) := by
      have := (h0.continuousAt (x := gpt f s)).tendsto.mono_left hl
      simpa [gpt0] using this
    have hsT : |s + u| ≠ T := by
      intro h; rcases abs_eq (by linarith [abs_nonneg s] : (0:ℝ) ≤ T) |>.1 h with h' | h'
      · exact hu1 (by linarith)
      · exact hu2 (by linarith)
    rcases lt_or_gt_of_ne hsT with hlt | hgt
    · have hin : s + u ∈ Ioo (-T) T := abs_lt.1 hlt
      have hev2 : ∀ᶠ x in l, x 0 + u ∈ Ioo (-T) T := hx0.eventually (isOpen_Ioo.mem_nhds hin)
      have hlim := ((hterm1.sub hterm2).tendsto.mono_left hl)
      simp only [gpt0] at hlim
      have e0 : Rd f k a T φ v (gpt f s) (s + u) = φ (s + u) * (arcDen f (s + u) : ℂ) *
          Mf f k a (gpt f s) (s + u) v - φ (s + u) * ((1 / (2 * Real.pi) *
            lap f (gpt f s 0) (gpt f s 1) (v 0) (v 1) (s + u) : ℝ) : ℂ) := by
        unfold Rd; rw [indicator_of_mem (Ioo_subset_Icc_self hin)]
      rw [e0]
      refine hlim.congr' ?_
      filter_upwards [hev2] with x hx
      unfold Rd; rw [indicator_of_mem (Ioo_subset_Icc_self hx)]; rfl
    · have hout : s + u ∈ (Icc (-T) T)ᶜ := by
        intro h; have := abs_le.2 h; linarith
      have hev2 : ∀ᶠ x in l, x 0 + u ∈ (Icc (-T) T)ᶜ :=
        hx0.eventually (isClosed_Icc.isOpen_compl.mem_nhds hout)
      have hlim := hterm1.tendsto.mono_left hl
      simp only [gpt0] at hlim
      rw [Rd_out f k a T φ v _ _ hout]
      refine hlim.congr' ?_
      filter_upwards [hev2] with x hx
      rw [Rd_out f k a T φ v _ _ hx]

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma nu_sq (f : ℝ → ℝ) (s : ℝ) : normalUp f s 0 ^ 2 + normalUp f s 1 ^ 2 = 1 := by
  rw [normalUp0, normalUp1]
  have hN : 0 < arcDen f s := arcDen_pos f s
  have hNN : arcDen f s ^ 2 = 1 + deriv f s ^ 2 := by
    unfold arcDen; rw [Real.sq_sqrt (by positivity)]
  field_simp; linarith

lemma z_nu (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (Lf : ℝ)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (s t : ℝ) :
    |(gpt f s - gpt f t) 0 * normalUp f s 0 + (gpt f s - gpt f t) 1 * normalUp f s 1| ≤
      Lf * (t - s) ^ 2 := by
  simp only [PiLp.sub_apply, gpt0, gpt1, normalUp0, normalUp1]
  have hs := arcDen_ge1 f s
  have htay := tay_p f hfd Lf hL s t
  rw [show (s - t) * -((arcDen f s)⁻¹ * deriv f s) + (f s - f t) * (arcDen f s)⁻¹ =
    -((arcDen f s)⁻¹ * ((f t - f s) - deriv f s * (t - s))) by ring, abs_neg, abs_mul, abs_inv,
    abs_of_pos (by linarith : 0 < arcDen f s)]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hs)) htay

lemma scal_bd (P Q R h u Lf K : ℝ) (hR : u ^ 2 ≤ R) (hQ : |Q| ≤ Lf * u ^ 2) (hP : |P| ≤ K * |u|)
    (hLf : 0 ≤ Lf) (hK : 0 ≤ K) (hh : 4 * |h| * Lf ≤ 1) (hu : u ≠ 0) :
    |P / (R + 2 * h * Q + h ^ 2) - P / (R - 2 * h * Q + h ^ 2)| ≤ 8 * K * Lf := by
  have hu2 : 0 < u ^ 2 := by positivity
  have hhQ : |2 * h * Q| ≤ u ^ 2 / 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 2 * |h|)
    nlinarith
  have hD1 : (u ^ 2 + h ^ 2) / 2 ≤ R + 2 * h * Q + h ^ 2 := by
    have := (abs_le.1 hhQ).1; nlinarith [sq_nonneg h]
  have hD2 : (u ^ 2 + h ^ 2) / 2 ≤ R - 2 * h * Q + h ^ 2 := by
    have := (abs_le.1 hhQ).2; nlinarith [sq_nonneg h]
  have hp : 0 < (u ^ 2 + h ^ 2) / 2 := by positivity
  have hD1p : 0 < R + 2 * h * Q + h ^ 2 := lt_of_lt_of_le hp hD1
  have hD2p : 0 < R - 2 * h * Q + h ^ 2 := lt_of_lt_of_le hp hD2
  rw [div_sub_div _ _ hD1p.ne' hD2p.ne', abs_div, abs_of_pos (mul_pos hD1p hD2p),
    div_le_iff₀ (mul_pos hD1p hD2p)]
  have e : P * (R - 2 * h * Q + h ^ 2) - (R + 2 * h * Q + h ^ 2) * P = -(4 * h * Q * P) := by ring
  rw [e, abs_neg, abs_mul, abs_mul, abs_mul]
  have hprod : (u ^ 2 + h ^ 2) / 2 * ((u ^ 2 + h ^ 2) / 2) ≤
      (R + 2 * h * Q + h ^ 2) * (R - 2 * h * Q + h ^ 2) := mul_le_mul hD1 hD2 hp.le hD1p.le
  have hamgm : 2 * |h| * |u| ^ 3 ≤ (u ^ 2 + h ^ 2) * (u ^ 2 + h ^ 2) := by
    have h1 : 2 * |h| * |u| ≤ u ^ 2 + h ^ 2 := by
      nlinarith [sq_nonneg (|u| - |h|), sq_abs u, sq_abs h]
    have h2 : |u| ^ 2 ≤ u ^ 2 + h ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg h]
    have : |u| ^ 3 = |u| * |u| ^ 2 := by ring
    rw [this]
    calc 2 * |h| * (|u| * |u| ^ 2) = (2 * |h| * |u|) * |u| ^ 2 := by ring
      _ ≤ (u ^ 2 + h ^ 2) * (u ^ 2 + h ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have habs4 : |(4 : ℝ)| = 4 := by norm_num
  rw [habs4]
  have hQu : |Q| * |P| ≤ Lf * u ^ 2 * (K * |u|) := mul_le_mul hQ hP (abs_nonneg _) (by positivity)
  have hu3 : u ^ 2 * |u| = |u| ^ 3 := by rw [← sq_abs]; ring
  calc 4 * |h| * |Q| * |P| = 4 * |h| * (|Q| * |P|) := by ring
    _ ≤ 4 * |h| * (Lf * u ^ 2 * (K * |u|)) := mul_le_mul_of_nonneg_left hQu (by positivity)
    _ = 2 * K * Lf * (2 * |h| * |u| ^ 3) := by rw [← hu3]; ring
    _ ≤ 2 * K * Lf * ((u ^ 2 + h ^ 2) * (u ^ 2 + h ^ 2)) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = 8 * K * Lf * ((u ^ 2 + h ^ 2) / 2 * ((u ^ 2 + h ^ 2) / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The Laplace kernel tested against a vector orthogonal to the normal has a bounded
difference across `Γ` along the normal ray. -/
lemma kd_bound (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (B Lf : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|) (s t h : ℝ) (hts : t ≠ s)
    (hh : 4 * |h| * Lf ≤ 1) (w : R2) (hw : w 0 * normalUp f s 0 + w 1 * normalUp f s 1 = 0) :
    ‖L0' (xr f s h - gpt f t) w - L0' (xr f s (-h) - gpt f t) w‖ ≤
      8 * ((1 + B) * (|w 0| + |w 1|)) * Lf := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  set z := gpt f s - gpt f t
  set ν := normalUp f s
  have hx : ∀ h', xr f s h' - gpt f t = z + h' • ν := fun h' => by simp only [xr, z, ν]; abel
  have hnorm : ∀ h', ‖z + h' • ν‖ ^ 2 =
      (z 0 ^ 2 + z 1 ^ 2) + 2 * h' * (z 0 * ν 0 + z 1 * ν 1) + h' ^ 2 := fun h' => by
    rw [nsq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have := nu_sq f s; simp only [ν] at *; nlinarith [this]
  have hdot : ∀ h', (z + h' • ν) 0 * w 0 + (z + h' • ν) 1 * w 1 = z 0 * w 0 + z 1 * w 1 := fun h' => by
    have e0 : (h' • ν) 0 = h' * ν 0 := by simp
    have e1 : (h' • ν) 1 = h' * ν 1 := by simp
    simp only [PiLp.add_apply, e0, e1]; linear_combination h' * hw
  rw [hx, hx, L0'_apply, L0'_apply, hdot, hdot, hnorm, hnorm, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  set P := z 0 * w 0 + z 1 * w 1
  set Q := z 0 * ν 0 + z 1 * ν 1
  set R := z 0 ^ 2 + z 1 ^ 2
  have e : -(1 / (2 * Real.pi)) * (P / (R + 2 * h * Q + h ^ 2)) -
      -(1 / (2 * Real.pi)) * (P / (R + 2 * -h * Q + (-h) ^ 2)) =
      -(1 / (2 * Real.pi)) * (P / (R + 2 * h * Q + h ^ 2) - P / (R - 2 * h * Q + h ^ 2)) := by ring
  rw [e, abs_mul]
  have hpi : |-(1 / (2 * Real.pi))| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity), div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hz0 : z 0 = s - t := by simp [z, gpt0]
  have hz1 : z 1 = f s - f t := by simp [z, gpt1]
  have hR : (t - s) ^ 2 ≤ R := by simp only [R, hz0, hz1]; nlinarith [sq_nonneg (f s - f t)]
  have hQ : |Q| ≤ Lf * (t - s) ^ 2 := z_nu f hfd Lf hL s t
  have hP : |P| ≤ ((1 + B) * (|w 0| + |w 1|)) * |t - s| := by
    simp only [P, hz0, hz1]
    have h1 := lip_of_deriv f hfd B hB s t
    have := abs_add_le ((s - t) * w 0) ((f s - f t) * w 1)
    rw [abs_mul, abs_mul] at this
    rw [abs_sub_comm t s]
    have h2 : |f s - f t| * |w 1| ≤ B * |s - t| * |w 1| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h3 : 0 ≤ |s - t| * (B * |w 0| + |w 1|) := by positivity
    nlinarith
  have hsb := scal_bd P Q R h (t - s) Lf ((1 + B) * (|w 0| + |w 1|)) hR hQ hP hLf (by positivity) hh
    (sub_ne_zero.2 hts)
  calc _ ≤ 1 * (8 * ((1 + B) * (|w 0| + |w 1|)) * Lf) :=
        mul_le_mul hpi hsb (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

set_option maxHeartbeats 2000000 in
/-- The Laplace integral with Hölder density, tested against a tangential vector, has the same
limit from both sides along the normal ray. -/
theorem lap_ray_diff (f : ℝ → ℝ) (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) (B Lf : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t|)
    (W : ℝ → ℂ) (hWc : Continuous W) (H α : ℝ) (hH : 0 ≤ H) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ t τ, ‖W t - W τ‖ ≤ H * |t - τ| ^ α) (s T : ℝ) (hT : |s| + 1 < T) (w : R2)
    (hw : w 0 * normalUp f s 0 + w 1 * normalUp f s 1 = 0) :
    Tendsto (fun h => (∫ t in (-T)..T, W t * L0' (xr f s h - gpt f t) w) -
      ∫ t in (-T)..T, W t * L0' (xr f s (-h) - gpt f t) w) (𝓝[>] 0) (𝓝 0) := by
  have hf0 := hfd.continuous
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hLf : 0 ≤ Lf := Lf_nonneg hL
  obtain ⟨h0, hh0, hsep⟩ := ray_sep f hfd B Lf hB hL s
  obtain ⟨h1, hh1, hside⟩ := ray_side f hfd B Lf hB hL s
  set hm := min (min h0 h1) (1 / (4 * Lf + 1))
  have hhm : 0 < hm := lt_min (lt_min hh0 hh1) (by positivity)
  have hTs : -T ≤ T := by linarith [abs_nonneg s]
  -- off Γ for 0 < |h| ≤ hm
  have hoff : ∀ h, h ≠ 0 → |h| ≤ hm → ∀ t, 0 < gg f (xr f s h 0) (xr f s h 1) t := by
    intro h hne hh t
    have hh1' : |h| ≤ h1 := le_trans hh (le_trans (min_le_left _ _) (min_le_right _ _))
    rcases lt_or_gt_of_ne hne with hn | hp
    · have := (hside h hh1').2 hn
      exact gg_pos_of_e f _ _ t (by have : xr f s h 1 < f (xr f s h 0) := this; linarith)
    · have := (hside h hh1').1 hp
      exact gg_pos_of_e f _ _ t (by have : f (xr f s h 0) < xr f s h 1 := this; linarith)
  have hKc : ∀ h, h ≠ 0 → |h| ≤ hm → Continuous fun t => L0' (xr f s h - gpt f t) w :=
    fun h hne hh => L0'v_cont f hf0 _ (hoff h hne hh) w
  have hsp : ∀ h, |h| ≤ hm → ∀ t, |t - s| / (2 * (1 + B)) ≤ ‖xr f s h - gpt f t‖ := fun h hh =>
    hsep h (le_trans hh (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hlim0 : ∀ t, t ≠ s → Tendsto (fun h => L0' (xr f s h - gpt f t) w) (𝓝 0)
      (𝓝 (L0' (gpt f s - gpt f t) w)) := fun t hts => by
    have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact hts)
    have hc := L0'v_contAt f (gpt f t) (gpt f s) hne w
    have h2 := (ContinuousAt.comp_of_eq hc (xr_cont f s).continuousAt (xr_zero f s)).tendsto
    rwa [Function.comp_apply, xr_zero] at h2
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ hm := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hhm)] with h hp hle
    exact ⟨hp, hle⟩
  have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
  -- Part A: Hölder part is continuous through h = 0
  set A : ℝ → ℂ := fun h => ∫ t in (-T)..T, (W t - W s) * L0' (xr f s h - gpt f t) w
  set A0 : ℂ := ∫ t in (-T)..T, (W t - W s) * L0' (gpt f s - gpt f t) w
  set bA : ℝ → ℝ := fun t => H * ‖w‖ * (2 * (1 + B)) * |t - s| ^ (α - 1)
  have hbA : IntervalIntegrable bA volume (-T) T := by
    have hi := (ii_abs_rpow (α - 1) (by linarith) (-T - s) (T - s)).comp_sub_right s
    simp only [sub_add_cancel] at hi
    exact hi.const_mul _
  have hA : Tendsto A (𝓝[≠] 0) (𝓝 A0) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bA ?_ ?_ hbA ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0:ℝ) hhm)]
        with h hne hh
      have hh' : |h| ≤ hm := by simpa [Real.dist_eq] using hh
      exact ((hWc.sub continuous_const).mul (hKc h hne hh')).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0:ℝ) hhm)] with h hh
      have hh' : |h| ≤ hm := by simpa [Real.dist_eq] using hh
      filter_upwards [hae] with t hts _
      have hd : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hts)
      have hs1 := hsp h hh' t
      have hz : xr f s h - gpt f t ≠ 0 := by
        intro e; rw [e, norm_zero] at hs1
        have : 0 < |t - s| / (2 * (1 + B)) := by positivity
        linarith
      have hzp : 0 < ‖xr f s h - gpt f t‖ := norm_pos_iff.2 hz
      rw [norm_mul]
      have h1' : ‖L0' (xr f s h - gpt f t) w‖ ≤ ‖w‖ * (2 * (1 + B)) / |t - s| := by
        refine le_trans (L0'_le _ _ hz) ?_
        rw [div_le_div_iff₀ hzp hd]
        rw [div_le_iff₀ (by positivity)] at hs1
        nlinarith [norm_nonneg w]
      have h2' := hW t s
      calc ‖W t - W s‖ * ‖L0' (xr f s h - gpt f t) w‖ ≤
            (H * |t - s| ^ α) * (‖w‖ * (2 * (1 + B)) / |t - s|) :=
          mul_le_mul h2' h1' (norm_nonneg _) (by positivity)
        _ = bA t := by
          simp only [bA]; rw [Real.rpow_sub_one hd.ne']; field_simp
    · filter_upwards [hae] with t hts _
      exact tendsto_const_nhds.mul ((hlim0 t hts).mono_left nhdsWithin_le_nhds)
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with h hp
      exact neg_ne_zero.2 (ne_of_gt hp)
  have hpos : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_mono_right (fun h hp => ne_of_gt hp) tendsto_id
  have hAd : Tendsto (fun h => A h - A (-h)) (𝓝[>] 0) (𝓝 0) := by
    have := (hA.comp hpos).sub (hA.comp hneg)
    rw [sub_self] at this; exact this
  -- Part B: the kernel difference
  set Kd : ℝ → ℝ → ℂ := fun h t => L0' (xr f s h - gpt f t) w - L0' (xr f s (-h) - gpt f t) w
  set cB := 8 * ((1 + B) * (|w 0| + |w 1|)) * Lf
  have hBd : Tendsto (fun h => ∫ t in (-T)..T, Kd h t) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := -T) (b := T) (f := fun _ => (0 : ℂ)) (F := Kd) (l := 𝓝[>] (0:ℝ)) (fun _ => cB) ?_ ?_
      intervalIntegrable_const ?_
    · simpa using this
    · filter_upwards [hev] with h hh
      have hh' : |h| ≤ hm := by rw [abs_of_pos hh.1]; exact hh.2
      have hh'' : |-h| ≤ hm := by rw [abs_neg]; exact hh'
      exact ((hKc h (ne_of_gt hh.1) hh').sub (hKc (-h) (neg_ne_zero.2 (ne_of_gt hh.1)) hh'')).aestronglyMeasurable
    · filter_upwards [hev] with h hh
      filter_upwards [hae] with t hts _
      have hh4 : 4 * |h| * Lf ≤ 1 := by
        have : |h| ≤ 1 / (4 * Lf + 1) := by rw [abs_of_pos hh.1]; exact le_trans hh.2 (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at this; nlinarith
      exact kd_bound f hfd B Lf hB hL s t h hts hh4 w hw
    · filter_upwards [hae] with t hts _
      have h1' := (hlim0 t hts).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      have hn : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      have h2' := (hlim0 t hts).comp hn
      have := h1'.sub h2'
      rw [sub_self] at this; exact this
  -- combine
  have hfin := hAd.add (hBd.const_mul (W s))
  rw [mul_zero, add_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [hev] with h hh
  have hh' : |h| ≤ hm := by rw [abs_of_pos hh.1]; exact hh.2
  have hh'' : |-h| ≤ hm := by rw [abs_neg]; exact hh'
  have c1' := hKc h (ne_of_gt hh.1) hh'
  have c2' := hKc (-h) (neg_ne_zero.2 (ne_of_gt hh.1)) hh''
  have split : ∀ h', Continuous (fun t => L0' (xr f s h' - gpt f t) w) →
      ∫ t in (-T)..T, W t * L0' (xr f s h' - gpt f t) w =
        (∫ t in (-T)..T, (W t - W s) * L0' (xr f s h' - gpt f t) w) +
          W s * ∫ t in (-T)..T, L0' (xr f s h' - gpt f t) w := fun h' hc => by
    rw [← intervalIntegral.integral_const_mul]
    have e2 := intervalIntegral.integral_add (μ := volume) (a := -T) (b := T)
      (f := fun t => (W t - W s) * L0' (xr f s h' - gpt f t) w)
      (g := fun t => W s * L0' (xr f s h' - gpt f t) w)
      (((hWc.sub continuous_const).mul hc).intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _)
    rw [← e2]
    congr 1; funext t; ring
  rw [split h c1', split (-h) c2']
  have e : ∫ t in (-T)..T, Kd h t = (∫ t in (-T)..T, L0' (xr f s h - gpt f t) w) -
      ∫ t in (-T)..T, L0' (xr f s (-h) - gpt f t) w :=
    intervalIntegral.integral_sub (c1'.intervalIntegrable _ _) (c2'.intervalIntegrable _ _)
  simp only [A]; rw [e]; ring

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma nrm_le1 (f : ℝ → ℝ) (s : ℝ) : ‖normal f s‖ ≤ 1 := by
  have hpos : 0 < arcDen f s := Real.sqrt_pos.mpr (by positivity)
  have hpt : ‖pt (deriv f s) (-1)‖ = arcDen f s := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [pt, arcDen]
    ring_nf
  rw [normal, norm_smul, hpt, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- Off Γ (any side), the directional derivative of the double layer splits as in `dl_grad_lim`. -/
lemma dl_split (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α a : ℝ)
    (ha : ∀ t, a < f t) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (T : ℝ) (hT0 : 0 ≤ T) (v x : R2)
    (hxa : a < x 1) (hxΓ : x 1 ≠ f (x 0)) :
    fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x v =
      (∫ t, Rd f k a T φ v x t) + ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((φ T * ((Phv f (x 0) (x 1) (v 0) (v 1) T : ℝ) : ℂ) -
          φ (-T) * ((Phv f (x 0) (x 1) (v 0) (v 1) (-T) : ℝ) : ℂ)) -
          (-(2 * Real.pi) : ℂ) * ∫ t in (-T)..T, deriv φ t * L0' (x - gpt f t) (pt (v 1) (-(v 0)))) := by
  have hfd := hf.1
  have hfc := hf.2.1
  have hφc : Continuous φ := hφ.2.1.continuous
  have hdφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t => (hφ.2.1 t).hasDerivAt
  have hdφc := deriv_cont hφ hfc
  have hg : ∀ t, 0 < gg f (x 0) (x 1) t := fun t => gg_pos_of_e f _ _ t (sub_ne_zero.2 hxΓ)
  set c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  obtain ⟨hF, hFi⟩ := dl_hasF_off f hf k hk α a ha φ hφ x hxa hxΓ
  have hfd' : fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x =
      ∫ t, (φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
        (gpt f t) (normalUp f t)) x := hF.fderiv
  rw [hfd', ContinuousLinearMap.integral_apply hFi v]
  have hFv := hFi.apply_continuousLinearMap v
  have hlc : Continuous (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) :=
    hφc.mul (Complex.continuous_ofReal.comp (continuous_const.mul (lap_cont f hfd hfc _ _ _ _ hg)))
  have hind : Integrable ((Icc (-T) T).indicator
      (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ))) :=
    (integrable_indicator_iff measurableSet_Icc).2 hlc.integrableOn_Icc
  have hFv' : Integrable (fun t => φ t * (arcDen f t : ℂ) * Mf f k a x t v) :=
    hFv.congr (Eventually.of_forall fun t => by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Mf])
  have e1 : ∫ t, Rd f k a T φ v x t = (∫ t, φ t * (arcDen f t : ℂ) * Mf f k a x t v) -
      ∫ t, (Icc (-T) T).indicator
        (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) t :=
    integral_sub hFv' hind
  have e2 : ∫ t, (Icc (-T) T).indicator
        (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) t =
      c * ∫ t in (-T)..T, φ t * ((lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [c]; push_cast; ring
  have e3 := ibp φ (deriv φ) hdφ hdφc (Phv f (x 0) (x 1) (v 0) (v 1))
    (lap f (x 0) (x 1) (v 0) (v 1)) (fun t => Phv_hasDeriv f (x 0) (x 1) (v 0) (v 1) hfd t (hg t))
    (lap_cont f hfd hfc _ _ _ _ hg) (-T) T
  have e4 : ∫ t in (-T)..T, deriv φ t * ((Phv f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ) =
      (-(2 * Real.pi) : ℂ) * ∫ t in (-T)..T, deriv φ t * L0' (x - gpt f t) (pt (v 1) (-(v 0))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only; rw [Phv_L0']; ring
  have e5 : ∫ t, ((φ t * (arcDen f t : ℂ)) • fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y)
        (gpt f t) (normalUp f t)) x) v = ∫ t, φ t * (arcDen f t : ℂ) * Mf f k a x t v := by
    congr 1
  rw [e5, show (∫ t, φ t * (arcDen f t : ℂ) * Mf f k a x t v) =
    (∫ t, Rd f k a T φ v x t) + ∫ t, (Icc (-T) T).indicator
        (fun t => φ t * ((1 / (2 * Real.pi) * lap f (x 0) (x 1) (v 0) (v 1) t : ℝ) : ℂ)) t by
      rw [e1]; ring, e2, e3, e4]

set_option maxHeartbeats 1000000 in
theorem dl_ncont_haf (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (haf : a < finf f) (φ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (s : ℝ) :
    ∃ c : ℂ, Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c) := by
  have hfd := hf.1
  have hfc := hf.2.1
  have hf0 := hfd.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have hdφc := deriv_cont hφ hfc
  set T := |s| + 2
  have hT : |s| + 1 < T := by simp only [T]; linarith
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨H, hH, hW⟩ := dphi_hol f hfd α φ hφ hα0 hα1.le B Lf hB hL
  have hvn : normal f s = -normalUp f s := by simp [normalUp]
  have hv : ‖normal f s‖ ≤ 1 := nrm_le1 f s
  set v := normal f s
  set w : R2 := pt (v 1) (-(v 0))
  have hw : w 0 * normalUp f s 0 + w 1 * normalUp f s 1 = 0 := by
    simp [w, pt, hvn] <;> ring
  set Λ : R2 → ℂ := fun x => ∫ t in (-T)..T, deriv φ t * L0' (x - gpt f t) w
  set c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hPc : ∀ b, b ≠ s → ContinuousAt (fun x : R2 => ((Phv f (x 0) (x 1) (v 0) (v 1) b : ℝ) : ℂ))
      (gpt f s) := fun b hb => by
    have h0 := c0; have h1 := c1
    have hg : gg f (gpt f s 0) (gpt f s 1) b ≠ 0 := by rw [gpt0, gpt1]; exact (gg_pos_on f s b hb).ne'
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    unfold Phv; unfold gg at hg ⊢
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hg
  have hs1 := le_abs_self s; have hs2 := neg_abs_le s
  have hPT := (hPc T (by linarith : s < T).ne').tendsto
  have hPT' := (hPc (-T) (by linarith : -T < s).ne).tendsto
  have hc : Continuous (fun x : R2 => x 1 - f (x 0)) := c1.sub (hf0.comp c0)
  have hep : Tendsto (fun x : R2 => x 1 - f (x 0)) (𝓝[Dplus f] (gpt f s)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hc.continuousAt (x := gpt f s)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Dplus f))
      simpa [gpt0, gpt1] using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      show 0 < x 1 - f (x 0)
      have : f (x 0) < x 1 := hx
      linarith
  have hem : Tendsto (fun x : R2 => x 1 - f (x 0)) (𝓝[Dminus f] (gpt f s)) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hc.continuousAt (x := gpt f s)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Dminus f))
      simpa [gpt0, gpt1] using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      show x 1 - f (x 0) < 0
      have : x 1 < f (x 0) := hx
      linarith
  obtain ⟨Lp, hLp⟩ := lap_lim_s f hfd hfc B Lf hB hL (deriv φ) hdφc H α hH hα0 hα1.le hW s T hT
    _ nhdsWithin_le_nhds 1 (Or.inl rfl) (by rw [if_pos rfl]; exact hep) w
  obtain ⟨Lm, hLm⟩ := lap_lim_s f hfd hfc B Lf hB hL (deriv φ) hdφc H α hH hα0 hα1.le hW s T hT
    _ nhdsWithin_le_nhds (-1) (Or.inr rfl) (by rw [if_neg (by norm_num)]; exact hem) w
  have hray := ray_tendsto f hfd B Lf hB hL s
  have hnegf : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with h hp
      exact neg_neg_iff_pos.2 (show (0:ℝ) < h from hp)
  have h1 : Tendsto (fun h => Λ (xr f s h)) (𝓝[>] 0) (𝓝 Lp) := hLp.comp hray.1
  have h2 : Tendsto (fun h => Λ (xr f s (-h))) (𝓝[>] 0) (𝓝 Lm) := (hLm.comp hray.2).comp hnegf
  have h3 := lap_ray_diff f hfd hfc B Lf hB hL (deriv φ) hdφc H α hH hα0 hα1.le hW s T hT w hw
  have hLL : Lp = Lm := sub_eq_zero.1 (tendsto_nhds_unique (h1.sub h2) h3)
  have hR := Rd_lim f hf k hk α a ha haf φ hφ s T le_rfl v hv
  have hRm := Rd_lim_m f hf k hk α a ha haf φ hφ s T le_rfl v hv
  have hA : ∀ᶠ x in 𝓝 (gpt f s), a < x 1 :=
    (c1.tendsto (gpt f s)).eventually (lt_mem_nhds (by rw [gpt1]; exact ha s))
  refine ⟨_, (hR.add ((((((hPT.mono_left nhdsWithin_le_nhds).const_mul (φ T)).sub
    ((hPT'.mono_left nhdsWithin_le_nhds).const_mul (φ (-T)))).sub
    (hLp.const_mul (-(2 * Real.pi) : ℂ))).const_mul c))).congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hA] with x hx hxa
    have hx' : f (x 0) < x 1 := hx
    exact (dl_split f hf k hk α a ha φ hφ T hT0 v x hxa hx'.ne').symm
  · rw [hLL]
    refine (hRm.add ((((((hPT.mono_left nhdsWithin_le_nhds).const_mul (φ T)).sub
      ((hPT'.mono_left nhdsWithin_le_nhds).const_mul (φ (-T)))).sub
      (hLm.const_mul (-(2 * Real.pi) : ℂ))).const_mul c))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hA] with x hx hxa
    have hx' : x 1 < f (x 0) := hx
    exact (dl_split f hf k hk α a ha φ hφ T hT0 v x hxa hx'.ne).symm

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma ec2_le (z : EuclideanSpace ℂ (Fin 2)) : ‖z‖ ≤ ‖z 0‖ + ‖z 1‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [show ‖z 0‖ + ‖z 1‖ = Real.sqrt ((‖z 0‖ + ‖z 1‖) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)])

lemma pq_le (p1 p2 : ℂ) (q1 q2 : ℝ) (hq : |q1| ≤ 1) :
    ‖p1 * (q1 : ℂ) - p2 * (q2 : ℂ)‖ ≤ ‖p1 - p2‖ + ‖p2‖ * |q1 - q2| := by
  have e : p1 * (q1 : ℂ) - p2 * (q2 : ℂ) = (p1 - p2) * (q1 : ℂ) + p2 * ((q1 - q2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]; refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hq) le_rfl

lemma rq_lip (d1 d2 B : ℝ) (h1 : |d1| ≤ B) (h2 : |d2| ≤ B) :
    |1 / (1 + d1 ^ 2) - 1 / (1 + d2 ^ 2)| ≤ 2 * B * |d1 - d2| := by
  have q1 : 0 < 1 + d1 ^ 2 := by positivity
  have q2 : 0 < 1 + d2 ^ 2 := by positivity
  rw [div_sub_div _ _ q1.ne' q2.ne', abs_div, abs_of_pos (mul_pos q1 q2), div_le_iff₀ (mul_pos q1 q2)]
  have e : |1 * (1 + d2 ^ 2) - (1 + d1 ^ 2) * 1| = |d1 - d2| * |d1 + d2| := by
    rw [← abs_mul, ← abs_neg]; congr 1; ring
  rw [e]
  have h3 : |d1 + d2| ≤ 2 * B := by linarith [abs_add_le d1 d2]
  have h4 : 1 ≤ (1 + d1 ^ 2) * (1 + d2 ^ 2) := by nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg (d1 * d2)]
  have h5 : 0 ≤ 2 * B * |d1 - d2| := by
    have : 0 ≤ B := le_trans (abs_nonneg _) h1
    positivity
  calc |d1 - d2| * |d1 + d2| ≤ |d1 - d2| * (2 * B) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = 2 * B * |d1 - d2| * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 h5

lemma rr_lip (d1 d2 : ℝ) : |d1 / (1 + d1 ^ 2) - d2 / (1 + d2 ^ 2)| ≤ |d1 - d2| := by
  have q1 : 0 < 1 + d1 ^ 2 := by positivity
  have q2 : 0 < 1 + d2 ^ 2 := by positivity
  rw [div_sub_div _ _ q1.ne' q2.ne', abs_div, abs_of_pos (mul_pos q1 q2), div_le_iff₀ (mul_pos q1 q2)]
  have e : |d1 * (1 + d2 ^ 2) - (1 + d1 ^ 2) * d2| = |d1 - d2| * |1 - d1 * d2| := by
    rw [← abs_mul]; congr 1; ring
  rw [e]
  have h : |1 - d1 * d2| ≤ (1 + d1 ^ 2) * (1 + d2 ^ 2) := by
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (d1 + d2), sq_nonneg (d1 - d2), sq_nonneg (d1 * d2)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma rq_le (d : ℝ) : |1 / (1 + d ^ 2)| ≤ 1 := by
  rw [abs_of_pos (by positivity), div_le_one (by positivity)]; nlinarith [sq_nonneg d]

lemma rr_le (d : ℝ) : |d / (1 + d ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 + d ^ 2), div_le_one (by positivity)]
  nlinarith [sq_abs d, sq_nonneg (|d| - 1), abs_nonneg d]

/-- Transfer of `BC^{1,α}(Γ)` regularity of a density to another `BC^{1,1}` graph. -/
lemma bc1_transfer (f g : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (hg : IsBC1Alpha 1 g) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) : IsBC1AlphaGam g α φ := by
  have hfd := hf.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  obtain ⟨Bg, hBg⟩ := hg.2.2.2.1
  obtain ⟨Lg0, hLg1⟩ := hg.2.2.2.2
  set Lg := max Lg0 0
  have hLg : ∀ s t, |deriv g s - deriv g t| ≤ Lg * |s - t| := fun s t => by
    have := hLg1 s t; rw [Real.rpow_one] at this
    exact le_trans this (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hBg0 : 0 ≤ Bg := le_trans (abs_nonneg _) (hBg 0)
  have hgc := hg.2.1
  obtain ⟨H, hH, hW⟩ := dphi_hol f hfd α φ hφ hα0 hα1 B Lf hB hL
  have hdφc := deriv_cont hφ hf.2.1
  set Mp := (1 + B ^ 2) * holderNorm1 f α φ
  have hMp : ∀ t, ‖deriv φ t‖ ≤ Mp := deriv_bd hφ B hB
  have hMp0 : 0 ≤ Mp := le_trans (norm_nonneg _) (hMp 0)
  set q : ℝ → ℝ := fun t => 1 / (1 + deriv g t ^ 2)
  set r : ℝ → ℝ := fun t => deriv g t / (1 + deriv g t ^ 2)
  have hrep : surfGrad g φ = fun t => !₂[deriv φ t * ((q t : ℝ) : ℂ), deriv φ t * ((r t : ℝ) : ℂ)] := by
    funext t; ext i; fin_cases i <;> simp [surfGrad, q, r, div_eq_mul_inv] <;> ring
  have hq : Continuous q := continuous_const.div (continuous_const.add (hgc.pow 2))
    (fun t => by positivity)
  have hr : Continuous r := hgc.div (continuous_const.add (hgc.pow 2)) (fun t => by positivity)
  refine ⟨hφ.1, hφ.2.1, ?_, ?_, ?_⟩
  · rw [hrep]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hdφc.mul (Complex.continuous_ofReal.comp hq)
    · exact hdφc.mul (Complex.continuous_ofReal.comp hr)
  · refine ⟨2 * Mp, fun t => ?_⟩
    rw [hrep]
    refine le_trans (ec2_le _) ?_
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have a1 := mul_le_mul (hMp t) (rq_le (deriv g t)) (abs_nonneg _) hMp0
    have a2 := mul_le_mul (hMp t) (rr_le (deriv g t)) (abs_nonneg _) hMp0
    simp only [q, r]; linarith
  · set K := 2 * H + Mp * (2 * Bg + 1) * Lg + 4 * Mp
    have hK0 : 0 ≤ Mp * (2 * Bg + 1) * Lg := by positivity
    refine ⟨K, fun s t => ?_⟩
    have hu := abs_nonneg (s - t)
    have hg1 : |s - t| ≤ ‖gpt g s - gpt g t‖ := by
      simpa [gpt0] using (comp_le (gpt g s - gpt g t)).1
    have hpow : |s - t| ^ α ≤ ‖gpt g s - gpt g t‖ ^ α := Real.rpow_le_rpow hu hg1 hα0.le
    have hpa := Real.rpow_nonneg hu α
    have hKn : 0 ≤ K := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow hKn)
    rw [hrep]
    refine le_trans (ec2_le _) ?_
    simp only [PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    have b1 := pq_le (deriv φ s) (deriv φ t) (q s) (q t) (rq_le _)
    have b2 := pq_le (deriv φ s) (deriv φ t) (r s) (r t) (rr_le _)
    have hq' : |q s - q t| ≤ 2 * Bg * Lg * |s - t| := by
      refine le_trans (rq_lip _ _ Bg (hBg s) (hBg t)) ?_
      have := hLg s t; nlinarith
    have hr' : |r s - r t| ≤ Lg * |s - t| := le_trans (rr_lip _ _) (hLg s t)
    have hdp := hW s t
    have hpt := hMp t
    have c1 : ‖deriv φ t‖ * |q s - q t| ≤ Mp * (2 * Bg * Lg * |s - t|) :=
      mul_le_mul hpt hq' (abs_nonneg _) hMp0
    have c2 : ‖deriv φ t‖ * |r s - r t| ≤ Mp * (Lg * |s - t|) :=
      mul_le_mul hpt hr' (abs_nonneg _) hMp0
    -- crude bound
    have d1 : ‖deriv φ s * ((q s : ℝ) : ℂ) - deriv φ t * ((q t : ℝ) : ℂ)‖ ≤ 2 * Mp := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_mul (hMp s) (rq_le (deriv g s)) (abs_nonneg _) hMp0
      have := mul_le_mul (hMp t) (rq_le (deriv g t)) (abs_nonneg _) hMp0
      simp only [q]; linarith
    have d2 : ‖deriv φ s * ((r s : ℝ) : ℂ) - deriv φ t * ((r t : ℝ) : ℂ)‖ ≤ 2 * Mp := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have := mul_le_mul (hMp s) (rr_le (deriv g s)) (abs_nonneg _) hMp0
      have := mul_le_mul (hMp t) (rr_le (deriv g t)) (abs_nonneg _) hMp0
      simp only [r]; linarith
    rcases le_or_gt |s - t| 1 with h1 | h1
    · have hle : |s - t| ≤ |s - t| ^ α := by
        rcases eq_or_lt_of_le hu with h0 | h0
        · rw [← h0, Real.zero_rpow hα0.ne']
        · have := Real.rpow_le_rpow_of_exponent_ge h0 h1 hα1
          rwa [Real.rpow_one] at this
      have hx : Mp * (2 * Bg + 1) * Lg * |s - t| ≤ Mp * (2 * Bg + 1) * Lg * |s - t| ^ α :=
        mul_le_mul_of_nonneg_left hle hK0
      have hy : 0 ≤ 4 * Mp * |s - t| ^ α := by positivity
      simp only [K]; nlinarith
    · have h1' : 1 ≤ |s - t| ^ α := Real.one_le_rpow h1.le hα0.le
      have hy : 2 * H * |s - t| ^ α + Mp * (2 * Bg + 1) * Lg * |s - t| ^ α ≥ 0 := by positivity
      simp only [K]; nlinarith

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

lemma Mf_jcont (h : ℝ → ℝ) (hh : Continuous h) (hhc : Continuous (deriv h)) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (hha : ∀ t, a < h t) (x : R2) (hxa : a < x 1) (t : ℝ) (hne : x ≠ gpt h t) :
    ContinuousAt (fun p : R2 × ℝ => Mf h k a p.1 p.2) (x, t) := by
  have hw : 0 < (x - refl a (gpt h t)) 1 := by rw [refl_gpt1]; linarith [hha t]
  have hm := mixed_cont (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) _ (Gimp_cd2 k hk a x (gpt h t) hne hw)
    (normalUp h t)
  have hc : Continuous fun p : R2 × ℝ => ((p.1, gpt h p.2), normalUp h p.2) :=
    (continuous_fst.prodMk ((gpt_cont h hh).comp continuous_snd)).prodMk
      ((normalUp_cont h hhc).comp continuous_snd)
  have e : (fun p : R2 × ℝ => Mf h k a p.1 p.2) =
      (fun q : (R2 × R2) × R2 => fderiv ℝ (fun z => fderiv ℝ
        (fun y => (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (z, y)) q.1.2 q.2) q.1.1) ∘
      (fun p : R2 × ℝ => ((p.1, gpt h p.2), normalUp h p.2)) := rfl
  rw [e]
  exact ContinuousAt.comp_of_eq hm hc.continuousAt rfl

set_option maxHeartbeats 2000000 in
theorem dl_ncont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (s : ℝ) :
    ∃ c : ℂ, Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c) := by
  have hfd := hf.1
  have hf0 := hfd.continuous
  obtain ⟨g, hg, hgeq, hga, hgaf, hgd⟩ := local_mod f hf a ha s
  have hg0 := hg.1.continuous
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨Bg, hBg⟩ := hg.2.2.1
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨B', hB'⟩ := hg.2.2.2.1
  have hφg : IsBC1AlphaGam g α φ := bc1_transfer f g hf hg α hα0 hα1.le φ hφ
  have hs2 : |s - s| < 2 := by simp
  have hpt : gpt g s = gpt f s := by simp [gpt, hgeq s hs2]
  have hgpt : ∀ t, |t - s| < 2 → gpt g t = gpt f t := fun t ht => by simp [gpt, hgeq t ht]
  have hN : ∀ t, |t - s| < 2 → arcDen g t = arcDen f t := fun t ht => by simp [arcDen, hgd t ht]
  have hnuT : ∀ t, |t - s| < 2 → normalUp g t = normalUp f t := fun t ht => by
    simp [normalUp, normal, arcDen, hgd t ht]
  have hnorm : normal g s = normal f s := by simp [normal, arcDen, hgd s hs2]
  set Bt := max Bf Bg + 1
  obtain ⟨Cf, hCf⟩ := Gimp_offdiag_decay k hk a Bt 1 one_pos
  set ρ := min (1 / 2) ((f s - a) / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith [ha s])
  obtain ⟨Mψ, hMψ⟩ := hφ.1.2
  set Bd := max B B'
  have hBd : ∀ t, |deriv f t| ≤ Bd ∧ |deriv g t| ≤ Bd := fun t =>
    ⟨le_trans (hB t) (le_max_left _ _), le_trans (hB' t) (le_max_right _ _)⟩
  have hball : ∀ x ∈ ball (gpt f s) ρ, a < x 1 ∧ x 1 ≤ Bt ∧ |x 0 - s| < 1 / 2 := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have h0 := (comp_le (x - gpt f s)).1; have h1 := (comp_le (x - gpt f s)).2
    simp only [PiLp.sub_apply, gpt0, gpt1] at h0 h1
    have hr1 : ρ ≤ 1 / 2 := min_le_left _ _
    have hr2 : ρ ≤ (f s - a) / 2 := min_le_right _ _
    refine ⟨?_, ?_, by linarith⟩
    · linarith [(abs_le.1 (le_trans h1 hx.le)).1]
    · have := (abs_le.1 (hBf s)).2
      simp only [Bt]; linarith [(abs_le.1 (le_trans h1 hx.le)).2, le_max_left Bf Bg]
  have hsepf : ∀ x ∈ ball (gpt f s) ρ, ∀ t, 2 ≤ |t - s| → 1 ≤ ‖x - gpt f t‖ ∧ 1 ≤ ‖x - gpt g t‖ :=
    fun x hx t ht => by
      have h0 := (hball x hx).2.2
      have e1 : 1 ≤ |x 0 - t| := by
        have := abs_sub_abs_le_abs_sub (t - s) (x 0 - s)
        rw [show t - s - (x 0 - s) = -(x 0 - t) by ring, abs_neg] at this; linarith
      constructor
      · exact le_trans e1 (by simpa [gpt0] using (comp_le (x - gpt f t)).1)
      · exact le_trans e1 (by simpa [gpt0] using (comp_le (x - gpt g t)).1)
  have hne1 : ∀ (h : ℝ → ℝ) x t, 1 ≤ ‖x - gpt h t‖ → x ≠ gpt h t := fun h x t hs e => by
    rw [e, sub_self, norm_zero] at hs; linarith
  set d : R2 → ℝ → (R2 →L[ℝ] ℂ) := fun x t =>
    (φ t * (arcDen f t : ℂ)) • Mf f k a x t - (φ t * (arcDen g t : ℂ)) • Mf g k a x t with hd
  have hd0 : ∀ x t, |t - s| < 2 → d x t = 0 := fun x t ht => by
    simp only [d, Mf, hgpt t ht, hN t ht, hnuT t ht, sub_self]
  set K := 2 * (max Mψ 0 * (1 + Bd) * (max Cf 0 * 2 ^ (3 / 2 : ℝ)))
  have hBd0 : 0 ≤ 1 + Bd := by linarith [le_trans (abs_nonneg _) (hBd 0).1]
  have hMB : 0 ≤ max Mψ 0 * (1 + Bd) := mul_nonneg (le_max_right _ _) hBd0
  have hK0 : 0 ≤ K := mul_nonneg zero_le_two (mul_nonneg hMB
    (mul_nonneg (le_max_right _ _) (by positivity)))
  have hdb : ∀ x ∈ ball (gpt f s) ρ, ∀ t, ‖d x t‖ ≤ K * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
    intro x hx t
    have hw0 : 0 ≤ (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    by_cases ht : |t - s| < 2
    · rw [hd0 x t ht, norm_zero]; exact mul_nonneg hK0 hw0
    push_neg at ht
    obtain ⟨hxa, hxB, hx0⟩ := hball x hx
    have hsh := decay_shift (x 0) s t (by linarith)
    have term : ∀ (h : ℝ → ℝ), (∀ t, |h t| ≤ Bf ∨ |h t| ≤ Bg) → (∀ t, a < h t) →
        (∀ t, |deriv h t| ≤ Bd) → 1 ≤ ‖x - gpt h t‖ →
        ‖(φ t * (arcDen h t : ℂ)) • Mf h k a x t‖ ≤
          max Mψ 0 * (1 + Bd) * (max Cf 0 * 2 ^ (3 / 2 : ℝ)) * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
      intro h hhb hha hhd hsep
      have hy1 : a < gpt h t 1 := by rw [gpt1]; exact hha t
      have hy2 : gpt h t 1 ≤ Bt := by
        rw [gpt1]
        rcases hhb t with h1 | h1
        · have := (abs_le.1 h1).2; simp only [Bt]; linarith [le_max_left Bf Bg]
        · have := (abs_le.1 h1).2; simp only [Bt]; linarith [le_max_right Bf Bg]
      have hC := (hCf x (gpt h t) hxa hxB hy1 hy2 hsep (normalUp h t)
        (by rw [normalUp_norm])).2.2.2.2.1
      rw [gpt0] at hC
      have hA := arcDen_le h Bd hhd t
      refine le_trans (smul_norm' _ _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.1]
      have h1 : ‖φ t‖ * arcDen h t ≤ max Mψ 0 * (1 + Bd) :=
        mul_le_mul (le_trans (hMψ t) (le_max_left _ _)) hA.2 hA.1 (le_max_right _ _)
      have h2 : ‖Mf h k a x t‖ ≤ max Cf 0 * 2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
        unfold Mf
        calc _ ≤ Cf * (1 + |x 0 - t|) ^ (-(3 / 2 : ℝ)) := hC
          _ ≤ max Cf 0 * (2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul (le_max_left _ _) hsh (Real.rpow_nonneg (by positivity) _) (le_max_right _ _)
          _ = _ := by ring
      calc _ ≤ max Mψ 0 * (1 + Bd) * (max Cf 0 * 2 ^ (3 / 2 : ℝ) * (1 + |s - t|) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) hMB
        _ = _ := by ring
    have t1 := term f (fun t => Or.inl (hBf t)) ha (fun t => (hBd t).1) (hsepf x hx t ht).1
    have t2 := term g (fun t => Or.inr (hBg t)) hga (fun t => (hBd t).2) (hsepf x hx t ht).2
    calc ‖d x t‖ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add t1 t2
      _ = _ := by simp only [K]; ring
  have hφc : Continuous φ := hφ.1.1
  have cterm : ∀ (h : ℝ → ℝ), Continuous h → Continuous (deriv h) → (∀ t, a < h t) →
      ∀ x, a < x 1 → ∀ t, x ≠ gpt h t →
      ContinuousAt (fun p : R2 × ℝ => (φ p.2 * (arcDen h p.2 : ℂ)) • Mf h k a p.1 p.2) (x, t) := by
    intro h hh hhc hha x hxa t hne
    exact ((hφc.mul (Complex.continuous_ofReal.comp (arcDen_cont h hhc))).comp
      continuous_snd).continuousAt.smul (Mf_jcont h hh hhc k hk a hha x hxa t hne)
  have hdc : ∀ x ∈ ball (gpt f s) ρ, Continuous (d x) := by
    intro x hx
    obtain ⟨hxa, _, _⟩ := hball x hx
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : |t - s| < 2
    · have ho : IsOpen {u : ℝ | |u - s| < 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      have hev : d x =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [ho.mem_nhds ht] with u hu using hd0 x u hu
      exact continuousAt_const.congr hev.symm
    push_neg at ht
    have hin : Continuous fun u : ℝ => (x, u) := continuous_const.prodMk continuous_id
    have c1' := (cterm f hf0 hf.2.1 ha x hxa t (hne1 f x t (hsepf x hx t ht).1)).comp
      (f := fun u : ℝ => (x, u)) hin.continuousAt
    have c2' := (cterm g hg0 hg.2.1 hga x hxa t (hne1 g x t (hsepf x hx t ht).2)).comp
      (f := fun u : ℝ => (x, u)) hin.continuousAt
    exact c1'.sub c2'
  have hbm : ball (gpt f s) ρ ∈ 𝓝 (gpt f s) := ball_mem_nhds _ hρ
  have hxs : gpt f s ∈ ball (gpt f s) ρ := mem_ball_self hρ
  have hdom : Integrable fun t : ℝ => K * (1 + |s - t|) ^ (-(3 / 2 : ℝ)) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    have h2 := h.comp_sub_left s
    exact (by simpa [Real.norm_eq_abs, Function.comp_def] using h2 :
      Integrable fun t : ℝ => (1 + |s - t|) ^ (-(3 / 2 : ℝ))).const_mul K
  have hDc : Tendsto (fun x => ∫ t, d x t) (𝓝 (gpt f s)) (𝓝 (∫ t, d (gpt f s) t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom ?_
    · filter_upwards [hbm] with x hx using (hdc x hx).aestronglyMeasurable
    · filter_upwards [hbm] with x hx using Eventually.of_forall (hdb x hx)
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : |t - s| < 2
      · simp only [hd0 _ t ht]; exact tendsto_const_nhds
      push_neg at ht
      have hxa := (hball _ hxs).1
      have hin : Continuous fun x : R2 => (x, t) := continuous_id.prodMk continuous_const
      have c1' := (cterm f hf0 hf.2.1 ha _ hxa t (hne1 f _ t (hsepf _ hxs t ht).1)).comp
        (f := fun x : R2 => (x, t)) hin.continuousAt
      have c2' := (cterm g hg0 hg.2.1 hga _ hxa t (hne1 g _ t (hsepf _ hxs t ht).2)).comp
        (f := fun x : R2 => (x, t)) hin.continuousAt
      exact (c1'.sub c2').tendsto
  have hsplit : ∀ x ∈ ball (gpt f s) ρ, x 1 ≠ f (x 0) →
      fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x =
        fderiv ℝ (fun y => doubleLayer g k a 1 φ y) x + ∫ t, d x t := by
    intro x hx hxΓ
    obtain ⟨hxa, _, hx0⟩ := hball x hx
    have hgx : g (x 0) = f (x 0) := hgeq _ (by linarith)
    obtain ⟨hFf, hFfi⟩ := dl_hasF_off f hf k hk α a ha φ hφ x hxa hxΓ
    obtain ⟨hFg, hFgi⟩ := dl_hasF_off g hg k hk α a hga φ hφg x hxa (by rw [hgx]; exact hxΓ)
    rw [hFf.fderiv, hFg.fderiv]
    have e3 : ∫ t, d x t = (∫ t, (φ t * (arcDen f t : ℂ)) • Mf f k a x t) -
        ∫ t, (φ t * (arcDen g t : ℂ)) • Mf g k a x t := integral_sub hFfi hFgi
    rw [e3]; simp only [Mf]; abel
  have hU : ∀ x ∈ ball (gpt f s) ρ, g (x 0) = f (x 0) := fun x hx =>
    hgeq _ (by linarith [(hball x hx).2.2])
  have hfp : 𝓝[Dplus g] (gpt g s) = 𝓝[Dplus f] (gpt f s) := by
    rw [hpt]; refine nhdsWithin_eq_nhdsWithin' hbm ?_
    ext x; simp only [mem_inter_iff, Dplus, mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> [rwa [hU x h2] at h1; rwa [hU x h2]]
  have hfm : 𝓝[Dminus g] (gpt g s) = 𝓝[Dminus f] (gpt f s) := by
    rw [hpt]; refine nhdsWithin_eq_nhdsWithin' hbm ?_
    ext x; simp only [mem_inter_iff, Dminus, mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> [rwa [hU x h2] at h1; rwa [hU x h2]]
  obtain ⟨c, Hp, Hm⟩ := dl_ncont_haf g hg k hk α hα0 hα1 a hga hgaf φ hφg s
  rw [hfp, hnorm] at Hp
  rw [hfm, hnorm] at Hm
  have hcl' : Continuous fun L : R2 →L[ℝ] ℂ => L (normal f s) :=
    continuous_id.clm_apply continuous_const
  refine ⟨c + (∫ t, d (gpt f s) t) (normal f s), ?_, ?_⟩
  · have hsum := Hp.add ((hcl'.tendsto _).comp (hDc.mono_left (nhdsWithin_le_nhds (s := Dplus f))))
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hbm] with x hx hxb
    have hxΓ : x 1 ≠ f (x 0) := ne_of_gt hx
    simp only [Function.comp_apply]
    rw [hsplit x hxb hxΓ, ContinuousLinearMap.add_apply]
  · have hsum := Hm.add ((hcl'.tendsto _).comp (hDc.mono_left (nhdsWithin_le_nhds (s := Dminus f))))
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hbm] with x hx hxb
    have hxΓ : x 1 ≠ f (x 0) := ne_of_lt hx
    simp only [Function.comp_apply]
    rw [hsplit x hxb hxΓ, ContinuousLinearMap.add_apply]

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering GCD

namespace BB
open SLN DLN

noncomputable def flv (z : R2) : R2 := pt (z 0) (-(z 1))

lemma flv_one (z : R2) : flv z 1 = -(z 1) := by simp [flv, pt]

lemma norm_flv (z : R2) : ‖flv z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [flv, pt]

lemma Pimp_neg' (k : ℝ) (z : R2) : Pimp k (-1) z = Pimp k 1 (flv z) := by
  unfold Pimp
  rw [norm_flv, flv_one]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  push_cast
  ring_nf

noncomputable def flL : R2 ≃ₗ[ℝ] R2 where
  toFun := flv
  invFun := flv
  map_add' x y := by ext i; fin_cases i <;> simp [flv, pt] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [flv, pt]
  left_inv x := by ext i; fin_cases i <;> simp [flv, pt]
  right_inv x := by ext i; fin_cases i <;> simp [flv, pt]

noncomputable def FE' : R2 ≃L[ℝ] R2 := flL.toContinuousLinearEquiv

lemma FE'_apply (x : R2) : FE' x = flv x := rfl
lemma FE'_zero (x : R2) : FE' x 0 = x 0 := by simp [FE'_apply, flv, pt]
lemma FE'_one (x : R2) : FE' x 1 = -(x 1) := by simp [FE'_apply, flv, pt]
lemma norm_FE' (x : R2) : ‖FE' x‖ = ‖x‖ := norm_flv x
lemma Phi_FE' (k : ℝ) (x y : R2) : Phi k (FE' x) (FE' y) = Phi k x y := by
  unfold Phi
  rw [← map_sub, norm_FE']

lemma refl_FE' (a : ℝ) (y : R2) :
    RoughSurfaceScattering.refl (-a) (FE' y) = FE' (RoughSurfaceScattering.refl a y) := by
  ext i; fin_cases i <;> simp [RoughSurfaceScattering.refl, pt, FE'_apply, flv] <;> ring

lemma Gimp_FE' (k a : ℝ) (x y : R2) : Gimp k a (-1) x y = Gimp k (-a) 1 (FE' x) (FE' y) := by
  unfold Gimp
  rw [refl_FE', Phi_FE', Phi_FE', Pimp_neg', ← map_sub]
  rfl

lemma gpt_neg' (f : ℝ → ℝ) (t : ℝ) : gpt (-f) t = FE' (gpt f t) := by
  ext i; fin_cases i <;> simp [gpt, pt, FE'_apply, flv]

lemma deriv_negf' (f : ℝ → ℝ) : deriv (-f) = -deriv f := by
  funext t; exact deriv.neg

lemma arcDen_neg' (f : ℝ → ℝ) (t : ℝ) : arcDen (-f) t = arcDen f t := by
  simp [arcDen, deriv_negf']

lemma normalUp_neg' (f : ℝ → ℝ) (t : ℝ) : normalUp (-f) t = -FE' (normalUp f t) := by
  ext i; fin_cases i <;> simp [normalUp, normal, arcDen, deriv_negf', pt, FE'_apply, flv]

lemma normal_neg' (f : ℝ → ℝ) (t : ℝ) : FE' (normal f t) = -normal (-f) t := by
  have h1 : normal f t = -normalUp f t := by simp [normalUp]
  have h2 : normal (-f) t = -normalUp (-f) t := by simp [normalUp]
  rw [h1, h2, normalUp_neg', map_neg]; simp

lemma DL_FE' (f : ℝ → ℝ) (k a : ℝ) (φ : ℝ → ℂ) (x : R2) :
    doubleLayer f k a (-1) φ x = -doubleLayer (-f) k (-a) 1 φ (FE' x) := by
  unfold doubleLayer
  rw [← integral_neg]
  congr 1; funext t
  have e : (fun y => Gimp k a (-1) x y) = (fun w => Gimp k (-a) 1 (FE' x) w) ∘ FE' := by
    funext y; simp [Gimp_FE']
  rw [e, ContinuousLinearEquiv.comp_right_fderiv, gpt_neg', normalUp_neg', arcDen_neg']
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    map_neg]
  ring

lemma hf_neg' (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) : IsBC1Alpha 1 (-f) := by
  obtain ⟨hd, hc, ⟨C1, h1⟩, ⟨C2, h2⟩, ⟨C3, h3⟩⟩ := hf
  refine ⟨hd.neg, ?_, ⟨C1, fun t => ?_⟩, ⟨C2, fun t => ?_⟩, ⟨C3, fun s t => ?_⟩⟩
  · rw [deriv_negf']; exact hc.neg
  · simpa using h1 t
  · rw [deriv_negf']; simpa using h2 t
  · rw [deriv_negf']
    have := h3 s t
    simp only [Pi.neg_apply]
    rw [show -deriv f s - -deriv f t = -(deriv f s - deriv f t) by ring, abs_neg]
    exact this

lemma f_le' (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (t : ℝ) : f t ≤ fsup f := by
  obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
  exact le_ciSup ⟨C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ t

lemma FE'_Dminus (f : ℝ → ℝ) (x : R2) : x ∈ Dminus f ↔ FE' x ∈ Dplus (-f) := by
  simp only [Dminus, Dplus, mem_setOf_eq, FE'_zero, FE'_one, Pi.neg_apply]; constructor <;> intro h <;> linarith

lemma FE'_Dplus (f : ℝ → ℝ) (x : R2) : x ∈ Dplus f ↔ FE' x ∈ Dminus (-f) := by
  simp only [Dminus, Dplus, mem_setOf_eq, FE'_zero, FE'_one, Pi.neg_apply]; constructor <;> intro h <;> linarith

lemma FE'_tendsto (f : ℝ → ℝ) (s : ℝ) :
    Tendsto FE' (𝓝[Dminus f] (gpt f s)) (𝓝[Dplus (-f)] (gpt (-f) s)) ∧
    Tendsto FE' (𝓝[Dplus f] (gpt f s)) (𝓝[Dminus (-f)] (gpt (-f) s)) := by
  have hc : Tendsto FE' (𝓝 (gpt f s)) (𝓝 (gpt (-f) s)) := by
    rw [gpt_neg']; exact FE'.continuous.tendsto _
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using (FE'_Dminus f x).1 hx
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using (FE'_Dplus f x).1 hx

/-- The lower double layer's normal derivative has the same limit from `D⁺` as from `D⁻`. -/
theorem lower_ncont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) (b : ℝ) (hb : ∀ t, f t < b) (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (s : ℝ)
    (b1 : ℂ) (hb1 : Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k b (-1) φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 b1)) :
    Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k b (-1) φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 b1) := by
  have hfn := hf_neg' f hf
  have hφn : IsBC1AlphaGam (-f) α φ := bc1_transfer f (-f) hf hfn α hα0 hα1.le φ hφ
  obtain ⟨c, hcp, hcm⟩ := dl_ncont (-f) hfn k hk α hα0 hα1 (-b) (fun t => by simp; linarith [hb t])
    φ hφn s
  set DL := fun y => doubleLayer (-f) k (-b) 1 φ y
  have e : ∀ x, fderiv ℝ (fun y => doubleLayer f k b (-1) φ y) x (normal f s) =
      fderiv ℝ DL (FE' x) (normal (-f) s) := by
    intro x
    have hfun : (fun y => doubleLayer f k b (-1) φ y) = (fun z => -DL z) ∘ FE' := by
      funext y; simp [DL, DL_FE']
    rw [hfun, ContinuousLinearEquiv.comp_right_fderiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      normal_neg', map_neg]
    rw [show (fun z => -DL z) = -DL from rfl, fderiv_neg]; simp
  simp_rw [e] at hb1 ⊢
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have : (𝓝[Dminus f] (gpt f s)).NeBot := (ray_tendsto f hf.1 B Lf hB hL s).2.neBot
  have h1 := hcp.comp (FE'_tendsto f s).1
  have hc : c = b1 := tendsto_nhds_unique h1 hb1
  rw [← hc]
  exact hcm.comp (FE'_tendsto f s).2

end BB

end

section

open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering



noncomputable def Lam (w : R2) : ℝ := ‖w‖ ^ 2 * Real.log (‖w‖ ^ 2)

noncomputable def Lam' (w : R2) : R2 →L[ℝ] ℝ :=
  (Real.log (‖w‖ ^ 2) + 1) • (2 • innerSL ℝ w)

lemma Lam_eq (w : R2) : Lam w = ‖w‖ * (2 * (‖w‖ * Real.log ‖w‖)) := by
  rw [Lam, Real.log_pow]; push_cast; ring

lemma norm_Lam' (w : R2) : ‖Lam' w‖ = 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖| := by
  rw [Lam', two_nsmul, ← two_smul ℝ, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two, Real.log_pow]
  rw [show |(↑(2:ℕ) * Real.log ‖w‖ + 1)| * (2 * ‖w‖) = 2 * (|(↑(2:ℕ) * Real.log ‖w‖ + 1)| * ‖w‖)
    by ring, ← abs_of_nonneg (norm_nonneg w), ← abs_mul, abs_of_nonneg (norm_nonneg w)]
  push_cast; ring_nf

lemma tendsto_mul_log_norm :
    Tendsto (fun w : R2 => ‖w‖ * Real.log ‖w‖) (𝓝 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.comp continuous_norm).tendsto (0 : R2)
  simpa [Function.comp_def] using h

lemma Lam_hasFDerivAt (w : R2) : HasFDerivAt Lam (Lam' w) w := by
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, sub_zero]
    have hL0 : Lam 0 = 0 := by simp [Lam]
    rw [hL0]
    simp only [sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have := tendsto_mul_log_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c / 2))
    filter_upwards [this] with h hh
    rw [Real.dist_eq, sub_zero] at hh
    simp only [ContinuousLinearMap.zero_apply, sub_zero]
    rw [Lam_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg h), abs_mul, abs_two]
    nlinarith [norm_nonneg h]
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    have := (Real.hasDerivAt_mul_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    exact this

lemma Lam'_continuous : Continuous Lam' := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun w => (norm_Lam' w).le) ?_
    have : Tendsto (fun w : R2 => 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖|) (𝓝 0) (𝓝 (2 * |2 * 0 + ‖(0:R2)‖|)) :=
      ((tendsto_mul_log_norm.const_mul 2).add (continuous_norm.tendsto 0)).abs.const_mul 2
    simpa using this
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    unfold Lam'
    refine ContinuousAt.smul (f := fun w : R2 => Real.log (‖w‖ ^ 2) + 1) ?_ ((innerSL ℝ (E := R2)).continuous.const_smul (2:ℕ)).continuousAt
    exact ((Real.continuousAt_log hN).comp (f := fun w : R2 => ‖w‖ ^ 2) (by fun_prop)).add continuousAt_const

lemma Lam_contDiff : ContDiff ℝ 1 Lam :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨Lam', Lam'_continuous, Lam_hasFDerivAt⟩


lemma Lam'_hasFDerivAt (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt Lam' D w ∧
      ‖D‖ ≤ 2 * |Real.log (‖w‖ ^ 2) + 1| + 4 := by
  have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := (Real.hasDerivAt_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hc : HasFDerivAt (fun z : R2 => Real.log (‖z‖ ^ 2) + 1)
      ((‖w‖ ^ 2)⁻¹ • (2 • innerSL ℝ w)) w := h1.add_const 1
  have hT : HasFDerivAt (fun z : R2 => 2 • innerSL ℝ z) (2 • innerSL ℝ (E := R2)) w :=
    (innerSL ℝ (E := R2)).hasFDerivAt.const_smul 2
  have hD := hc.smul hT
  refine ⟨_, hD, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, ContinuousLinearMap.coe_smul', Pi.smul_apply]
  have h1 := abs_real_inner_le_norm u v
  have h2 := abs_real_inner_le_norm w u
  have h3 := abs_real_inner_le_norm w v
  have hNpos : 0 < ‖w‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  calc _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * |inner ℝ u v|) +
        (‖w‖ ^ 2)⁻¹ * (2 * |inner ℝ w u|) * (2 * |inner ℝ w v|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hNpos), abs_two]
        have e : ((innerSL ℝ) u) v = inner ℝ u v := rfl
        rw [e, abs_mul (2:ℝ) (inner ℝ w v), abs_two]
    _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * (‖u‖ * ‖v‖)) +
        (‖w‖ ^ 2)⁻¹ * (2 * (‖w‖ * ‖u‖)) * (2 * (‖w‖ * ‖v‖)) := by gcongr
    _ = (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖ := by
        field_simp
        ring

/-- second derivative of `Q * Lam` away from the origin -/
lemma QLam_second (Q : R2 → ℝ) (hQ : ContDiff ℝ 2 Q) (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ (fun z => Q z * Lam z)) D w ∧
      ‖D‖ ≤ |Q w| * (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) +
        2 * ‖fderiv ℝ Q w‖ * ‖Lam' w‖ + |Lam w| * ‖fderiv ℝ (fderiv ℝ Q) w‖ := by
  have hQd : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hQ1 : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  have hQ1d : Differentiable ℝ (fderiv ℝ Q) := hQ1.differentiable (by norm_num)
  have hfd : fderiv ℝ (fun z => Q z * Lam z) = fun z => Q z • Lam' z + Lam z • fderiv ℝ Q z := by
    funext z
    exact ((hQd z).hasFDerivAt.mul (Lam_hasFDerivAt z)).fderiv
  obtain ⟨DL, hDL, hDLb⟩ := Lam'_hasFDerivAt w hw
  rw [hfd]
  have hD := ((hQd w).hasFDerivAt.smul hDL).add ((Lam_hasFDerivAt w).smul (hQ1d w).hasFDerivAt)
  refine ⟨_, hD, ?_⟩
  have hb := hDLb
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have a1 := DL.le_opNorm₂ u v
  have a2 := (fderiv ℝ Q w).le_opNorm u
  have a3 := (Lam' w).le_opNorm v
  have a4 := (fderiv ℝ (fderiv ℝ Q) w).le_opNorm₂ u v
  have a5 := (Lam' w).le_opNorm u
  have a6 := (fderiv ℝ Q w).le_opNorm v
  rw [Real.norm_eq_abs] at *
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have hQ0 := abs_nonneg (Q w)
  have hL0 := abs_nonneg (Lam w)
  have hn1 := norm_nonneg (fderiv ℝ Q w)
  have hn2 := norm_nonneg (Lam' w)
  have hn3 := norm_nonneg (fderiv ℝ (fderiv ℝ Q) w)
  have hn4 := norm_nonneg DL
  calc _ ≤ |Q w| * |DL u v| + |fderiv ℝ Q w u| * |Lam' w v| +
        (|Lam w| * |fderiv ℝ (fderiv ℝ Q) w u v| + |Lam' w u| * |fderiv ℝ Q w v|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
          ((abs_add_le _ _).trans ?_)) <;> rw [abs_mul, abs_mul]
    _ ≤ |Q w| * ((2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖) +
        (‖fderiv ℝ Q w‖ * ‖u‖) * (‖Lam' w‖ * ‖v‖) +
        (|Lam w| * (‖fderiv ℝ (fderiv ℝ Q) w‖ * ‖u‖ * ‖v‖) +
          (‖Lam' w‖ * ‖u‖) * (‖fderiv ℝ Q w‖ * ‖v‖)) := by
        gcongr
        exact a1.trans (by gcongr)
    _ = _ := by ring


lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => ∑' n, c n * t ^ n) := by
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

lemma contDiff_PJ {n : WithTop ℕ∞} : ContDiff ℝ n PJ := by
  refine contDiff_powerSeries cJ (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS {n : WithTop ℕ∞} : ContDiff ℝ n PS := by
  refine contDiff_powerSeries cS (fun r hr => ?_)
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

lemma contDiff_tq (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_bF (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bF k) := by
  have h1 : ContDiff ℝ n (fun y : R2 => (PJ (tq k y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h2 : ContDiff ℝ n (fun y : R2 =>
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


lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)

lemma summable_cJ (x : ℝ) : Summable fun m => cJ m * x ^ m := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_one_div, mul_comm (|x| ^ m)]
  exact mul_le_mul_of_nonneg_right (abs_cJ_le m) (by positivity)

noncomputable def dJ (A B : ℝ) (m : ℕ) : ℝ := cJ (m + 1) * (A ^ (m + 1) - B ^ (m + 1))

noncomputable def qJ (A B : ℝ) (t : ℝ) : ℝ := ∑' m, dJ A B m * t ^ m

lemma contDiff_qJ (A B : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (qJ A B) := by
  refine contDiff_powerSeries (dJ A B) (fun r hr => ?_)
  have hs := ((Real.summable_pow_div_factorial (|A| * r)).mul_left |A|).add
    ((Real.summable_pow_div_factorial (|B| * r)).mul_left |B|)
  refine hs.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 : |cJ (m + 1)| ≤ 1 / (m.factorial : ℝ) := by
    refine (abs_cJ_le (m + 1)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hf (by exact_mod_cast Nat.factorial_le (by omega))
  have h2 : |A ^ (m + 1) - B ^ (m + 1)| ≤ |A| * |A| ^ m + |B| * |B| ^ m := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_pow, pow_succ', pow_succ']
  calc |dJ A B m| * r ^ m ≤ (1 / (m.factorial : ℝ)) * (|A| * |A| ^ m + |B| * |B| ^ m) * r ^ m := by
        rw [dJ, abs_mul]; gcongr
    _ = _ := by rw [mul_pow, mul_pow]; field_simp

lemma PJ_sub (A B t : ℝ) : PJ (A * t) - PJ (B * t) = t * qJ A B t := by
  unfold PJ qJ
  rw [← (summable_cJ (A * t)).tsum_sub (summable_cJ (B * t))]
  have hs : Summable fun m => cJ m * (A * t) ^ m - cJ m * (B * t) ^ m :=
    (summable_cJ (A * t)).sub (summable_cJ (B * t))
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, sub_self, zero_add]
  congr 1; funext m
  rw [dJ]; ring

noncomputable def bG (k : ℝ) (w : R2) : ℂ := if k = 0 then 0 else bF k w

lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring

lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]

lemma phi_diff_eq (k k1 : ℝ) (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (x y : R2) (hx : x ≠ y) :
    Phi k1 x y - Phi k x y =
      ((-(1 / (4 * Real.pi)) * (qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) * Lam (x - y)) : ℝ) : ℂ) +
        (bG k1 (x - y) - bG k (x - y)) := by
  rw [phi_decomp' k1 hk1 x y hx, phi_decomp' k hk x y hx, aF_eq, aF_eq, phi0_eq]
  have key := PJ_sub (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2)
  have keyC : (PJ (k1 ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) - (PJ (k ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) =
      ((‖x - y‖ ^ 2 * qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) : ℝ) : ℂ) := by
    rw [← key]; push_cast; ring
  unfold Lam
  push_cast
  push_cast at keyC
  linear_combination (-(1 / (4 * (Real.pi : ℂ))) * (Real.log (‖x - y‖ ^ 2) : ℂ)) * keyC


namespace DPLF

end DPLF

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering

namespace BB

noncomputable local instance instNACG_RR : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance instNACG_RC : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

lemma rlog_le (r : ℝ) (hr : 0 ≤ r) : r * |Real.log r| ≤ 1 + r ^ 2 := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h]; simp
  have h1 := Real.log_le_sub_one_of_pos h
  have h2 : -Real.log r ≤ 1 / r - 1 := by
    rw [← Real.log_inv]; have := Real.log_le_sub_one_of_pos (inv_pos.2 h); rw [one_div]; linarith
  have h3 : |Real.log r| ≤ r + 1 / r := by rw [abs_le]; constructor <;> linarith [one_div_pos.2 h]
  calc r * |Real.log r| ≤ r * (r + 1 / r) := mul_le_mul_of_nonneg_left h3 hr
    _ = 1 + r ^ 2 := by field_simp; ring

/-- Second derivative of `Φ_{k₁} - Φ_k` (as a function of `z = x - y`) is `O(1 + |log |z|²|)`. -/
lemma Dd_d2_bound (k1 k : ℝ) (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (Z : ℝ) (hZ : 0 ≤ Z) :
    ∃ C, ∀ z : R2, z ≠ 0 → ‖z‖ ≤ Z → ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℂ,
      HasFDerivAt (fderiv ℝ (fun w => Phi k1 w 0 - Phi k w 0)) D z ∧
      ‖D‖ ≤ C * (1 + |Real.log (‖z‖ ^ 2)|) := by
  set Q : R2 → ℝ := fun w => -(1 / (4 * Real.pi)) * qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖w‖ ^ 2)
  have hQ : ContDiff ℝ 2 Q :=
    contDiff_const.mul ((contDiff_qJ _ _).comp (contDiff_norm_sq ℝ))
  set V : R2 → ℂ := fun w => bG k1 w - bG k w
  have hV : ContDiff ℝ 2 V := (contDiff_bG k1).sub (contDiff_bG k)
  have hQ1 : Continuous (fderiv ℝ Q) := hQ.continuous_fderiv (by norm_num)
  have hQ2 : Continuous (fderiv ℝ (fderiv ℝ Q)) := by
    have : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
    exact this.continuous_fderiv (by norm_num)
  have hV1 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by norm_num)
  have hV2 : Continuous (fderiv ℝ (fderiv ℝ V)) := hV1.continuous_fderiv (by norm_num)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    hQ.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn hQ1.continuousOn
  obtain ⟨M2, hM2'⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    (f := fun w => ‖fderiv ℝ (fderiv ℝ Q) w‖) hQ2.norm.continuousOn
  obtain ⟨M3, hM3'⟩ := (isCompact_closedBall (0 : R2) Z).exists_bound_of_continuousOn
    (f := fun w => ‖fderiv ℝ (fderiv ℝ V) w‖) hV2.norm.continuousOn
  have hM2 : ∀ w ∈ closedBall (0 : R2) Z, ‖fderiv ℝ (fderiv ℝ Q) w‖ ≤ M2 := fun w hw => by
    simpa using hM2' w hw
  have hM3 : ∀ w ∈ closedBall (0 : R2) Z, ‖fderiv ℝ (fderiv ℝ V) w‖ ≤ M3 := fun w hw => by
    simpa using hM3' w hw
  set L1 := 2 * (2 * (1 + Z ^ 2) + Z)
  set L2 := 2 * Z * (1 + Z ^ 2)
  refine ⟨|M0| * 6 + 2 * |M1| * L1 + L2 * |M2| + |M3| + 1, fun z hz hzZ => ?_⟩
  have hzb : z ∈ closedBall (0 : R2) Z := by simpa using hzZ
  obtain ⟨DU, hDU, hDUb⟩ := QLam_second Q hQ z hz
  -- eventual equality of the first derivatives
  have hev : (fun w => Phi k1 w 0 - Phi k w 0) =ᶠ[𝓝 z] fun w => ((Q w * Lam w : ℝ) : ℂ) + V w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [phi_diff_eq k k1 hk hk1 w 0 hw]; simp only [sub_zero, Q, V]; push_cast; ring
  have hU1 : Differentiable ℝ (fun w => Q w * Lam w) :=
    (hQ.differentiable (by norm_num)).mul (Lam_contDiff.differentiable one_ne_zero)
  have hfd : ∀ w, fderiv ℝ (fun w => ((Q w * Lam w : ℝ) : ℂ) + V w) w =
      (ContinuousLinearMap.compL ℝ R2 ℝ ℂ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)) (fderiv ℝ (fun w => Q w * Lam w) w) +
        fderiv ℝ V w := by
    intro w
    have h1 : HasFDerivAt (fun w => ((Q w * Lam w : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun w => Q w * Lam w) w)) w :=
      ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasFDerivAt (x := Q w * Lam w)).comp w (hU1 w).hasFDerivAt
    exact (h1.add ((hV.differentiable (by norm_num)) w).hasFDerivAt).fderiv
  have hev2 : fderiv ℝ (fun w => Phi k1 w 0 - Phi k w 0) =ᶠ[𝓝 z] fun w =>
      (ContinuousLinearMap.compL ℝ R2 ℝ ℂ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)) (fderiv ℝ (fun w => Q w * Lam w) w) +
        fderiv ℝ V w := by
    filter_upwards [hev.fderiv (𝕜 := ℝ)] with w hw
    rw [hw, hfd]
  set Cc := ContinuousLinearMap.compL ℝ R2 ℝ ℂ (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
  have hD : HasFDerivAt (fun w => Cc (fderiv ℝ (fun w => Q w * Lam w) w) + fderiv ℝ V w)
      (Cc.comp DU + fderiv ℝ (fderiv ℝ V) z) z :=
    (Cc.hasFDerivAt.comp z hDU).add ((hV1.differentiable one_ne_zero) z).hasFDerivAt
  refine ⟨_, hD.congr_of_eventuallyEq hev2, ?_⟩
  -- the bound
  have hCc : ∀ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, ‖Cc.comp D‖ ≤ ‖D‖ := by
    intro D
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have e : (Cc.comp D) v u = ((D v u : ℝ) : ℂ) := rfl
    rw [e, Complex.norm_real]
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have hr := norm_nonneg z
  have hlog : |Real.log (‖z‖ ^ 2) + 1| ≤ |Real.log (‖z‖ ^ 2)| + 1 := by
    have := abs_add_le (Real.log (‖z‖ ^ 2)) 1; simpa using this
  have hLam' : ‖Lam' z‖ ≤ L1 := by
    rw [norm_Lam']
    have := rlog_le ‖z‖ hr
    have h2 : |2 * (‖z‖ * Real.log ‖z‖) + ‖z‖| ≤ 2 * (1 + Z ^ 2) + Z := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_two]
      have : 1 + ‖z‖ ^ 2 ≤ 1 + Z ^ 2 := by nlinarith
      nlinarith
    simp only [L1]; linarith
  have hLam : |Lam z| ≤ L2 := by
    rw [Lam_eq, abs_mul, abs_of_nonneg hr, abs_mul, abs_two, abs_mul, abs_of_nonneg hr]
    have := rlog_le ‖z‖ hr
    have : 1 + ‖z‖ ^ 2 ≤ 1 + Z ^ 2 := by nlinarith
    simp only [L2]
    have h3 : ‖z‖ * |Real.log ‖z‖| ≤ 1 + Z ^ 2 := by linarith
    calc ‖z‖ * (2 * (‖z‖ * |Real.log ‖z‖|)) ≤ Z * (2 * (1 + Z ^ 2)) :=
          mul_le_mul hzZ (by linarith) (by positivity) hZ
      _ = 2 * Z * (1 + Z ^ 2) := by ring
  have hq0 : |Q z| ≤ |M0| := le_trans (by simpa using hM0 z hzb) (le_abs_self _)
  have hq1 : ‖fderiv ℝ Q z‖ ≤ |M1| := le_trans (hM1 z hzb) (le_abs_self _)
  have hq2 : ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ |M2| := le_trans (hM2 z hzb) (le_abs_self _)
  have hv2 : ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ |M3| := le_trans (hM3 z hzb) (le_abs_self _)
  set lg := |Real.log (‖z‖ ^ 2)|
  have hlg : 0 ≤ lg := abs_nonneg _
  have hL1 : 0 ≤ L1 := by positivity
  have hL2 : 0 ≤ L2 := by positivity
  have hDU' : ‖DU‖ ≤ |M0| * (2 * (lg + 1) + 4) + 2 * |M1| * L1 + L2 * |M2| := by
    refine le_trans hDUb ?_
    have a1 : |Q z| * (2 * |Real.log (‖z‖ ^ 2) + 1| + 4) ≤ |M0| * (2 * (lg + 1) + 4) :=
      mul_le_mul hq0 (by linarith) (by positivity) (abs_nonneg _)
    have a2 : 2 * ‖fderiv ℝ Q z‖ * ‖Lam' z‖ ≤ 2 * |M1| * L1 := by
      have := mul_le_mul hq1 hLam' (norm_nonneg _) (abs_nonneg _); linarith
    have a3 : |Lam z| * ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ L2 * |M2| :=
      mul_le_mul hLam hq2 (norm_nonneg _) hL2
    linarith
  calc ‖Cc.comp DU + fderiv ℝ (fderiv ℝ V) z‖ ≤ ‖DU‖ + |M3| := by
        refine le_trans (norm_add_le _ _) (add_le_add (hCc DU) hv2)
    _ ≤ 1 * (|M0| * (2 * (lg + 1) + 4) + 2 * |M1| * L1 + L2 * |M2|) + |M3| := by
        linarith
    _ ≤ (|M0| * 6 + 2 * |M1| * L1 + L2 * |M2| + |M3| + 1) * (1 + lg) := by
        have : 0 ≤ |M0| := abs_nonneg _
        have : 0 ≤ 2 * |M1| * L1 := by positivity
        have : 0 ≤ L2 * |M2| := by positivity
        have : 0 ≤ |M3| := abs_nonneg _
        nlinarith

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering

namespace BB
open SLN DLN

noncomputable local instance instNACG_RC3 : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

lemma Phi_sub0 (k : ℝ) (x y : R2) : Phi k x y = Phi k (x - y) 0 := by
  simp [Phi]

/-- Mixed derivative of the singular difference `Φ_{k₁}(x,y) - Φ_k(x,y)`. -/
lemma mixS_bound (k1 k : ℝ) (hk1 : 0 < k1) (hk : 0 < k) (Z : ℝ) (hZ : 0 ≤ Z) :
    ∃ C, ∀ x y : R2, x ≠ y → ‖x - y‖ ≤ Z → ∀ v : R2,
      ‖fderiv ℝ (fun z => fderiv ℝ (fun y' => Phi k1 z y' - Phi k z y') y v) x‖ ≤
        C * (1 + |Real.log (‖x - y‖ ^ 2)|) * ‖v‖ := by
  obtain ⟨C, hC⟩ := Dd_d2_bound k1 k hk.le hk1.le Z hZ
  refine ⟨C, fun x y hxy hZ' v => ?_⟩
  set F : R2 → ℂ := fun w => Phi k1 w 0 - Phi k w 0
  have hFd : ∀ w : R2, w ≠ 0 → DifferentiableAt ℝ F w := fun w hw => by
    have hev : F =ᶠ[𝓝 w] fun w => GCD.PhiZ k1 w - GCD.PhiZ k w := by
      filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
      simp only [F]
      rw [GCD.Phi_eq_PhiZ k1 hk1 _ _ hw', GCD.Phi_eq_PhiZ k hk _ _ hw']; simp
    have h := ((GCD.contDiffAt_PhiZ k1 w hw).sub (GCD.contDiffAt_PhiZ k w hw)).differentiableAt
      (by norm_num)
    exact h.congr_of_eventuallyEq hev
  have hinner : ∀ z : R2, z ≠ y →
      fderiv ℝ (fun y' => Phi k1 z y' - Phi k z y') y v = -(fderiv ℝ F (z - y) v) := by
    intro z hz
    have e : (fun y' => Phi k1 z y' - Phi k z y') = fun y' => F (z - y') := by
      funext y'; simp only [F]; rw [Phi_sub0 k1 z y', Phi_sub0 k z y']
    rw [e]
    have hd := (hFd (z - y) (sub_ne_zero.2 hz)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub z)
    rw [show (fun y' => F (z - y')) = F ∘ (fun y' => z - y') from rfl, hd.fderiv]
    simp
  obtain ⟨D, hD, hDb⟩ := hC (x - y) (sub_ne_zero.2 hxy) hZ'
  have hev : (fun z => fderiv ℝ (fun y' => Phi k1 z y' - Phi k z y') y v) =ᶠ[𝓝 x]
      fun z => -(fderiv ℝ F (z - y) v) := by
    filter_upwards [isOpen_ne.mem_nhds hxy] with z hz using hinner z hz
  have hD' : HasFDerivAt (fun z => -(fderiv ℝ F (z - y) v))
      (-((ContinuousLinearMap.apply ℝ ℂ v).comp D)) x := by
    have h1 := hD.comp x ((hasFDerivAt_id x).sub_const y)
    have h2 := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt).comp x h1
    exact h2.neg
  rw [(hD'.congr_of_eventuallyEq hev).fderiv, norm_neg]
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := le_trans (norm_nonneg _) hDb; positivity) fun u => ?_
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.apply_apply]
  calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖D‖ * ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ C * (1 + |Real.log (‖x - y‖ ^ 2)|) * ‖u‖ * ‖v‖ := by
        gcongr
    _ = _ := by ring

/-- The regular part of `G⁺ - G⁻`. -/
noncomputable def Rk (kp km hm hp : ℝ) (x y : R2) : ℂ :=
  QQ kp (x - refl hm y) - QQ km (flv (x - refl hp y))

lemma PhiZ_flv (k : ℝ) (w : R2) : GCD.PhiZ k (flv w) = GCD.PhiZ k w := by
  simp [GCD.PhiZ, GCD.aF, GCD.bF, GCD.tq, norm_flv]

lemma K_split (kp km hm hp : ℝ) (hkp : 0 < kp) (hkm : 0 < km) (x y : R2)
    (h1 : 0 < (x - refl hm y) 1) (h2 : 0 < 2 * hp - x 1 - y 1) :
    Gimp kp hm 1 x y - Gimp km hp (-1) x y = (Phi kp x y - Phi km x y) + Rk kp km hm hp x y := by
  have hne1 : x ≠ refl hm y := fun e => by rw [e, sub_self] at h1; simp at h1
  have hw : (x - refl hp y) 1 = x 1 + y 1 - 2 * hp := by simp [RoughSurfaceScattering.refl, pt]; ring
  have hne2 : x ≠ refl hp y := fun e => by
    have : (x - refl hp y) 1 = 0 := by rw [e, sub_self]; rfl
    rw [hw] at this; linarith
  unfold Gimp Rk QQ
  rw [GCD.Phi_eq_PhiZ kp hkp _ _ hne1, GCD.Phi_eq_PhiZ km hkm _ _ hne2, Pimp_neg', PhiZ_flv]
  ring

lemma flv_refl1 (hp : ℝ) (x y : R2) : flv (x - refl hp y) 1 = 2 * hp - x 1 - y 1 := by
  simp [flv, pt, RoughSurfaceScattering.refl]; ring

lemma Rk_cd (kp km hm hp : ℝ) (hkp : 0 < kp) (hkm : 0 < km) (x y : R2)
    (h1 : 0 < (x - refl hm y) 1) (h2 : 0 < 2 * hp - x 1 - y 1) :
    ContDiffAt ℝ 2 (fun p : R2 × R2 => Rk kp km hm hp p.1 p.2) (x, y) := by
  have hsub : ∀ a, ContDiff ℝ 2 (fun p : R2 × R2 => p.1 - refl a p.2) := fun a =>
    contDiff_fst.sub ((GCD.contDiff_refl a).comp contDiff_snd)
  have hfl : ContDiff ℝ 2 (fun w : R2 => flv w) := (FE'.toContinuousLinearMap).contDiff
  have c1 : ContDiffAt ℝ 2 (fun p : R2 × R2 => QQ kp (p.1 - refl hm p.2)) (x, y) := by
    have h : ContDiffAt ℝ 2 (QQ kp) ((fun p : R2 × R2 => p.1 - refl hm p.2) (x, y)) :=
      QQ_cd kp hkp (x - refl hm y) h1
    exact h.comp (x, y) (hsub hm).contDiffAt
  have c2 : ContDiffAt ℝ 2 (fun p : R2 × R2 => QQ km (flv (p.1 - refl hp p.2))) (x, y) := by
    have h : ContDiffAt ℝ 2 (QQ km) ((fun p : R2 × R2 => flv (p.1 - refl hp p.2)) (x, y)) :=
      QQ_cd km hkm (flv (x - refl hp y)) (by rw [flv_refl1]; exact h2)
    exact h.comp (x, y) (hfl.comp (hsub hp)).contDiffAt
  exact c1.sub c2

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering

namespace BB
open SLN DLN

/-- Mixed second derivative `∂_x(∂_y g(x,y)·v)·u`. -/
noncomputable def mixD (g : R2 × R2 → ℂ) (x y u v : R2) : ℂ :=
  fderiv ℝ (fun z => fderiv ℝ (fun y' => g (z, y')) y v) x u

lemma mixD_congr (g h : R2 × R2 → ℂ) (x y u v : R2) (hev : g =ᶠ[𝓝 (x, y)] h) :
    mixD g x y u v = mixD h x y u v := by
  unfold mixD
  have h1 : ∀ᶠ z in 𝓝 x, ∀ᶠ y' in 𝓝 y, g (z, y') = h (z, y') := by
    rw [nhds_prod_eq] at hev; exact hev.curry
  have h2 : (fun z => fderiv ℝ (fun y' => g (z, y')) y v) =ᶠ[𝓝 x]
      fun z => fderiv ℝ (fun y' => h (z, y')) y v := by
    filter_upwards [h1] with z hz
    rw [Filter.EventuallyEq.fderiv_eq (show (fun y' => g (z, y')) =ᶠ[𝓝 y] fun y' => h (z, y') from hz)]
  rw [h2.fderiv_eq]

lemma cd_eventually (g : R2 × R2 → ℂ) (x y : R2) (hg : ContDiffAt ℝ 2 g (x, y)) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fun y' => g (z, y')) y := by
  have h := hg.eventually (by simp)
  rw [nhds_prod_eq] at h
  filter_upwards [h.curry] with z hz
  have hz' := hz.self_of_nhds
  exact (hz'.differentiableAt (by norm_num)).comp y
    ((differentiableAt_const z).prodMk differentiableAt_id)

lemma mixD_add (g h : R2 × R2 → ℂ) (x y u v : R2) (hg : ContDiffAt ℝ 2 g (x, y))
    (hh : ContDiffAt ℝ 2 h (x, y)) :
    mixD (fun p => g p + h p) x y u v = mixD g x y u v + mixD h x y u v := by
  unfold mixD
  have hin : (fun z => fderiv ℝ (fun y' => g (z, y') + h (z, y')) y v) =ᶠ[𝓝 x]
      fun z => fderiv ℝ (fun y' => g (z, y')) y v + fderiv ℝ (fun y' => h (z, y')) y v := by
    filter_upwards [cd_eventually g x y hg, cd_eventually h x y hh] with z h1 h2
    rw [fderiv_fun_add h1 h2]; rfl
  rw [hin.fderiv_eq, fderiv_fun_add (mixed_diff g x y hg v) (mixed_diff h x y hh v)]
  rfl

lemma mixD_neg (g : R2 × R2 → ℂ) (x y u v : R2) (hg : ContDiffAt ℝ 2 g (x, y)) :
    mixD (fun p => -g p) x y u v = -mixD g x y u v := by
  unfold mixD
  have hin : (fun z => fderiv ℝ (fun y' => -g (z, y')) y v) =ᶠ[𝓝 x]
      fun z => -fderiv ℝ (fun y' => g (z, y')) y v := by
    filter_upwards [cd_eventually g x y hg] with z h1
    rw [show (fun y' => -g (z, y')) = -(fun y' => g (z, y')) from rfl, fderiv_neg]; rfl
  rw [hin.fderiv_eq, show (fun z => -fderiv ℝ (fun y' => g (z, y')) y v) =
    -(fun z => fderiv ℝ (fun y' => g (z, y')) y v) from rfl, fderiv_neg]
  rfl

lemma Gm_cd (k : ℝ) (hk : 0 < k) (b : ℝ) (x y : R2) (hxy : x ≠ y) (h2 : 0 < 2 * b - x 1 - y 1) :
    ContDiffAt ℝ 2 (fun p : R2 × R2 => Gimp k b (-1) p.1 p.2) (x, y) := by
  have e : (fun p : R2 × R2 => Gimp k b (-1) p.1 p.2) =
      (fun p : R2 × R2 => Gimp k (-b) 1 p.1 p.2) ∘ (fun p : R2 × R2 => (FE' p.1, FE' p.2)) := by
    funext p; simp [Gimp_FE']
  rw [e]
  have hne : FE' x ≠ FE' y := fun h => hxy (FE'.injective h)
  have hw : 0 < (FE' x - refl (-b) (FE' y)) 1 := by
    rw [PiLp.sub_apply, GCD.refl_one, FE'_one, FE'_one]; linarith
  have h := Gimp_cd2 k hk (-b) (FE' x) (FE' y) hne hw
  have hl : ContDiff ℝ 2 (fun p : R2 × R2 => (FE' p.1, FE' p.2)) :=
    (FE'.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
      (FE'.toContinuousLinearMap.contDiff.comp contDiff_snd)
  exact h.comp (x, y) hl.contDiffAt

lemma S_cd (k1 k : ℝ) (hk1 : 0 < k1) (hk : 0 < k) (x y : R2) (hxy : x ≠ y) :
    ContDiffAt ℝ 2 (fun p : R2 × R2 => Phi k1 p.1 p.2 - Phi k p.1 p.2) (x, y) := by
  have hev : (fun p : R2 × R2 => Phi k1 p.1 p.2 - Phi k p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p => GCD.PhiZ k1 (p.1 - p.2) - GCD.PhiZ k (p.1 - p.2) := by
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hxy] with p hp
    rw [GCD.Phi_eq_PhiZ k1 hk1 _ _ hp, GCD.Phi_eq_PhiZ k hk _ _ hp]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hs : ContDiff ℝ 2 (fun p : R2 × R2 => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have h1 : ContDiffAt ℝ 2 (GCD.PhiZ k1) ((fun p : R2 × R2 => p.1 - p.2) (x, y)) :=
    GCD.contDiffAt_PhiZ k1 (x - y) (sub_ne_zero.2 hxy)
  have h2 : ContDiffAt ℝ 2 (GCD.PhiZ k) ((fun p : R2 × R2 => p.1 - p.2) (x, y)) :=
    GCD.contDiffAt_PhiZ k (x - y) (sub_ne_zero.2 hxy)
  exact (h1.comp (x, y) hs.contDiffAt).sub (h2.comp (x, y) hs.contDiffAt)

lemma mixK (kp km hm hp : ℝ) (hkp : 0 < kp) (hkm : 0 < km) (x y u v : R2) (hxy : x ≠ y)
    (h1 : 0 < (x - refl hm y) 1) (h2 : 0 < 2 * hp - x 1 - y 1) :
    mixD (fun p => Gimp kp hm 1 p.1 p.2) x y u v - mixD (fun p => Gimp km hp (-1) p.1 p.2) x y u v =
      mixD (fun p => Phi kp p.1 p.2 - Phi km p.1 p.2) x y u v +
        mixD (fun p => Rk kp km hm hp p.1 p.2) x y u v := by
  have o1 : IsOpen {p : R2 × R2 | 0 < (p.1 - refl hm p.2) 1} :=
    isOpen_lt continuous_const ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_fst.sub ((refl_cont hm).comp continuous_snd))))
  have o2 : IsOpen {p : R2 × R2 | 0 < 2 * hp - p.1 1 - p.2 1} :=
    isOpen_lt continuous_const ((continuous_const.sub (c1.comp continuous_fst)).sub
      (c1.comp continuous_snd))
  have hev : (fun p : R2 × R2 => Gimp kp hm 1 p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p => Gimp km hp (-1) p.1 p.2 +
        ((Phi kp p.1 p.2 - Phi km p.1 p.2) + Rk kp km hm hp p.1 p.2) := by
    filter_upwards [o1.mem_nhds h1, o2.mem_nhds h2] with p hp1 hp2
    have := K_split kp km hm hp hkp hkm p.1 p.2 hp1 hp2
    rw [← this]; ring
  have cG := Gm_cd km hkm hp x y hxy h2
  have cS := S_cd kp km hkp hkm x y hxy
  have cR := Rk_cd kp km hm hp hkp hkm x y h1 h2
  rw [mixD_congr _ _ x y u v hev, mixD_add _ _ x y u v cG (cS.add cR), mixD_add _ _ x y u v cS cR]
  ring

/-- The `x`-normal derivative of the lower double layer, as an integral over `Γ`. -/
lemma Mfm_flip (f : ℝ → ℝ) (k b : ℝ) (x : R2) (t s : ℝ) :
    Mf (-f) k (-b) (FE' x) t (normal (-f) s) =
      mixD (fun p => Gimp k b (-1) p.1 p.2) x (gpt f t) (normal f s) (normalUp f t) := by
  unfold Mf mixD
  set m : R2 → ℂ := fun w => fderiv ℝ (fun y => Gimp k (-b) 1 w y) (gpt (-f) t) (normalUp (-f) t)
  have hin : (fun z => fderiv ℝ (fun y' => Gimp k b (-1) (z, y').1 (z, y').2) (gpt f t)
      (normalUp f t)) = fun z => -m (FE' z) := by
    funext z
    have e : (fun y' => Gimp k b (-1) (z, y').1 (z, y').2) =
        (fun w => Gimp k (-b) 1 (FE' z) w) ∘ FE' := by funext y'; simp [Gimp_FE']
    rw [e, ContinuousLinearEquiv.comp_right_fderiv]
    simp only [m, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      gpt_neg', normalUp_neg', map_neg]
    rw [neg_neg]
  rw [hin]
  have e2 : (fun z => -m (FE' z)) = (fun w => -m w) ∘ FE' := rfl
  rw [e2, ContinuousLinearEquiv.comp_right_fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    normal_neg']
  rw [show (fun w => -m w) = -m from rfl, fderiv_neg]
  simp

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering

namespace BB
open SLN DLN

noncomputable local instance instNACG_RC5 : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The kernel of `∂ₙ(D⁺ - D⁻)`. -/
noncomputable def Ek (f : ℝ → ℝ) (kp km hm hp s : ℝ) (x : R2) (t : ℝ) : ℂ :=
  Mf f kp hm x t (normal f s) - Mf (-f) km (-hp) (FE' x) t (normal (-f) s)

lemma f_ge' (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (t : ℝ) : finf f ≤ f t := by
  obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
  exact ciInf_le ⟨-C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ t

lemma log_sandwich (u r Z : ℝ) (hu : u ≠ 0) (h1 : |u| ≤ r) (h2 : r ≤ Z) :
    |Real.log (r ^ 2)| ≤ |Real.log (u ^ 2)| + |Real.log (Z ^ 2)| := by
  have hu2 : 0 < u ^ 2 := by positivity
  have hr : u ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hZ : r ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (le_trans (abs_nonneg _) h1) h2 2
  have a1 := Real.log_le_log hu2 hr
  have a2 := Real.log_le_log (lt_of_lt_of_le hu2 hr) hZ
  rw [abs_le]; constructor
  · linarith [neg_abs_le (Real.log (u ^ 2)), abs_nonneg (Real.log (Z ^ 2))]
  · linarith [le_abs_self (Real.log (Z ^ 2)), abs_nonneg (Real.log (u ^ 2))]

lemma Ek_jcont (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km hm hp s : ℝ) (hkp : 0 < kp) (hkm : 0 < km)
    (hhm : ∀ t, hm < f t) (hhp : ∀ t, f t < hp) (x : R2) (hx1 : hm < x 1) (hx2 : x 1 < hp)
    (t : ℝ) (hne : x ≠ gpt f t) :
    ContinuousAt (fun p : R2 × ℝ => Ek f kp km hm hp s p.1 p.2) (x, t) := by
  have hf0 := hf.1.continuous
  have hfc := hf.2.1
  have hfn := hf_neg' f hf
  have j1 := Mf_jcont f hf0 hfc kp hkp hm hhm x hx1 t hne
  have hne' : FE' x ≠ gpt (-f) t := by
    rw [gpt_neg']; exact fun h => hne (FE'.injective h)
  have j2 := Mf_jcont (-f) hfn.1.continuous hfn.2.1 km hkm (-hp) (fun t => by simp; linarith [hhp t])
    (FE' x) (by rw [FE'_one]; linarith) t hne'
  have hmap : Continuous fun p : R2 × ℝ => (FE' p.1, p.2) :=
    (FE'.continuous.comp continuous_fst).prodMk continuous_snd
  have j2' := ContinuousAt.comp (g := fun p : R2 × ℝ => Mf (-f) km (-hp) p.1 p.2)
    (f := fun p : R2 × ℝ => (FE' p.1, p.2)) (x := (x, t)) j2 hmap.continuousAt
  exact (j1.clm_apply continuousAt_const).sub (j2'.clm_apply continuousAt_const)

lemma Ek_split (f : ℝ → ℝ) (kp km hm hp s : ℝ) (hkp : 0 < kp) (hkm : 0 < km)
    (x : R2) (t : ℝ) (hne : x ≠ gpt f t) (h1 : 0 < x 1 + f t - 2 * hm) (h2 : 0 < 2 * hp - x 1 - f t) :
    Ek f kp km hm hp s x t =
      mixD (fun p => Phi kp p.1 p.2 - Phi km p.1 p.2) x (gpt f t) (normal f s) (normalUp f t) +
        mixD (fun p => Rk kp km hm hp p.1 p.2) x (gpt f t) (normal f s) (normalUp f t) := by
  have e1 : Mf f kp hm x t (normal f s) =
      mixD (fun p => Gimp kp hm 1 p.1 p.2) x (gpt f t) (normal f s) (normalUp f t) := rfl
  unfold Ek
  rw [e1, Mfm_flip]
  exact mixK kp km hm hp hkp hkm x (gpt f t) _ _ hne (by rw [refl_gpt1]; linarith)
    (by rw [gpt1]; linarith)

lemma mixS_apply_le (k1 k : ℝ) (C : ℝ) (x y u v : R2)
    (h : ‖fderiv ℝ (fun z => fderiv ℝ (fun y' => Phi k1 z y' - Phi k z y') y v) x‖ ≤ C) (hu : ‖u‖ ≤ 1)
    (hC : 0 ≤ C) :
    ‖mixD (fun p => Phi k1 p.1 p.2 - Phi k p.1 p.2) x y u v‖ ≤ C := by
  unfold mixD
  refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
  calc _ ≤ C * 1 := mul_le_mul h hu (norm_nonneg _) hC
    _ = C := mul_one C

lemma mixR_cont (f : ℝ → ℝ) (hf0 : Continuous f) (hfc : Continuous (deriv f)) (kp km hm hp : ℝ)
    (hkp : 0 < kp) (hkm : 0 < km) (n : R2) (x : R2) (t : ℝ)
    (h1 : 0 < x 1 + f t - 2 * hm) (h2 : 0 < 2 * hp - x 1 - f t) :
    ContinuousAt (fun p : R2 × ℝ => mixD (fun q => Rk kp km hm hp q.1 q.2) p.1 (gpt f p.2) n
      (normalUp f p.2)) (x, t) := by
  have hR := Rk_cd kp km hm hp hkp hkm x (gpt f t) (by rw [refl_gpt1]; linarith)
    (by rw [gpt1]; linarith)
  have hm' := mixed_cont (fun q : R2 × R2 => Rk kp km hm hp q.1 q.2) _ hR (normalUp f t)
  have hc : Continuous fun p : R2 × ℝ => ((p.1, gpt f p.2), normalUp f p.2) :=
    (continuous_fst.prodMk ((gpt_cont f hf0).comp continuous_snd)).prodMk
      ((normalUp_cont f hfc).comp continuous_snd)
  have h3 := ContinuousAt.comp (x := (x, t)) hm' hc.continuousAt
  exact h3.clm_apply continuousAt_const

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering

namespace BB
open SLN DLN

noncomputable local instance instNACG_RC6 : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

set_option maxHeartbeats 4000000 in
theorem Ek_dct (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km : ℝ) (hkp : 0 < kp) (hkm : 0 < km)
    (hm hp : ℝ) (hhm : hm < finf f) (hhp : fsup f < hp) (φ : ℝ → ℂ) (hφc : Continuous φ)
    (Mφ : ℝ) (hMφ : ∀ t, ‖φ t‖ ≤ Mφ) (s : ℝ) :
    Tendsto (fun x => ∫ t, φ t * (arcDen f t : ℂ) * Ek f kp km hm hp s x t) (𝓝[Dplus f] (gpt f s))
      (𝓝 (∫ t, φ t * (arcDen f t : ℂ) * Ek f kp km hm hp s (gpt f s) t)) := by
  have hf0 := hf.1.continuous
  have hfc := hf.2.1
  have hfa : ∀ t, hm < f t := fun t => lt_of_lt_of_le hhm (f_ge' f hf t)
  have hfb : ∀ t, f t < hp := fun t => lt_of_le_of_lt (f_le' f hf t) hhp
  obtain ⟨Bf, hBf⟩ := hf.2.2.1
  obtain ⟨Bd, hBd⟩ := hf.2.2.2.1
  have hBd0 : 0 ≤ Bd := le_trans (abs_nonneg _) (hBd 0)
  set Bt := |Bf| + 1
  have hBfa : ∀ t, |f t| ≤ |Bf| := fun t => le_trans (hBf t) (le_abs_self _)
  set ρ := min (1 / 2) (min ((f s - hm) / 2) ((hp - f s) / 2))
  have hρ : 0 < ρ := lt_min (by norm_num) (lt_min (by linarith [hfa s]) (by linarith [hfb s]))
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ2 : ρ ≤ (f s - hm) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ3 : ρ ≤ (hp - f s) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hball : ∀ x ∈ closedBall (gpt f s) ρ,
      |x 0 - s| ≤ 1 / 2 ∧ hm < x 1 ∧ x 1 < hp ∧ |x 1| ≤ Bt := fun x hx => by
    rw [mem_closedBall, dist_eq_norm] at hx
    have h0 := (comp_le (x - gpt f s)).1; have h1 := (comp_le (x - gpt f s)).2
    simp only [PiLp.sub_apply, gpt0, gpt1] at h0 h1
    have e1 := abs_le.1 (le_trans h1 hx)
    have := hBfa s
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [abs_le] at this ⊢; constructor <;> simp only [Bt] <;> linarith
  set n := normal f s
  have hn : ‖n‖ ≤ 1 := nrm_le1 f s
  have hnm : ‖normal (-f) s‖ ≤ 1 := nrm_le1 (-f) s
  obtain ⟨Cp, hCp⟩ := Gimp_offdiag_decay kp hkp hm Bt 1 one_pos
  obtain ⟨Cm, hCm⟩ := Gimp_offdiag_decay km hkm (-hp) Bt 1 one_pos
  set Z := 4 + 2 * Bt
  have hZ0 : 0 ≤ Z := by positivity
  obtain ⟨CS, hCS⟩ := mixS_bound kp km hkp hkm Z hZ0
  -- bound of the regular part on a compact set
  set Kc := closedBall (gpt f s) ρ ×ˢ Icc (s - 4) (s + 4)
  have hKc : IsCompact Kc := (isCompact_closedBall _ _).prod isCompact_Icc
  have hRc : ContinuousOn (fun p : R2 × ℝ => mixD (fun q => Rk kp km hm hp q.1 q.2) p.1
      (gpt f p.2) n (normalUp f p.2)) Kc := by
    intro p hp'
    obtain ⟨_, hx1, hx2, _⟩ := hball p.1 hp'.1
    exact (mixR_cont f hf0 hfc kp km hm hp hkp hkm n p.1 p.2 (by linarith [hfa p.2])
      (by linarith [hfb p.2])).continuousWithinAt
  obtain ⟨CR, hCR⟩ := hKc.exists_bound_of_continuousOn hRc
  set CS' := max CS 0
  set CR' := max CR 0
  set Cf := max Cp 0 + max Cm 0
  set Mφ' := max Mφ 0
  set gN : ℝ → ℝ := (Icc (-3) 3).indicator
    (fun u => CS' * (1 + (|Real.log (u ^ 2)| + |Real.log (Z ^ 2)|)) + CR')
  set gF : ℝ → ℝ := fun u => Cf * (1 + |u|) ^ (-(3 / 2 : ℝ))
  set g : ℝ → ℝ := fun u => Mφ' * (1 + Bd) * (gN u + gF u)
  -- integrability
  have hgN : Integrable gN := by
    have hlog : IntervalIntegrable (fun u : ℝ => |Real.log (u ^ 2)|) volume (-3) 3 := by
      have e : (fun u : ℝ => |Real.log (u ^ 2)|) = fun u => ‖2 * Real.log u‖ := by
        funext u; rw [Real.log_pow, Real.norm_eq_abs]; push_cast; ring_nf
      rw [e]; exact ((intervalIntegral.intervalIntegrable_log' (a := -3) (b := 3)).const_mul 2).norm
    have hi : IntervalIntegrable (fun u => CS' * (1 + (|Real.log (u ^ 2)| + |Real.log (Z ^ 2)|)) + CR')
        volume (-3) 3 :=
      ((intervalIntegrable_const.add (hlog.add intervalIntegrable_const)).const_mul CS').add
        intervalIntegrable_const
    have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-3 : ℝ) ≤ 3)).1 hi
    exact hi'.integrable_indicator measurableSet_Icc
  have hgF : Integrable gF := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
    exact (by simpa [Real.norm_eq_abs] using h :
      Integrable fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))).const_mul Cf
  have hg : Integrable g := (hgN.add hgF).const_mul _
  -- the integrand
  set F : R2 → ℝ → ℂ := fun x t => φ t * (arcDen f t : ℂ) * Ek f kp km hm hp s x t
  have hFj : ∀ x : R2, hm < x 1 → x 1 < hp → ∀ t, x ≠ gpt f t →
      ContinuousAt (fun p : R2 × ℝ => F p.1 p.2) (x, t) := by
    intro x h1 h2 t hne
    have hc : Continuous fun p : R2 × ℝ => φ p.2 * (arcDen f p.2 : ℂ) :=
      (hφc.mul (Complex.continuous_ofReal.comp (arcDen_cont f hfc))).comp continuous_snd
    exact hc.continuousAt.mul (Ek_jcont f hf kp km hm hp s hkp hkm hfa hfb x h1 h2 t hne)
  have hoffΓ : ∀ x ∈ Dplus f, ∀ t, x ≠ gpt f t := fun x hx t e => by
    have : f (x 0) < x 1 := hx
    rw [e, gpt0, gpt1] at this; linarith
  set l := 𝓝[Dplus f] (gpt f s)
  have hevb : ∀ᶠ x in l, x ∈ Dplus f ∧ x ∈ closedBall (gpt f s) ρ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds _ hρ)] with x h1 h2
    exact ⟨h1, h2⟩
  have hmeas : ∀ᶠ x in l, AEStronglyMeasurable (F x) volume := by
    filter_upwards [hevb] with x ⟨hxD, hxb⟩
    obtain ⟨_, h1, h2, _⟩ := hball x hxb
    have hin : Continuous fun u : ℝ => (x, u) := continuous_const.prodMk continuous_id
    refine (continuous_iff_continuousAt.2 fun t => ?_).aestronglyMeasurable
    exact (hFj x h1 h2 t (hoffΓ x hxD t)).comp (f := fun u : ℝ => (x, u)) hin.continuousAt
  have hae : ∀ᵐ u : ℝ, u ≠ 0 := ae_iff.2 (by simp)
  have hb : ∀ᶠ x in l, ∀ᵐ u, ‖F x (x 0 + u)‖ ≤ g u := by
    filter_upwards [hevb] with x ⟨hxD, hxb⟩
    obtain ⟨hx0, h1, h2, hx1⟩ := hball x hxb
    filter_upwards [hae] with u hu
    set t := x 0 + u
    have hne := hoffΓ x hxD t
    have hA := arcDen_le f Bd hBd t
    have hgN0 : 0 ≤ gN u := by
      simp only [gN]; refine Set.indicator_nonneg (fun u _ => ?_) u; positivity
    have hgF0 : 0 ≤ gF u := by simp only [gF]; positivity
    have hd0 : |(x - gpt f t) 0| = |u| := by
      simp only [PiLp.sub_apply, gpt0, t]; rw [show x 0 - (x 0 + u) = -u by ring, abs_neg]
    have hsep : |u| ≤ ‖x - gpt f t‖ := hd0 ▸ (comp_le _).1
    -- kernel bound
    have hE : ‖Ek f kp km hm hp s x t‖ ≤ gN u + gF u := by
      by_cases hu3 : |u| ≤ 3
      · have hmem : u ∈ Icc (-3 : ℝ) 3 := abs_le.1 hu3
        have hgN : gN u = CS' * (1 + (|Real.log (u ^ 2)| + |Real.log (Z ^ 2)|)) + CR' := by
          simp only [gN]; rw [Set.indicator_of_mem hmem]
        rw [Ek_split f kp km hm hp s hkp hkm x t hne (by linarith [hfa t]) (by linarith [hfb t])]
        refine le_trans (norm_add_le _ _) ?_
        have hZ' : ‖x - gpt f t‖ ≤ Z := by
          refine le_trans (norm_le_coords _) ?_
          simp only [PiLp.sub_apply, gpt0, gpt1, t]
          rw [show x 0 - (x 0 + u) = -u by ring, abs_neg]
          have := abs_sub (x 1) (f (x 0 + u))
          have := hBfa (x 0 + u)
          simp only [Z, Bt]; linarith
        have hS := hCS x (gpt f t) hne hZ' (normalUp f t)
        rw [normalUp_norm, mul_one] at hS
        have hlog := log_sandwich u ‖x - gpt f t‖ Z hu hsep hZ'
        have hS' : ‖mixD (fun p => Phi kp p.1 p.2 - Phi km p.1 p.2) x (gpt f t) n (normalUp f t)‖ ≤
            CS' * (1 + (|Real.log (u ^ 2)| + |Real.log (Z ^ 2)|)) := by
          refine mixS_apply_le kp km _ x (gpt f t) n (normalUp f t) (le_trans hS ?_) hn
            (by positivity)
          refine le_trans (mul_le_mul_of_nonneg_right (le_max_left CS 0)
            (by positivity)) ?_
          exact mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
        have hts : t ∈ Icc (s - 4) (s + 4) := by
          simp only [t, mem_Icc]; constructor <;> linarith [(abs_le.1 hx0).1, (abs_le.1 hx0).2,
            (abs_le.1 hu3).1, (abs_le.1 hu3).2]
        have hR := hCR (x, t) ⟨hxb, hts⟩
        have hR' : ‖mixD (fun q => Rk kp km hm hp q.1 q.2) x (gpt f t) n (normalUp f t)‖ ≤ CR' :=
          le_trans hR (le_max_left _ _)
        rw [hgN]; linarith
      · push_neg at hu3
        have hsep1 : 1 ≤ ‖x - gpt f t‖ := by linarith
        unfold Ek
        refine le_trans (norm_sub_le _ _) ?_
        have hy1 : hm < gpt f t 1 := by rw [gpt1]; exact hfa t
        have hy2 : gpt f t 1 ≤ Bt := by rw [gpt1]; linarith [(abs_le.1 (hBfa t)).2]
        have hxB : x 1 ≤ Bt := (abs_le.1 hx1).2
        have hp' := (hCp x (gpt f t) h1 hxB hy1 hy2 hsep1 (normalUp f t)
          (by rw [normalUp_norm])).2.2.2.2.1
        rw [gpt0, show x 0 - t = -u by simp only [t]; ring, abs_neg] at hp'
        have e1 : ‖Mf f kp hm x t n‖ ≤ max Cp 0 * (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
          refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
          calc _ ≤ (Cp * (1 + |u|) ^ (-(3 / 2 : ℝ))) * 1 :=
                mul_le_mul hp' hn (norm_nonneg _) (le_trans (norm_nonneg _) hp')
            _ ≤ _ := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (Real.rpow_nonneg (by positivity) _)
        have hsepm : 1 ≤ ‖FE' x - gpt (-f) t‖ := by
          rw [gpt_neg', ← map_sub, norm_FE']; exact hsep1
        have hm' := (hCm (FE' x) (gpt (-f) t) (by rw [FE'_one]; linarith)
          (by rw [FE'_one]; linarith [(abs_le.1 hx1).1])
          (by rw [gpt1]; simp; linarith [hfb t])
          (by rw [gpt1]; simp; linarith [(abs_le.1 (hBfa t)).1]) hsepm (normalUp (-f) t)
          (by rw [normalUp_norm])).2.2.2.2.1
        rw [gpt0, FE'_zero, show x 0 - t = -u by simp only [t]; ring, abs_neg] at hm'
        have e2 : ‖Mf (-f) km (-hp) (FE' x) t (normal (-f) s)‖ ≤
            max Cm 0 * (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
          refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
          calc _ ≤ (Cm * (1 + |u|) ^ (-(3 / 2 : ℝ))) * 1 :=
                mul_le_mul hm' hnm (norm_nonneg _) (le_trans (norm_nonneg _) hm')
            _ ≤ _ := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (Real.rpow_nonneg (by positivity) _)
        have hgN : gN u = 0 := by
          simp only [gN]; refine Set.indicator_of_notMem (fun hm => ?_) _
          have := abs_le.2 hm; linarith
        rw [hgN, zero_add]
        simp only [gF, Cf]; linarith
    simp only [F, g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.1]
    have h1 : ‖φ t‖ * arcDen f t ≤ Mφ' * (1 + Bd) :=
      mul_le_mul (le_trans (hMφ t) (le_max_left _ _)) hA.2 hA.1 (le_max_right _ _)
    exact mul_le_mul h1 hE (norm_nonneg _) (mul_nonneg (le_max_right _ _) (by linarith))
  have hlim : ∀ᵐ u, Tendsto (fun x => F x (x 0 + u)) l (𝓝 (F (gpt f s) (s + u))) := by
    clear_value F
    filter_upwards [hae] with u hu
    have hne : gpt f s ≠ gpt f (s + u) := gpt_ne f _ _ (by rw [gpt0]; intro h; apply hu; linarith)
    have hJ := hFj (gpt f s) (by rw [gpt1]; exact hfa s) (by rw [gpt1]; exact hfb s) (s + u) hne
    have hT : Tendsto (fun x : R2 => (x, x 0 + u)) l (𝓝 (gpt f s, s + u)) := by
      have hc : Continuous fun x : R2 => (x, x 0 + u) :=
        continuous_id.prodMk (c0.add continuous_const)
      have h := (hc.tendsto (gpt f s)).mono_left (nhdsWithin_le_nhds (s := Dplus f))
      simpa [gpt0] using h
    exact hJ.tendsto.comp hT
  exact shift_tendsto F (fun x => x 0) s (F (gpt f s)) g hmeas hb hg hlim

end BB

end

section
open MeasureTheory Set Metric Filter Topology RoughSurfaceScattering

namespace BB
open SLN DLN

lemma mixD_negu (g : R2 × R2 → ℂ) (x y u v : R2) : mixD g x y (-u) v = -mixD g x y u v := by
  unfold mixD; rw [map_neg]

/-- On `Dplus f` near `Γ`, `∂ₙ(D⁺φ - D⁻φ)` is the integral of `Ek`. -/
lemma diff_formula (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km : ℝ) (hkp : 0 < kp) (hkm : 0 < km)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ) (hfa : ∀ t, hm < f t) (hfb : ∀ t, f t < hp)
    (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (s : ℝ) (x : R2) (hx1 : hm < x 1) (hx2 : x 1 < hp)
    (hxΓ : x 1 ≠ f (x 0)) :
    fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y) x (normal f s) -
      fderiv ℝ (fun y => doubleLayer f km hp (-1) φ y) x (normal f s) =
      ∫ t, φ t * (arcDen f t : ℂ) * Ek f kp km hm hp s x t := by
  have hfn := hf_neg' f hf
  have hφn : IsBC1AlphaGam (-f) α φ := bc1_transfer f (-f) hf hfn α hα0 hα1.le φ hφ
  obtain ⟨hF1, hF1i⟩ := dl_hasF_off f hf kp hkp α hm hfa φ hφ x hx1 hxΓ
  obtain ⟨hF2, hF2i⟩ := dl_hasF_off (-f) hfn km hkm α (-hp) (fun t => by simp; linarith [hfb t])
    φ hφn (FE' x) (by rw [FE'_one]; linarith) (by rw [FE'_one, FE'_zero]; simp; exact fun h => hxΓ (by linarith))
  set DL := fun y => doubleLayer (-f) km (-hp) 1 φ y
  have e2 : fderiv ℝ (fun y => doubleLayer f km hp (-1) φ y) x (normal f s) =
      fderiv ℝ DL (FE' x) (normal (-f) s) := by
    have hfun : (fun y => doubleLayer f km hp (-1) φ y) = (fun z => -DL z) ∘ FE' := by
      funext y; simp [DL, DL_FE']
    rw [hfun, ContinuousLinearEquiv.comp_right_fderiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      normal_neg', map_neg]
    rw [show (fun z => -DL z) = -DL from rfl, fderiv_neg]; simp
  rw [e2, hF1.fderiv, show fderiv ℝ DL (FE' x) = _ from hF2.fderiv,
    ContinuousLinearMap.integral_apply hF1i, ContinuousLinearMap.integral_apply hF2i,
    ← integral_sub (hF1i.apply_continuousLinearMap _) (hF2i.apply_continuousLinearMap _)]
  congr 1; funext t
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Ek, Mf, arcDen_neg']
  ring

theorem hyp_diff (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (φ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (s : ℝ) (a1 b1 : ℂ)
    (ha : Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 a1))
    (hb : Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f km hp (-1) φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 b1)) :
    a1 - b1 = bdryInt f (dnxdnyGam f (fun x y => Gimp km hp (-1) x y - Gimp kp hm 1 x y)) φ s := by
  obtain ⟨hkp, hkm, -⟩ := hpar
  have hfa : ∀ t, hm < f t := fun t => lt_of_lt_of_le hhm (f_ge' f hf t)
  have hfb : ∀ t, f t < hp := fun t => lt_of_le_of_lt (f_le' f hf t) hhp
  have hb' := lower_ncont f hf km hkm α hα0 hα1 hp hfb φ hφ s b1 hb
  obtain ⟨Mφ, hMφ⟩ := hφ.1.2
  have hD := Ek_dct f hf kp km hkp hkm hm hp hhm hhp φ hφ.1.1 Mφ hMφ s
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Lf, hL1⟩ := hf.2.2.2.2
  have hL : ∀ s t, |deriv f s - deriv f t| ≤ Lf * |s - t| := fun s t => by
    simpa [Real.rpow_one] using hL1 s t
  have : (𝓝[Dplus f] (gpt f s)).NeBot := (ray_tendsto f hf.1 B Lf hB hL s).1.neBot
  -- eventually the two functions agree
  have hc1 : Continuous fun x : R2 => x 1 := c1
  have hev1 : ∀ᶠ x in 𝓝 (gpt f s), hm < x 1 :=
    (hc1.tendsto _).eventually (lt_mem_nhds (by rw [gpt1]; exact hfa s))
  have hev2 : ∀ᶠ x in 𝓝 (gpt f s), x 1 < hp :=
    (hc1.tendsto _).eventually (gt_mem_nhds (by rw [gpt1]; exact hfb s))
  have hsub := ha.sub hb'
  have hEq : (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y) x (normal f s) -
      fderiv ℝ (fun y => doubleLayer f km hp (-1) φ y) x (normal f s)) =ᶠ[𝓝[Dplus f] (gpt f s)]
      fun x => ∫ t, φ t * (arcDen f t : ℂ) * Ek f kp km hm hp s x t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev2]
      with x hx h1 h2
    have hx' : f (x 0) < x 1 := hx
    exact diff_formula f hf kp km hkp hkm α hα0 hα1 hm hp hfa hfb φ hφ s x h1 h2 hx'.ne'
  have hval := tendsto_nhds_unique (hsub.congr' hEq) hD
  rw [hval]
  unfold bdryInt
  refine integral_congr_ae ?_
  have hae : ∀ᵐ t : ℝ, t ≠ s := ae_iff.2 (by simp)
  filter_upwards [hae] with t hts
  have hne : gpt f s ≠ gpt f t := gpt_ne f _ _ (by rw [gpt0]; exact hts)
  have cP := Gimp_cd2 kp hkp hm (gpt f s) (gpt f t) hne (by rw [refl_gpt1, gpt1]; linarith [hfa s, hfa t])
  have cM := Gm_cd km hkm hp (gpt f s) (gpt f t) hne (by rw [gpt1, gpt1]; linarith [hfb s, hfb t])
  have hk : dnxdnyGam f (fun x y => Gimp km hp (-1) x y - Gimp kp hm 1 x y) s t =
      mixD (fun p => Gimp km hp (-1) p.1 p.2) (gpt f s) (gpt f t) (normalUp f s) (normalUp f t) -
        mixD (fun p => Gimp kp hm 1 p.1 p.2) (gpt f s) (gpt f t) (normalUp f s) (normalUp f t) := by
    have e : dnxdnyGam f (fun x y => Gimp km hp (-1) x y - Gimp kp hm 1 x y) s t =
        mixD (fun p => Gimp km hp (-1) p.1 p.2 + -Gimp kp hm 1 p.1 p.2) (gpt f s) (gpt f t)
          (normalUp f s) (normalUp f t) := by
      unfold dnxdnyGam mixD; simp only [sub_eq_add_neg]
    rw [e, mixD_add _ _ _ _ _ _ cM cP.neg, mixD_neg _ _ _ _ _ cP, sub_eq_add_neg]
  have hE : Ek f kp km hm hp s (gpt f s) t =
      mixD (fun p => Gimp kp hm 1 p.1 p.2) (gpt f s) (gpt f t) (normal f s) (normalUp f t) -
        mixD (fun p => Gimp km hp (-1) p.1 p.2) (gpt f s) (gpt f t) (normal f s) (normalUp f t) := by
    unfold Ek; rw [Mfm_flip]; rfl
  have hnn : normal f s = -normalUp f s := by simp [normalUp]
  rw [hk, hE, hnn, mixD_negu, mixD_negu]
  ring

end BB

end

open MeasureTheory Set Metric Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (φ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (s : ℝ) (a1 b1 : ℂ)
    (ha : Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 a1))
    (hb : Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f km hp (-1) φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 b1)) :
    a1 - b1 = bdryInt f (dnxdnyGam f (fun x y => Gimp km hp (-1) x y - Gimp kp hm 1 x y)) φ s :=
  BB.hyp_diff f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ hφ s a1 b1 ha hb
