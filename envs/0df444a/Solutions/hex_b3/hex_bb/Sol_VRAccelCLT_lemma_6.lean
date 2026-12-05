-- Prove2me | solution 1 for VRAccelCLT.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T16:18:37.186919+00:00
-- url     : https://prove2.me/submissions/b2da7111-15b5-4edf-8a64-45f2e50f711c

import Mathlib
import Definitions.hex_a7.hex_57.Def_VRAccelCLT_rowPast

open MeasureTheory ProbabilityTheory Filter Complex VRAccelCLT
open scoped Topology ENNReal NNReal RealInnerProductSpace Matrix

section Helpers

private lemma norm_cexp_I_sub_one_le_two (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1‖ ≤ 2 := by
  calc ‖Complex.exp ((t : ℂ) * I) - 1‖
      ≤ ‖Complex.exp ((t : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by simp [Complex.norm_exp_ofReal_mul_I]
    _ = 2 := by norm_num

private lemma norm_cexp_I_sub_one_le_abs (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1‖ ≤ |t| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * I))
      (I * Complex.exp ((s : ℂ) * I)) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable (fun s : ℝ => I * Complex.exp ((s : ℂ) * I)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have heq : Complex.exp ((t : ℂ) * I) - 1 =
      ∫ s in (0 : ℝ)..t, I * Complex.exp ((s : ℂ) * I) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint
    simpa using h.symm
  rw [heq]
  calc ‖∫ s in (0 : ℝ)..t, I * Complex.exp ((s : ℂ) * I)‖
      ≤ (1 : ℝ) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => by
        simp [Complex.norm_exp_ofReal_mul_I])
    _ = |t| := by simp

private lemma integral_abs_zero_to (t : ℝ) :
    ∫ s in (0 : ℝ)..t, |s| = if 0 ≤ t then t ^ 2 / 2 else -(t ^ 2 / 2) := by
  by_cases ht : 0 ≤ t
  · rw [if_pos ht]
    have hcongr : Set.EqOn (fun s : ℝ => |s|) (fun s => s) (Set.uIcc 0 t) := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact abs_of_nonneg hs.1
    rw [intervalIntegral.integral_congr hcongr]
    simp [integral_id]
  · rw [if_neg ht]
    push Not at ht
    have hcongr : Set.EqOn (fun s : ℝ => |s|) (fun s => -s) (Set.uIcc 0 t) := by
      intro s hs
      rw [Set.uIcc_of_ge ht.le] at hs
      exact abs_of_nonpos hs.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_id]
    ring

private lemma norm_intervalIntegral_zero_le_of_norm_le {f : ℝ → ℂ} {g : ℝ → ℝ} (t : ℝ)
    (hfg : ∀ s, ‖f s‖ ≤ g s) (hg : Continuous g) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ |∫ s in (0 : ℝ)..t, g s| := by
  by_cases ht : 0 ≤ t
  · have hle := intervalIntegral.norm_integral_le_of_norm_le ht
      (ae_of_all _ fun s _ => hfg s) (hg.intervalIntegrable (μ := volume) 0 t)
    exact hle.trans (le_abs_self _)
  · push Not at ht
    rw [intervalIntegral.integral_symm t 0, norm_neg, intervalIntegral.integral_symm t 0,
      abs_neg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht.le
      (ae_of_all _ fun s _ => hfg s) (hg.intervalIntegrable (μ := volume) t 0)
    exact hle.trans (le_abs_self _)

private lemma hasDerivAt_cexp_sub_one_sub_I (s : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * I) - 1 - (x : ℂ) * I)
      (I * (Complex.exp ((s : ℂ) * I) - 1)) s := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
  have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * I))
      (Complex.exp ((s : ℂ) * I) * I) s := h1.cexp
  refine ((h2.sub_const 1).sub h1).congr_deriv ?_
  ring

private lemma norm_cexp_I_sub_one_sub_I_le_two_abs (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1 - (t : ℂ) * I‖ ≤ 2 * |t| := by
  have hint : IntervalIntegrable (fun s : ℝ => I * (Complex.exp ((s : ℂ) * I) - 1)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have heq : Complex.exp ((t : ℂ) * I) - 1 - (t : ℂ) * I =
      ∫ s in (0 : ℝ)..t, I * (Complex.exp ((s : ℂ) * I) - 1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_cexp_sub_one_sub_I s) hint
    simpa using h.symm
  rw [heq]
  calc ‖∫ s in (0 : ℝ)..t, I * (Complex.exp ((s : ℂ) * I) - 1)‖
      ≤ (2 : ℝ) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact norm_cexp_I_sub_one_le_two s)
    _ = 2 * |t| := by simp

private lemma norm_cexp_I_sub_one_sub_I_le_sq (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1 - (t : ℂ) * I‖ ≤ t ^ 2 / 2 := by
  have hint : IntervalIntegrable (fun s : ℝ => I * (Complex.exp ((s : ℂ) * I) - 1)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have heq : Complex.exp ((t : ℂ) * I) - 1 - (t : ℂ) * I =
      ∫ s in (0 : ℝ)..t, I * (Complex.exp ((s : ℂ) * I) - 1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_cexp_sub_one_sub_I s) hint
    simpa using h.symm
  rw [heq]
  have hle := norm_intervalIntegral_zero_le_of_norm_le t
    (f := fun s : ℝ => I * (Complex.exp ((s : ℂ) * I) - 1)) (g := fun s : ℝ => |s|)
    (fun s => by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_cexp_I_sub_one_le_abs s)
    (by fun_prop)
  rw [integral_abs_zero_to] at hle
  split_ifs at hle with ht
  · rwa [abs_of_nonneg (by positivity)] at hle
  · rwa [abs_neg, abs_of_nonneg (by positivity)] at hle

private lemma cexp_I_quad_remainder_eq_integral (t : ℝ) :
    Complex.exp ((t : ℂ) * I) - 1 - (t : ℂ) * I + (t : ℂ) ^ 2 / 2 =
      ∫ s in (0 : ℝ)..t, I * (Complex.exp ((s : ℂ) * I) - 1 - (s : ℂ) * I) := by
  have hd : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * I) - 1 - (x : ℂ) * I + (x : ℂ) ^ 2 / 2)
        (I * (Complex.exp ((s : ℂ) * I) - 1 - (s : ℂ) * I)) s := fun s => by
    have h1 := hasDerivAt_cexp_sub_one_sub_I s
    have hsq : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 / 2) (s : ℂ) s := by
      have hof := Complex.ofRealCLM.hasDerivAt (x := s)
      refine ((hof.pow 2).div_const (2 : ℂ)).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
      ring
    refine (h1.add hsq).congr_deriv ?_
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination (s : ℂ) * hI2
  have hint : IntervalIntegrable
      (fun s : ℝ => I * (Complex.exp ((s : ℂ) * I) - 1 - (s : ℂ) * I)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint
  simpa using h.symm

private lemma norm_cexp_I_quad_remainder_le_sq (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1 - (t : ℂ) * I + (t : ℂ) ^ 2 / 2‖ ≤ t ^ 2 := by
  rw [cexp_I_quad_remainder_eq_integral]
  have hle := norm_intervalIntegral_zero_le_of_norm_le t
    (f := fun s : ℝ => I * (Complex.exp ((s : ℂ) * I) - 1 - (s : ℂ) * I))
    (g := fun s : ℝ => 2 * |s|)
    (fun s => by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_cexp_I_sub_one_sub_I_le_two_abs s)
    (by fun_prop)
  rw [intervalIntegral.integral_const_mul (2 : ℝ) (fun s : ℝ => |s|), integral_abs_zero_to] at hle
  split_ifs at hle with ht
  · have : |2 * (t ^ 2 / 2)| = t ^ 2 := by
      rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring, abs_of_nonneg (sq_nonneg t)]
    rwa [this] at hle
  · have : |2 * -(t ^ 2 / 2)| = t ^ 2 := by
      rw [show 2 * -(t ^ 2 / 2) = -(t ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg t)]
    rwa [this] at hle

private lemma norm_cexp_I_quad_remainder_le_cube (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1 - (t : ℂ) * I + (t : ℂ) ^ 2 / 2‖ ≤ |t| ^ 3 / 6 := by
  rw [cexp_I_quad_remainder_eq_integral]
  have hle := norm_intervalIntegral_zero_le_of_norm_le t
    (f := fun s : ℝ => I * (Complex.exp ((s : ℂ) * I) - 1 - (s : ℂ) * I))
    (g := fun s : ℝ => s ^ 2 / 2)
    (fun s => by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_cexp_I_sub_one_sub_I_le_sq s)
    (by fun_prop)
  have hint : ∫ s in (0 : ℝ)..t, s ^ 2 / 2 = t ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, integral_pow]
    ring
  rw [hint] at hle
  have habs : |t ^ 3 / 6| = |t| ^ 3 / 6 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rwa [habs] at hle

private lemma abs_one_sub_sub_exp_neg_le {y : ℝ} (hy : 0 ≤ y) :
    |1 - y - Real.exp (-y)| ≤ y ^ 2 / 2 := by
  have hlow : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hup : Real.exp (-y) - (1 - y) ≤ y ^ 2 / 2 := by
    let φ : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
    have hderiv : ∀ t : ℝ, HasDerivAt φ (-1 + t + Real.exp (-t)) t := fun t => by
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      refine ((hlin.add hsq).sub h2).congr_deriv ?_
      ring
    have hmono : Monotone φ := monotone_of_deriv_nonneg (fun t => (hderiv t).differentiableAt)
      (fun t => by
        rw [(hderiv t).deriv]
        linarith [Real.add_one_le_exp (-t)])
    have h0le := hmono hy
    simp only [φ, neg_zero, Real.exp_zero, sub_zero, zero_pow two_ne_zero, zero_div, add_zero,
      sub_self] at h0le
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma norm_cexp_neg_sub_linear_le {y : ℝ} (hy : 0 ≤ y) :
    ‖(1 : ℂ) - (y : ℂ) - Complex.exp (-(y : ℂ))‖ ≤ y ^ 2 / 2 := by
  have h : (1 : ℂ) - (y : ℂ) - Complex.exp (-(y : ℂ)) =
      ((1 - y - Real.exp (-y) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  exact abs_one_sub_sub_exp_neg_le hy

private lemma finset_Icc_telescope {G : Type*} [AddCommGroup G] (F : ℕ → G) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (F t - F (t - 1)) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (k + 1) ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    abel

/-- Telescoping identity for `exp(i S_n) - exp(-v_n / 2)`. -/
private lemma cexp_sum_sub_exp_neg_half (n : ℕ) (x v : ℕ → ℝ) :
    Complex.exp ((∑ s ∈ Finset.Icc 1 n, x s : ℝ) * I) -
      Complex.exp (-((∑ s ∈ Finset.Icc 1 n, v s : ℝ) : ℂ) / 2) =
    ∑ t ∈ Finset.Icc 1 n,
      Complex.exp (((∑ s ∈ Finset.Ico 1 t, x s : ℝ) : ℂ) * I -
        ((∑ s ∈ Finset.Ioc t n, v s : ℝ) : ℂ) / 2) *
      (Complex.exp ((x t : ℂ) * I) - Complex.exp (-(v t : ℂ) / 2)) := by
  let F : ℕ → ℂ := fun t =>
    Complex.exp (((∑ s ∈ Finset.Icc 1 t, x s : ℝ) : ℂ) * I -
      ((∑ s ∈ Finset.Ioc t n, v s : ℝ) : ℂ) / 2)
  have hFn : F n = Complex.exp ((∑ s ∈ Finset.Icc 1 n, x s : ℝ) * I) := by
    simp [F]
  have hF0 : F 0 = Complex.exp (-((∑ s ∈ Finset.Icc 1 n, v s : ℝ) : ℂ) / 2) := by
    have hIoc : Finset.Ioc 0 n = Finset.Icc 1 n := by
      ext s
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    simp [F, hIoc, neg_div]
  rw [← hFn, ← hF0, ← finset_Icc_telescope F n]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_Icc] at ht
  have hIcc_t : Finset.Icc 1 t = insert t (Finset.Ico 1 t) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem_Ico : t ∉ Finset.Ico 1 t := by simp
  have hIcc_prev : Finset.Icc 1 (t - 1) = Finset.Ico 1 t := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hIoc_prev : Finset.Ioc (t - 1) n = insert t (Finset.Ioc t n) := by
    ext s
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnotmem_Ioc : t ∉ Finset.Ioc t n := by simp
  have hFt : F t =
      Complex.exp (((∑ s ∈ Finset.Ico 1 t, x s : ℝ) : ℂ) * I -
        ((∑ s ∈ Finset.Ioc t n, v s : ℝ) : ℂ) / 2) *
      Complex.exp ((x t : ℂ) * I) := by
    dsimp [F]
    rw [hIcc_t, Finset.sum_insert hnotmem_Ico, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hFprev : F (t - 1) =
      Complex.exp (((∑ s ∈ Finset.Ico 1 t, x s : ℝ) : ℂ) * I -
        ((∑ s ∈ Finset.Ioc t n, v s : ℝ) : ℂ) / 2) *
      Complex.exp (-(v t : ℂ) / 2) := by
    dsimp [F]
    rw [hIcc_prev, hIoc_prev, Finset.sum_insert hnotmem_Ioc, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hFt, hFprev, ← mul_sub]

private lemma rowPast_le {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hmeas : ∀ k t, 1 ≤ t → t ≤ k → Measurable (ξ k t))
    {k t : ℕ} (ht : t ≤ k + 1) :
    rowPast ξ k t ≤ m0 := by
  unfold rowPast
  refine iSup₂_le fun s hs => ?_
  rw [Finset.mem_Ico] at hs
  exact (hmeas k s hs.1 (by omega)).comap_le

private lemma stronglyMeasurable_rowPast_inner_sum {m : ℕ} {Ω : Type*}
    (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin m)) (k t : ℕ) :
    StronglyMeasurable[rowPast ξ k t]
      (fun ω => ∑ s ∈ Finset.Ico 1 t, ⟪u, ξ k s ω⟫) := by
  refine Finset.stronglyMeasurable_fun_sum (Finset.Ico 1 t) fun s hs => ?_
  have hle : MeasurableSpace.comap (ξ k s) inferInstance ≤ rowPast ξ k t :=
    le_iSup₂ (f := fun s (_ : s ∈ Finset.Ico 1 t) =>
      MeasurableSpace.comap (ξ k s) inferInstance) s hs
  have hmeas_s : Measurable[rowPast ξ k t] (ξ k s) :=
    (Measurable.of_comap_le le_rfl).mono hle le_rfl
  have hmeas_inner : Measurable[rowPast ξ k t] (fun ω => ⟪u, ξ k s ω⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hmeas_s
  exact hmeas_inner.stronglyMeasurable

/-- Per-step characteristic-function telescoping estimate for a 1D martingale difference. -/
private lemma martingale_step_charFun_bound {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m0)
    {X : Ω → ℝ} {Z : Ω → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hX_meas : Measurable X) (hX_int : Integrable X μ) (hX_sq_int : Integrable (fun ω => X ω ^ 2) μ)
    (hX_ce : μ[X | m] =ᵐ[μ] 0)
    (hZ_sm : StronglyMeasurable[m] Z) (hZ_le : ∀ ω, ‖Z ω‖ ≤ 1) :
    ‖∫ ω, Z ω * (Complex.exp ((X ω : ℂ) * I) - Complex.exp (-((∫ ω', X ω' ^ 2 ∂μ : ℝ) : ℂ) / 2)) ∂μ‖ ≤
      (δ / 6) * (∫ ω, X ω ^ 2 ∂μ) +
      ∫ ω, Set.indicator {ω' | δ ≤ |X ω'|} (fun ω' => X ω' ^ 2) ω ∂μ +
      (1 / 2) * ∫ ω, |(∫ ω', X ω' ^ 2 ∂μ) - (μ[fun ω' => X ω' ^ 2 | m]) ω| ∂μ +
      (∫ ω, X ω ^ 2 ∂μ) ^ 2 / 8 := by
  let v : ℝ := ∫ ω, X ω ^ 2 ∂μ
  let V : Ω → ℝ := μ[fun ω' => X ω' ^ 2 | m]
  have hv_nn : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hZ_sm0 : StronglyMeasurable Z := hZ_sm.mono hm
  let R1 : Ω → ℂ := fun ω =>
    Complex.exp ((X ω : ℂ) * I) - 1 - (X ω : ℂ) * I + (X ω : ℂ) ^ 2 / 2
  let P1 : Ω → ℂ := fun ω => Z ω * R1 ω
  let P2 : Ω → ℂ := fun ω => Z ω * ((X ω : ℂ) * I)
  let P3 : Ω → ℂ := fun ω => Z ω * (((v - X ω ^ 2 : ℝ) : ℂ) / 2)
  let P4 : Ω → ℂ := fun ω => Z ω * ((1 : ℂ) - (v : ℂ) / 2 - Complex.exp (-(v : ℂ) / 2))
  have hsplit : (fun ω => Z ω * (Complex.exp ((X ω : ℂ) * I) - Complex.exp (-(v : ℂ) / 2))) =
      fun ω => P1 ω + P2 ω + P3 ω + P4 ω := by
    ext ω
    simp only [P1, P2, P3, P4, R1]
    push_cast
    ring
  have hP2_int : Integrable P2 μ := by
    have hsm : StronglyMeasurable P2 :=
      hZ_sm0.mul ((Complex.continuous_ofReal.comp_stronglyMeasurable
        hX_meas.stronglyMeasurable).mul stronglyMeasurable_const)
    refine hX_int.norm.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [P2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    calc ‖Z ω‖ * ‖X ω‖ ≤ 1 * ‖X ω‖ := by gcongr; exact hZ_le ω
      _ = ‖X ω‖ := one_mul _
  have hP3_int : Integrable P3 μ := by
    have hsm : StronglyMeasurable P3 := by
      have hcont : Continuous (fun r : ℝ => (((v - r ^ 2 : ℝ) : ℂ) / 2)) := by fun_prop
      exact hZ_sm0.mul (hcont.comp_stronglyMeasurable hX_meas.stronglyMeasurable)
    refine (((integrable_const (|v|)).add hX_sq_int).div_const 2).mono'
      hsm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [P3, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    calc ‖Z ω‖ * (|v - X ω ^ 2| / 2)
        ≤ 1 * ((|v| + |X ω ^ 2|) / 2) := by
          gcongr
          · exact hZ_le ω
          · exact abs_sub _ _
      _ = (|v| + X ω ^ 2) / 2 := by rw [one_mul, abs_of_nonneg (sq_nonneg (X ω))]
  have hP4_int : Integrable P4 μ := by
    refine Integrable.of_bound (hZ_sm0.mul stronglyMeasurable_const).aestronglyMeasurable
      ‖(1 : ℂ) - (v : ℂ) / 2 - Complex.exp (-(v : ℂ) / 2)‖ (ae_of_all _ fun ω => ?_)
    simp only [P4, norm_mul]
    calc ‖Z ω‖ * ‖(1 : ℂ) - (v : ℂ) / 2 - Complex.exp (-(v : ℂ) / 2)‖
        ≤ 1 * _ := by gcongr; exact hZ_le ω
      _ = _ := one_mul _
  have hP1_int : Integrable P1 μ := by
    have hsm : StronglyMeasurable P1 := by
      have hcont : Continuous (fun r : ℝ =>
          Complex.exp ((r : ℂ) * I) - 1 - (r : ℂ) * I + (r : ℂ) ^ 2 / 2) := by fun_prop
      exact hZ_sm0.mul (hcont.comp_stronglyMeasurable hX_meas.stronglyMeasurable)
    refine hX_sq_int.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [P1, R1, norm_mul]
    calc ‖Z ω‖ * ‖Complex.exp ((X ω : ℂ) * I) - 1 - (X ω : ℂ) * I + (X ω : ℂ) ^ 2 / 2‖
        ≤ 1 * (X ω ^ 2) := by
          gcongr
          · exact hZ_le ω
          · exact norm_cexp_I_quad_remainder_le_sq (X ω)
      _ = X ω ^ 2 := one_mul _
  have hP12_int : Integrable (fun ω => P1 ω + P2 ω) μ := hP1_int.add hP2_int
  have hP123_int : Integrable (fun ω => P1 ω + P2 ω + P3 ω) μ := hP12_int.add hP3_int
  change ‖∫ ω, Z ω * (Complex.exp ((X ω : ℂ) * I) - Complex.exp (-(v : ℂ) / 2)) ∂μ‖ ≤ _
  rw [hsplit, integral_add hP123_int hP4_int, integral_add hP12_int hP3_int,
    integral_add hP1_int hP2_int]
  -- Piece 2 vanishes
  have hP2_zero : ∫ ω, P2 ω ∂μ = 0 := by
    have hsmul_int : Integrable (X • Z) μ := by
      refine hX_int.norm.mono' (hX_meas.stronglyMeasurable.smul hZ_sm0).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      change ‖X ω • Z ω‖ ≤ ‖X ω‖
      rw [norm_smul]
      calc ‖X ω‖ * ‖Z ω‖ ≤ ‖X ω‖ * 1 := by gcongr; exact hZ_le ω
        _ = ‖X ω‖ := mul_one _
    have hpull : μ[X • Z | m] =ᵐ[μ] μ[X | m] • Z :=
      condExp_smul_of_aestronglyMeasurable_right hX_int hsmul_int hZ_sm.aestronglyMeasurable
    have hsmul_eq : ∀ ω, P2 ω = ((X • Z) ω) * I := fun ω => by
      change Z ω * ((X ω : ℂ) * I) = (X ω • Z ω) * I
      rw [Complex.real_smul]
      ring
    simp_rw [hsmul_eq, integral_mul_const]
    have hzero_int : ∫ ω, (X • Z) ω ∂μ = 0 := by
      rw [← integral_condExp hm]
      calc ∫ ω, μ[X • Z | m] ω ∂μ
          = ∫ ω, (μ[X | m] • Z) ω ∂μ := integral_congr_ae hpull
        _ = ∫ ω, (0 : ℂ) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hX_ce] with ω hω
            change μ[X | m] ω • Z ω = 0
            rw [hω, Pi.zero_apply, zero_smul]
        _ = 0 := by simp
    rw [hzero_int, zero_mul]
  rw [hP2_zero, add_zero]
  -- Piece 1 bound
  have hP1_le : ‖∫ ω, P1 ω ∂μ‖ ≤
      (δ / 6) * v + ∫ ω, Set.indicator {ω' | δ ≤ |X ω'|} (fun ω' => X ω' ^ 2) ω ∂μ := by
    have hm_set : MeasurableSet {ω' | δ ≤ |X ω'|} :=
      measurableSet_le measurable_const hX_meas.abs
    have hdom_int : Integrable (fun ω => (δ / 6) * X ω ^ 2 +
        Set.indicator {ω' | δ ≤ |X ω'|} (fun ω' => X ω' ^ 2) ω) μ :=
      (hX_sq_int.const_mul _).add (hX_sq_int.indicator hm_set)
    calc ‖∫ ω, P1 ω ∂μ‖
        ≤ ∫ ω, ‖P1 ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ((δ / 6) * X ω ^ 2 +
            Set.indicator {ω' | δ ≤ |X ω'|} (fun ω' => X ω' ^ 2) ω) ∂μ := by
          refine integral_mono hP1_int.norm hdom_int fun ω => ?_
          simp only [P1, R1, norm_mul]
          have hZ1 := hZ_le ω
          by_cases hmem : δ ≤ |X ω|
          · rw [Set.indicator_of_mem (show ω ∈ {ω' | δ ≤ |X ω'|} from hmem)]
            have hsq := norm_cexp_I_quad_remainder_le_sq (X ω)
            have hnonneg : 0 ≤ (δ / 6) * X ω ^ 2 := by positivity
            calc ‖Z ω‖ * ‖Complex.exp ((X ω : ℂ) * I) - 1 - (X ω : ℂ) * I + (X ω : ℂ) ^ 2 / 2‖
                ≤ 1 * X ω ^ 2 := mul_le_mul hZ1 hsq (norm_nonneg _) zero_le_one
              _ ≤ (δ / 6) * X ω ^ 2 + X ω ^ 2 := by linarith
          · push Not at hmem
            have hnot : ω ∉ {ω' | δ ≤ |X ω'|} := not_le.mpr hmem
            rw [Set.indicator_of_notMem hnot, add_zero]
            have hcube := norm_cexp_I_quad_remainder_le_cube (X ω)
            have hcb_le : |X ω| ^ 3 / 6 ≤ (δ / 6) * X ω ^ 2 := by
              have h1 : |X ω| ^ 3 = |X ω| * X ω ^ 2 := by rw [pow_succ', sq_abs]
              rw [h1]
              have h2 : |X ω| * X ω ^ 2 ≤ δ * X ω ^ 2 :=
                mul_le_mul_of_nonneg_right hmem.le (sq_nonneg _)
              linarith
            calc ‖Z ω‖ * ‖Complex.exp ((X ω : ℂ) * I) - 1 - (X ω : ℂ) * I + (X ω : ℂ) ^ 2 / 2‖
                ≤ 1 * ((δ / 6) * X ω ^ 2) :=
                  mul_le_mul hZ1 (hcube.trans hcb_le) (norm_nonneg _) zero_le_one
              _ = (δ / 6) * X ω ^ 2 := one_mul _
      _ = (δ / 6) * v + ∫ ω, Set.indicator {ω' | δ ≤ |X ω'|} (fun ω' => X ω' ^ 2) ω ∂μ := by
          rw [integral_add (hX_sq_int.const_mul _) (hX_sq_int.indicator hm_set), integral_const_mul]
  -- Piece 3 bound
  have hP3_le : ‖∫ ω, P3 ω ∂μ‖ ≤ (1 / 2) * ∫ ω, |v - V ω| ∂μ := by
    let f : Ω → ℝ := fun ω => v - X ω ^ 2
    have hf_int : Integrable f μ := (integrable_const _).sub hX_sq_int
    have hfZ_int : Integrable (f • Z) μ := by
      refine hf_int.norm.mono'
        (((stronglyMeasurable_const.sub (hX_meas.pow_const 2).stronglyMeasurable).smul
          hZ_sm0).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      change ‖f ω • Z ω‖ ≤ ‖f ω‖
      rw [norm_smul]
      calc ‖f ω‖ * ‖Z ω‖ ≤ ‖f ω‖ * 1 := by gcongr; exact hZ_le ω
        _ = ‖f ω‖ := mul_one _
    have hpull : μ[f • Z | m] =ᵐ[μ] μ[f | m] • Z :=
      condExp_smul_of_aestronglyMeasurable_right hf_int hfZ_int hZ_sm.aestronglyMeasurable
    have hcond_f : μ[f | m] =ᵐ[μ] fun ω => v - V ω := by
      have hsub := condExp_sub (m := m) (integrable_const v) hX_sq_int
      have hconst : μ[fun _ : Ω => v | m] = fun _ => v := condExp_const hm v
      filter_upwards [hsub] with ω hω
      change μ[(fun _ : Ω => v) - (fun ω' => X ω' ^ 2) | m] ω = v - V ω
      rw [hω, Pi.sub_apply, hconst]
    have hP3_eq : ∀ ω, P3 ω = ((f • Z) ω) / 2 := fun ω => by
      change Z ω * (((v - X ω ^ 2 : ℝ) : ℂ) / 2) = (f ω • Z ω) / 2
      rw [Complex.real_smul]
      ring
    simp_rw [hP3_eq, integral_div]
    rw [norm_div, Complex.norm_ofNat, ← integral_condExp hm]
    have heq_int : ∫ ω, μ[f • Z | m] ω ∂μ = ∫ ω, (v - V ω) • Z ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hpull, hcond_f] with ω hω1 hω2
      rw [hω1]
      change μ[f | m] ω • Z ω = (v - V ω) • Z ω
      rw [hω2]
    rw [heq_int, div_eq_inv_mul, one_div, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    gcongr
    have hint_abs : Integrable (fun ω => |v - V ω|) μ :=
      ((integrable_const v).sub integrable_condExp).abs
    have hsm_sub : StronglyMeasurable (fun ω => v - V ω) :=
      stronglyMeasurable_const.sub (stronglyMeasurable_condExp.mono hm)
    have hint_smul : Integrable (fun ω => ‖(v - V ω) • Z ω‖) μ := by
      refine hint_abs.mono' ((hsm_sub.smul hZ_sm0).norm).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
      calc |v - V ω| * ‖Z ω‖ ≤ |v - V ω| * 1 := by gcongr; exact hZ_le ω
        _ = |v - V ω| := mul_one _
    calc ‖∫ ω, (v - V ω) • Z ω ∂μ‖
        ≤ ∫ ω, ‖(v - V ω) • Z ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |v - V ω| ∂μ := by
          refine integral_mono hint_smul hint_abs fun ω => ?_
          rw [norm_smul, Real.norm_eq_abs]
          calc |v - V ω| * ‖Z ω‖ ≤ |v - V ω| * 1 := by gcongr; exact hZ_le ω
            _ = |v - V ω| := mul_one _
  -- Piece 4 bound
  have hP4_le : ‖∫ ω, P4 ω ∂μ‖ ≤ v ^ 2 / 8 := by
    have hconst_le : ‖(1 : ℂ) - (v : ℂ) / 2 - Complex.exp (-(v : ℂ) / 2)‖ ≤ v ^ 2 / 8 := by
      have h := norm_cexp_neg_sub_linear_le (y := v / 2) (by linarith)
      have heq : (1 : ℂ) - ((v / 2 : ℝ) : ℂ) - Complex.exp (-((v / 2 : ℝ) : ℂ)) =
          (1 : ℂ) - (v : ℂ) / 2 - Complex.exp (-(v : ℂ) / 2) := by
        push_cast
        simp [neg_div]
      rw [heq] at h
      linarith
    calc ‖∫ ω, P4 ω ∂μ‖
        ≤ ∫ ω, ‖P4 ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, (v ^ 2 / 8) ∂μ := by
          refine integral_mono hP4_int.norm (integrable_const _) fun ω => ?_
          simp only [P4, norm_mul]
          calc ‖Z ω‖ * ‖(1 : ℂ) - (v : ℂ) / 2 - Complex.exp (-(v : ℂ) / 2)‖
              ≤ 1 * (v ^ 2 / 8) := mul_le_mul (hZ_le ω) hconst_le (norm_nonneg _) zero_le_one
            _ = v ^ 2 / 8 := one_mul _
      _ = v ^ 2 / 8 := by simp
  calc ‖(∫ ω, P1 ω ∂μ) + (∫ ω, P3 ω ∂μ) + (∫ ω, P4 ω ∂μ)‖
      ≤ ‖(∫ ω, P1 ω ∂μ) + (∫ ω, P3 ω ∂μ)‖ + ‖∫ ω, P4 ω ∂μ‖ := norm_add_le _ _
    _ ≤ ‖∫ ω, P1 ω ∂μ‖ + ‖∫ ω, P3 ω ∂μ‖ + ‖∫ ω, P4 ω ∂μ‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ (δ / 6 * v + ∫ ω, Set.indicator {ω' | δ ≤ |X ω'|} (fun ω' => X ω' ^ 2) ω ∂μ) +
        ((1 / 2) * ∫ ω, |v - V ω| ∂μ) + v ^ 2 / 8 := by linarith [hP1_le, hP3_le, hP4_le]
    _ = (δ / 6) * v + ∫ ω, Set.indicator {ω' | δ ≤ |X ω'|} (fun ω' => X ω' ^ 2) ω ∂μ +
        (1 / 2) * ∫ ω, |v - V ω| ∂μ + v ^ 2 / 8 := by ring

end Helpers

theorem solution {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ)
    (hmeas : ∀ k t, 1 ≤ t → t ≤ k → Measurable (ξ k t))
    (h26a : ∀ k t, 1 ≤ t → t ≤ k → μ[ξ k t | rowPast ξ k t] =ᵐ[μ] 0)
    (h26b : ∃ C : ℝ≥0, ∀ k, 1 ≤ k →
      ∑ t ∈ Finset.Icc 1 k, ∫⁻ ω, (‖ξ k t ω‖₊ : ℝ≥0∞) ^ 2 ∂μ ≤ C)
    (h27a : ∀ i j : Fin m,
      Tendsto (fun k => ∑ t ∈ Finset.Icc 1 k, ∫ ω, ξ k t ω i * ξ k t ω j ∂μ) atTop (𝓝 (S i j)))
    (h27b : Tendsto (fun k => ∑ t ∈ Finset.Icc 1 k, ∑ i : Fin m, ∑ j : Fin m,
        ∫ ω, |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
          (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| ∂μ) atTop (𝓝 0))
    (h28 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => ∑ t ∈ Finset.Icc 1 k,
        ∫ ω, Set.indicator {ω' | ε ≤ ‖ξ k t ω'‖} (fun ω' => ‖ξ k t ω'‖ ^ 2) ω ∂μ) atTop (𝓝 0)) :
    TendstoInDistribution (fun (k : ℕ) (ω : Ω) => ∑ t ∈ Finset.Icc 1 k, ξ k t ω) atTop id
      (fun _ => μ) (multivariateGaussian 0 S) := by
  obtain ⟨C, hC⟩ := h26b
  -- Basic L2 and integrability consequences of h26b and hmeas
  have hmemLp : ∀ k t, 1 ≤ t → t ≤ k → MemLp (ξ k t) 2 μ := by
    intro k t ht1 htk
    have hk1 : 1 ≤ k := le_trans ht1 htk
    have hlint : ∫⁻ ω, (‖ξ k t ω‖₊ : ℝ≥0∞) ^ 2 ∂μ ≤ C := by
      calc ∫⁻ ω, (‖ξ k t ω‖₊ : ℝ≥0∞) ^ 2 ∂μ
          ≤ ∑ s ∈ Finset.Icc 1 k, ∫⁻ ω, (‖ξ k s ω‖₊ : ℝ≥0∞) ^ 2 ∂μ :=
            Finset.single_le_sum (f := fun s => ∫⁻ ω, (‖ξ k s ω‖₊ : ℝ≥0∞) ^ 2 ∂μ)
              (fun _ _ => bot_le) (Finset.mem_Icc.mpr ⟨ht1, htk⟩)
        _ ≤ C := hC k hk1
    rw [memLp_two_iff_integrable_sq_norm (hmeas k t ht1 htk).aestronglyMeasurable]
    refine ⟨(hmeas k t ht1 htk).norm.pow_const 2 |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun ω => ‖‖ξ k t ω‖ ^ 2‖ₑ) = fun ω => (‖ξ k t ω‖₊ : ℝ≥0∞) ^ 2 := by
      ext ω
      simp [enorm_eq_nnnorm, nnnorm_pow]
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.coe_lt_top
  have hint_norm_sq : ∀ k t, 1 ≤ t → t ≤ k → Integrable (fun ω => ‖ξ k t ω‖ ^ 2) μ :=
    fun k t ht1 htk => (memLp_two_iff_integrable_sq_norm
      (hmeas k t ht1 htk).aestronglyMeasurable).mp (hmemLp k t ht1 htk)
  have hint_ξ : ∀ k t, 1 ≤ t → t ≤ k → Integrable (ξ k t) μ :=
    fun k t ht1 htk => (hmemLp k t ht1 htk).integrable one_le_two
  have hint_coord_mul : ∀ k t, 1 ≤ t → t ≤ k → ∀ i j : Fin m,
      Integrable (fun ω => ξ k t ω i * ξ k t ω j) μ := by
    intro k t ht1 htk i j
    refine (hint_norm_sq k t ht1 htk).mono' ?_ (ae_of_all _ fun ω => ?_)
    · have hm := hmeas k t ht1 htk
      have hi : Measurable (fun ω => ξ k t ω i) := (EuclideanSpace.proj i).continuous.measurable.comp hm
      have hj : Measurable (fun ω => ξ k t ω j) := (EuclideanSpace.proj j).continuous.measurable.comp hm
      exact (hi.mul hj).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have hi : |ξ k t ω i| ≤ ‖ξ k t ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ k t ω) i
      have hj : |ξ k t ω j| ≤ ‖ξ k t ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ k t ω) j
      nlinarith [abs_nonneg (ξ k t ω i), abs_nonneg (ξ k t ω j)]
  have hsum_norm_sq_le : ∀ k, 1 ≤ k →
      ∑ t ∈ Finset.Icc 1 k, ∫ ω, ‖ξ k t ω‖ ^ 2 ∂μ ≤ (C : ℝ) := by
    intro k hk1
    have h1 : ∀ t ∈ Finset.Icc 1 k,
        ENNReal.ofReal (∫ ω, ‖ξ k t ω‖ ^ 2 ∂μ) = ∫⁻ ω, (‖ξ k t ω‖₊ : ℝ≥0∞) ^ 2 ∂μ := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      rw [ofReal_integral_eq_lintegral_ofReal (hint_norm_sq k t ht.1 ht.2)
        (ae_of_all _ fun _ => sq_nonneg _)]
      congr 1 with ω
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_eq_nnnorm]
    have h2 : ENNReal.ofReal (∑ t ∈ Finset.Icc 1 k, ∫ ω, ‖ξ k t ω‖ ^ 2 ∂μ) ≤ (C : ℝ≥0∞) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => integral_nonneg fun _ => sq_nonneg _)]
      calc ∑ t ∈ Finset.Icc 1 k, ENNReal.ofReal (∫ ω, ‖ξ k t ω‖ ^ 2 ∂μ)
          = ∑ t ∈ Finset.Icc 1 k, ∫⁻ ω, (‖ξ k t ω‖₊ : ℝ≥0∞) ^ 2 ∂μ :=
            Finset.sum_congr rfl h1
        _ ≤ C := hC k hk1
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp h2
  -- Step 1: S is positive semidefinite
  have hS_psd : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial]
      have h1 := h27a j i
      have h2 := h27a i j
      have heq : (fun k => ∑ t ∈ Finset.Icc 1 k, ∫ ω, ξ k t ω j * ξ k t ω i ∂μ) =
          (fun k => ∑ t ∈ Finset.Icc 1 k, ∫ ω, ξ k t ω i * ξ k t ω j ∂μ) := by
        ext k
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1 with ω
        ring
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    · intro x
      have hlim : Tendsto
          (fun k => ∑ i : Fin m, ∑ j : Fin m,
            x i * x j * (∑ t ∈ Finset.Icc 1 k, ∫ ω, ξ k t ω i * ξ k t ω j ∂μ))
          atTop (𝓝 (∑ i : Fin m, ∑ j : Fin m, x i * x j * S i j)) := by
        refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
        exact (h27a i j).const_mul (x i * x j)
      have hdot : star x ⬝ᵥ S.mulVec x = ∑ i : Fin m, ∑ j : Fin m, x i * x j * S i j := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdot]
      refine ge_of_tendsto' hlim fun k => ?_
      have hnonneg :
          ∑ i : Fin m, ∑ j : Fin m,
            x i * x j * (∑ t ∈ Finset.Icc 1 k, ∫ ω, ξ k t ω i * ξ k t ω j ∂μ) =
          ∑ t ∈ Finset.Icc 1 k, ∫ ω, (∑ i : Fin m, x i * ξ k t ω i) ^ 2 ∂μ := by
        calc ∑ i : Fin m, ∑ j : Fin m,
                x i * x j * (∑ t ∈ Finset.Icc 1 k, ∫ ω, ξ k t ω i * ξ k t ω j ∂μ)
            = ∑ i : Fin m, ∑ j : Fin m,
                ∑ t ∈ Finset.Icc 1 k, ∫ ω, x i * x j * (ξ k t ω i * ξ k t ω j) ∂μ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [integral_const_mul]
          _ = ∑ i : Fin m, ∑ t ∈ Finset.Icc 1 k, ∑ j : Fin m,
                ∫ ω, x i * x j * (ξ k t ω i * ξ k t ω j) ∂μ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t ∈ Finset.Icc 1 k, ∑ i : Fin m, ∑ j : Fin m,
                ∫ ω, x i * x j * (ξ k t ω i * ξ k t ω j) ∂μ := Finset.sum_comm
          _ = ∑ t ∈ Finset.Icc 1 k,
                ∫ ω, ∑ i : Fin m, ∑ j : Fin m, x i * x j * (ξ k t ω i * ξ k t ω j) ∂μ := by
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [Finset.mem_Icc] at ht
              rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
                (hint_coord_mul k t ht.1 ht.2 i j).const_mul (x i * x j))]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_finsetSum _ (fun j _ =>
                (hint_coord_mul k t ht.1 ht.2 i j).const_mul (x i * x j))]
          _ = ∑ t ∈ Finset.Icc 1 k, ∫ ω, (∑ i : Fin m, x i * ξ k t ω i) ^ 2 ∂μ := by
              refine Finset.sum_congr rfl fun t _ => ?_
              congr 1 with ω
              rw [sq, Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hnonneg]
      exact Finset.sum_nonneg fun t _ => integral_nonneg fun _ => sq_nonneg _
  -- Step 2: Reduce TendstoInDistribution to pointwise charFun convergence via Lévy's theorem
  have hsum_meas : ∀ k, AEMeasurable (fun ω => ∑ t ∈ Finset.Icc 1 k, ξ k t ω) μ := by
    intro k
    refine (Finset.measurable_sum (Finset.Icc 1 k) fun t ht => ?_).aemeasurable
    rw [Finset.mem_Icc] at ht
    exact hmeas k t ht.1 ht.2
  refine ⟨hsum_meas, measurable_id.aemeasurable, ?_⟩
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun u => ?_
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
  rw [charFun_multivariateGaussian hS_psd u]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  -- Define 1D projection X k t ω = ⟪u, ξ k t ω⟫
  let X : ℕ → ℕ → Ω → ℝ := fun k t ω => ⟪u, ξ k t ω⟫
  let v : ℕ → ℕ → ℝ := fun k t => ∫ ω, X k t ω ^ 2 ∂μ
  let V : ℕ → ℕ → Ω → ℝ := fun k t => μ[fun ω => X k t ω ^ 2 | rowPast ξ k t]
  have hX_inner : ∀ k t ω, ⟪ξ k t ω, u⟫ = X k t ω := fun k t ω => real_inner_comm u (ξ k t ω)
  have hX_coord : ∀ k t ω, X k t ω = ∑ i : Fin m, u i * ξ k t ω i := by
    intro k t ω
    simp only [X, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hX_sq_coord : ∀ k t ω,
      X k t ω ^ 2 = ∑ i : Fin m, ∑ j : Fin m, (u i * u j) * (ξ k t ω i * ξ k t ω j) := by
    intro k t ω
    rw [hX_coord, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hX_abs_le : ∀ k t ω, |X k t ω| ≤ ‖u‖ * ‖ξ k t ω‖ := fun k t ω =>
    abs_real_inner_le_norm u (ξ k t ω)
  have hX_sq_le : ∀ k t ω, X k t ω ^ 2 ≤ ‖u‖ ^ 2 * ‖ξ k t ω‖ ^ 2 := by
    intro k t ω
    have h1 := hX_abs_le k t ω
    have h2 : |X k t ω| ^ 2 ≤ (‖u‖ * ‖ξ k t ω‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs, mul_pow] using h2
  have hX_meas : ∀ k t, 1 ≤ t → t ≤ k → Measurable (X k t) := fun k t ht1 htk =>
    (continuous_const.inner continuous_id).measurable.comp (hmeas k t ht1 htk)
  have hX_int : ∀ k t, 1 ≤ t → t ≤ k → Integrable (X k t) μ := fun k t ht1 htk =>
    (innerSL ℝ u).integrable_comp (hint_ξ k t ht1 htk)
  have hX_sq_int : ∀ k t, 1 ≤ t → t ≤ k → Integrable (fun ω => X k t ω ^ 2) μ := by
    intro k t ht1 htk
    refine ((hint_norm_sq k t ht1 htk).const_mul (‖u‖ ^ 2)).mono'
      ((hX_meas k t ht1 htk).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hX_sq_le k t ω
  have hv_nonneg : ∀ k t, 0 ≤ v k t := fun k t => integral_nonneg fun _ => sq_nonneg _
  have hv_sum_le : ∀ k, 1 ≤ k → ∑ t ∈ Finset.Icc 1 k, v k t ≤ ‖u‖ ^ 2 * (C : ℝ) := by
    intro k hk1
    calc ∑ t ∈ Finset.Icc 1 k, v k t
        ≤ ∑ t ∈ Finset.Icc 1 k, ∫ ω, ‖u‖ ^ 2 * ‖ξ k t ω‖ ^ 2 ∂μ := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_Icc] at ht
          exact integral_mono (hX_sq_int k t ht.1 ht.2)
            ((hint_norm_sq k t ht.1 ht.2).const_mul _) (hX_sq_le k t)
      _ = ‖u‖ ^ 2 * ∑ t ∈ Finset.Icc 1 k, ∫ ω, ‖ξ k t ω‖ ^ 2 ∂μ := by
          simp_rw [integral_const_mul, ← Finset.mul_sum]
      _ ≤ ‖u‖ ^ 2 * (C : ℝ) := by
          gcongr
          exact hsum_norm_sq_le k hk1
  -- charFun of the sum in terms of X
  have hcharFun_eq : ∀ k,
      charFun (μ.map (fun ω => ∑ t ∈ Finset.Icc 1 k, ξ k t ω)) u =
        ∫ ω, Complex.exp (((∑ t ∈ Finset.Icc 1 k, X k t ω : ℝ) : ℂ) * I) ∂μ := by
    intro k
    rw [charFun_apply, integral_map (hsum_meas k) (by fun_prop)]
    congr 1 with ω
    congr 2
    rw [sum_inner]
    exact congrArg Complex.ofReal (Finset.sum_congr rfl fun t _ => hX_inner k t ω)
  -- Step 3: ∑_{t=1}^k v k t → u ⬝ᵥ S *ᵥ u
  have hv_tendsto :
      Tendsto (fun k => ∑ t ∈ Finset.Icc 1 k, v k t) atTop (𝓝 (u ⬝ᵥ S *ᵥ u)) := by
    have hdot : u ⬝ᵥ S.mulVec u = ∑ i : Fin m, ∑ j : Fin m, (u i * u j) * S i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdot]
    have hlim : Tendsto
        (fun k => ∑ i : Fin m, ∑ j : Fin m,
          (u i * u j) * (∑ t ∈ Finset.Icc 1 k, ∫ ω, ξ k t ω i * ξ k t ω j ∂μ))
        atTop (𝓝 (∑ i : Fin m, ∑ j : Fin m, (u i * u j) * S i j)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (h27a i j).const_mul (u i * u j)
    refine hlim.congr fun k => ?_
    calc ∑ i : Fin m, ∑ j : Fin m,
            (u i * u j) * (∑ t ∈ Finset.Icc 1 k, ∫ ω, ξ k t ω i * ξ k t ω j ∂μ)
        = ∑ i : Fin m, ∑ j : Fin m,
            ∑ t ∈ Finset.Icc 1 k, ∫ ω, (u i * u j) * (ξ k t ω i * ξ k t ω j) ∂μ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => (integral_const_mul _ _).symm
      _ = ∑ i : Fin m, ∑ t ∈ Finset.Icc 1 k, ∑ j : Fin m,
            ∫ ω, (u i * u j) * (ξ k t ω i * ξ k t ω j) ∂μ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t ∈ Finset.Icc 1 k, ∑ i : Fin m, ∑ j : Fin m,
            ∫ ω, (u i * u j) * (ξ k t ω i * ξ k t ω j) ∂μ := Finset.sum_comm
      _ = ∑ t ∈ Finset.Icc 1 k, v k t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_Icc] at ht
          simp only [v]
          simp_rw [hX_sq_coord k t]
          rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
            (hint_coord_mul k t ht.1 ht.2 i j).const_mul _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ (fun j _ =>
            (hint_coord_mul k t ht.1 ht.2 i j).const_mul _)]
  -- Hence exp(-(∑ v k t)/2) → exp(-(u ⬝ᵥ S *ᵥ u)/2)
  have hexp_v_tendsto :
      Tendsto (fun k => Complex.exp (-((∑ t ∈ Finset.Icc 1 k, v k t : ℝ) : ℂ) / 2))
        atTop (𝓝 (Complex.exp (-((u ⬝ᵥ S.mulVec u : ℝ) : ℂ) / 2))) := by
    have hcont : Continuous (fun r : ℝ => Complex.exp (-(r : ℂ) / 2)) := by fun_prop
    exact (hcont.tendsto _).comp hv_tendsto
  -- Conditional expectation properties for X and X^2
  have hX_condExp_zero : ∀ k t, 1 ≤ t → t ≤ k → μ[X k t | rowPast ξ k t] =ᵐ[μ] 0 := by
    intro k t ht1 htk
    have hcomm := (innerSL ℝ u).comp_condExp_comm (m := rowPast ξ k t) (hint_ξ k t ht1 htk)
    filter_upwards [hcomm, h26a k t ht1 htk] with ω hω1 hω2
    have hcomp : ((innerSL ℝ u) ∘ ξ k t) = X k t := rfl
    rw [hcomp] at hω1
    rw [← hω1]
    simp only [Function.comp_apply, hω2, Pi.zero_apply, map_zero]
  have hV_diff_le : ∀ k t, 1 ≤ t → t ≤ k →
      ∫ ω, |v k t - V k t ω| ∂μ ≤ ‖u‖ ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        ∫ ω, |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
          (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| ∂μ := by
    intro k t ht1 htk
    have hv_eq : v k t = ∑ i : Fin m, ∑ j : Fin m,
        (u i * u j) * (∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) := by
      simp only [v]
      simp_rw [hX_sq_coord k t]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        (hint_coord_mul k t ht1 htk i j).const_mul _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ =>
        (hint_coord_mul k t ht1 htk i j).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have hV_eq : V k t =ᵐ[μ] fun ω => ∑ i : Fin m, ∑ j : Fin m,
        (u i * u j) * (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω := by
      have h1 : V k t = μ[fun ω => ∑ i : Fin m, ∑ j : Fin m,
          (u i * u j) * (ξ k t ω i * ξ k t ω j) | rowPast ξ k t] := by
        simp only [V]
        congr 1 with ω
        exact hX_sq_coord k t ω
      rw [h1]
      have hsum1 : μ[fun ω => ∑ i : Fin m, ∑ j : Fin m,
          (u i * u j) * (ξ k t ω i * ξ k t ω j) | rowPast ξ k t] =ᵐ[μ]
          fun ω => ∑ i : Fin m,
            μ[fun ω' => ∑ j : Fin m, (u i * u j) * (ξ k t ω' i * ξ k t ω' j) | rowPast ξ k t] ω := by
        have hfeq : (fun ω => ∑ i : Fin m, ∑ j : Fin m, (u i * u j) * (ξ k t ω i * ξ k t ω j)) =
            ∑ i : Fin m, fun ω => ∑ j : Fin m, (u i * u j) * (ξ k t ω i * ξ k t ω j) := by
          ext ω; simp
        rw [hfeq]
        have hs := condExp_finsetSum (m := rowPast ξ k t) (μ := μ)
          (s := Finset.univ) (f := fun i ω => ∑ j : Fin m, (u i * u j) * (ξ k t ω i * ξ k t ω j))
          (fun i _ => integrable_finsetSum _ fun j _ =>
            (hint_coord_mul k t ht1 htk i j).const_mul _)
        filter_upwards [hs] with ω hω
        simpa [Finset.sum_apply] using hω
      have hsum2 : ∀ i : Fin m,
          μ[fun ω => ∑ j : Fin m, (u i * u j) * (ξ k t ω i * ξ k t ω j) | rowPast ξ k t] =ᵐ[μ]
          fun ω => ∑ j : Fin m,
            (u i * u j) * (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω := by
        intro i
        have hfeq : (fun ω => ∑ j : Fin m, (u i * u j) * (ξ k t ω i * ξ k t ω j)) =
            ∑ j : Fin m, fun ω => (u i * u j) * (ξ k t ω i * ξ k t ω j) := by
          ext ω; simp
        rw [hfeq]
        have hs := condExp_finsetSum (m := rowPast ξ k t) (μ := μ)
          (s := Finset.univ) (f := fun j ω => (u i * u j) * (ξ k t ω i * ξ k t ω j))
          (fun j _ => (hint_coord_mul k t ht1 htk i j).const_mul _)
        have hsmul : ∀ j : Fin m,
            μ[fun ω => (u i * u j) * (ξ k t ω i * ξ k t ω j) | rowPast ξ k t] =ᵐ[μ]
            fun ω => (u i * u j) * (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω := by
          intro j
          have h := condExp_smul (m := rowPast ξ k t) (μ := μ) (u i * u j)
            (fun ω => ξ k t ω i * ξ k t ω j)
          exact h
        have hforall : ∀ᵐ ω ∂μ, ∀ j : Fin m,
            μ[fun ω' => (u i * u j) * (ξ k t ω' i * ξ k t ω' j) | rowPast ξ k t] ω =
              (u i * u j) * (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω :=
          ae_all_iff.mpr hsmul
        filter_upwards [hs, hforall] with ω hω1 hω2
        rw [hω1]
        simp only [Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => hω2 j
      have hforall_i : ∀ᵐ ω ∂μ, ∀ i : Fin m,
          μ[fun ω' => ∑ j : Fin m, (u i * u j) * (ξ k t ω' i * ξ k t ω' j) | rowPast ξ k t] ω =
            ∑ j : Fin m,
              (u i * u j) * (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω :=
        ae_all_iff.mpr hsum2
      filter_upwards [hsum1, hforall_i] with ω hω1 hω2
      rw [hω1]
      exact Finset.sum_congr rfl fun i _ => hω2 i
    have hpw : ∀ᵐ ω ∂μ, |v k t - V k t ω| ≤ ‖u‖ ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
          (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| := by
      filter_upwards [hV_eq] with ω hω
      rw [hv_eq, hω]
      have hsub :
          (∑ i : Fin m, ∑ j : Fin m, (u i * u j) * (∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ)) -
          (∑ i : Fin m, ∑ j : Fin m,
            (u i * u j) * (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω) =
          ∑ i : Fin m, ∑ j : Fin m, (u i * u j) *
            ((∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
              (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      calc |∑ i : Fin m, ∑ j : Fin m, (u i * u j) *
              ((∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
                (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω)|
          ≤ ∑ i : Fin m, |∑ j : Fin m, (u i * u j) *
              ((∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
                (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |(u i * u j) *
              ((∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
                (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω)| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖u‖ ^ 2 *
              |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
                (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            gcongr
            rw [abs_mul, sq]
            have hi : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
            have hj : |u j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u j
            exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
        _ = ‖u‖ ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
              |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
                (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| := by
            simp_rw [← Finset.mul_sum]
    have hint_lhs : Integrable (fun ω => |v k t - V k t ω|) μ :=
      ((integrable_const _).sub integrable_condExp).abs
    have hint_term : ∀ i j : Fin m,
        Integrable (fun ω => |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
          (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω|) μ :=
      fun i j => ((integrable_const _).sub integrable_condExp).abs
    have hint_rhs : Integrable (fun ω => ‖u‖ ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
          (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω|) μ :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        hint_term i j).const_mul _
    calc ∫ ω, |v k t - V k t ω| ∂μ
        ≤ ∫ ω, ‖u‖ ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
            |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
              (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| ∂μ :=
          integral_mono_ae hint_lhs hint_rhs hpw
      _ = ‖u‖ ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
            ∫ ω, |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
              (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
            integrable_finsetSum _ fun j _ => hint_term i j)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ (fun j _ => hint_term i j)]
  -- Lindeberg condition for X
  have hX_lind : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k => ∑ t ∈ Finset.Icc 1 k,
        ∫ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω ∂μ)
        atTop (𝓝 0) := by
    intro δ hδ
    by_cases hu : u = 0
    · have hzero : (fun k => ∑ t ∈ Finset.Icc 1 k,
          ∫ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω ∂μ) =
          fun _ => 0 := by
        ext k
        refine Finset.sum_eq_zero fun t _ => ?_
        have : ∀ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω = 0 := by
          intro ω
          simp [X, hu]
        simp [this]
      rw [hzero]
      exact tendsto_const_nhds
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hlim := (h28 (δ / ‖u‖) (div_pos hδ hu_pos)).const_mul (‖u‖ ^ 2)
      rw [mul_zero] at hlim
      refine squeeze_zero (fun k => Finset.sum_nonneg fun t _ => integral_nonneg fun ω => ?_)
        (fun k => ?_) hlim
      · exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        rw [Finset.mem_Icc] at ht
        rw [← integral_const_mul]
        have hsub : {ω' | δ ≤ |X k t ω'|} ⊆ {ω' | δ / ‖u‖ ≤ ‖ξ k t ω'‖} := by
          intro ω hω
          change δ / ‖u‖ ≤ ‖ξ k t ω‖
          rw [div_le_iff₀ hu_pos]
          calc δ ≤ |X k t ω| := hω
            _ ≤ ‖u‖ * ‖ξ k t ω‖ := hX_abs_le k t ω
            _ = ‖ξ k t ω‖ * ‖u‖ := mul_comm _ _
        have hm1 : MeasurableSet {ω' | δ ≤ |X k t ω'|} :=
          measurableSet_le measurable_const (hX_meas k t ht.1 ht.2).abs
        have hm2 : MeasurableSet {ω' | δ / ‖u‖ ≤ ‖ξ k t ω'‖} :=
          measurableSet_le measurable_const (hmeas k t ht.1 ht.2).norm
        have hint1 : Integrable (Set.indicator {ω' | δ ≤ |X k t ω'|}
            (fun ω' => X k t ω' ^ 2)) μ := (hX_sq_int k t ht.1 ht.2).indicator hm1
        have hint2 : Integrable (fun ω => ‖u‖ ^ 2 *
            Set.indicator {ω' | δ / ‖u‖ ≤ ‖ξ k t ω'‖} (fun ω' => ‖ξ k t ω'‖ ^ 2) ω) μ :=
          ((hint_norm_sq k t ht.1 ht.2).indicator hm2).const_mul _
        refine integral_mono hint1 hint2 fun ω => ?_
        by_cases hmem : ω ∈ {ω' | δ ≤ |X k t ω'|}
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hsub hmem)]
          exact hX_sq_le k t ω
        · rw [Set.indicator_of_notMem hmem]
          exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω)
  -- Step 4: Main telescoping bound: charFun(k)(u) - exp(-(∑ v k t)/2) → 0
  have hdiff_tendsto :
      Tendsto (fun k => charFun (μ.map (fun ω => ∑ t ∈ Finset.Icc 1 k, ξ k t ω)) u -
        Complex.exp (-((∑ t ∈ Finset.Icc 1 k, v k t : ℝ) : ℂ) / 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose δ > 0 so that (δ/6 + δ^2/8) * (‖u‖^2 * C) < ε / 2
    let M : ℝ := ‖u‖ ^ 2 * (C : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min 1 (ε / (2 * M))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_bound : (δ / 6 + δ ^ 2 / 8) * (‖u‖ ^ 2 * (C : ℝ)) < ε / 2 := by
      have h1 : δ / 6 + δ ^ 2 / 8 ≤ δ / 2 := by nlinarith [hδ_pos, hδ_le1]
      have h2 : δ * (‖u‖ ^ 2 * (C : ℝ)) < δ * M := by
        have hlt : ‖u‖ ^ 2 * (C : ℝ) < M := lt_add_one _
        exact mul_lt_mul_of_pos_left hlt hδ_pos
      have h3 : δ * M ≤ ε / 2 := by
        calc δ * M ≤ (ε / (2 * M)) * M :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
          _ = ε / 2 := by field_simp
      nlinarith [sq_nonneg ‖u‖, (C : ℝ≥0).coe_nonneg]
    -- Let L_k and B_k be the Lindeberg and conditional-variance sums
    let L : ℕ → ℝ := fun k => ∑ t ∈ Finset.Icc 1 k,
      ∫ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω ∂μ
    let B : ℕ → ℝ := fun k => ∑ t ∈ Finset.Icc 1 k, ∑ i : Fin m, ∑ j : Fin m,
      ∫ ω, |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
        (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| ∂μ
    have htail_tendsto :
        Tendsto (fun k => (1 + ‖u‖ ^ 2 * (C : ℝ) / 8) * L k + (1 / 2) * ‖u‖ ^ 2 * B k)
          atTop (𝓝 0) := by
      have hL0 := (hX_lind δ hδ_pos).const_mul (1 + ‖u‖ ^ 2 * (C : ℝ) / 8)
      have hB0 := h27b.const_mul ((1 / 2 : ℝ) * ‖u‖ ^ 2)
      simpa using hL0.add hB0
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_tendsto) (ε / 2) (half_pos hε)
    refine ⟨max K 1, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
    have hkK : K ≤ k := le_trans (le_max_left K 1) hk
    rw [dist_zero_right]
    -- Pointwise telescoping bound for fixed k ≥ 1
    rw [hcharFun_eq k]
    have hconst_int : Complex.exp (-((∑ t ∈ Finset.Icc 1 k, v k t : ℝ) : ℂ) / 2) =
        ∫ _ : Ω, Complex.exp (-((∑ t ∈ Finset.Icc 1 k, v k t : ℝ) : ℂ) / 2) ∂μ := by
      simp
    rw [hconst_int, ← integral_sub]
    swap
    · refine Integrable.of_bound (by
        have hm : Measurable (fun ω => ∑ t ∈ Finset.Icc 1 k, X k t ω) :=
          Finset.measurable_sum (Finset.Icc 1 k) fun t ht => by
            rw [Finset.mem_Icc] at ht
            exact hX_meas k t ht.1 ht.2
        exact (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp hm).mul_const I)).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    swap
    · exact integrable_const _
    -- Rewrite integrand with telescoping identity
    let Z : ℕ → Ω → ℂ := fun t ω =>
      Complex.exp (((∑ s ∈ Finset.Ico 1 t, X k s ω : ℝ) : ℂ) * I -
        ((∑ s ∈ Finset.Ioc t k, v k s : ℝ) : ℂ) / 2)
    have hZ_norm_le : ∀ t ω, ‖Z t ω‖ ≤ 1 := by
      intro t ω
      rw [Complex.norm_exp]
      have hre : ((((∑ s ∈ Finset.Ico 1 t, X k s ω : ℝ) : ℂ) * I -
          ((∑ s ∈ Finset.Ioc t k, v k s : ℝ) : ℂ) / 2)).re =
          -(∑ s ∈ Finset.Ioc t k, v k s) / 2 := by
        simp [neg_div]
      rw [hre]
      exact Real.exp_le_one_iff.mpr (by
        have hsum_nn : 0 ≤ ∑ s ∈ Finset.Ioc t k, v k s :=
          Finset.sum_nonneg fun s _ => hv_nonneg k s
        linarith)
    have hZ_sm : ∀ t, StronglyMeasurable[rowPast ξ k t] (Z t) := by
      intro t
      have hsm_sum := stronglyMeasurable_rowPast_inner_sum ξ u k t
      have hcont : Continuous (fun r : ℝ => Complex.exp
          ((r : ℂ) * I - ((∑ s ∈ Finset.Ioc t k, v k s : ℝ) : ℂ) / 2)) := by fun_prop
      exact hcont.comp_stronglyMeasurable hsm_sum
    have hZ_sm0 : ∀ t, 1 ≤ t → t ≤ k → StronglyMeasurable (Z t) := fun t _ htk =>
      (hZ_sm t).mono (rowPast_le ξ hmeas (by omega))
    have htel_eq : (fun ω => Complex.exp (((∑ t ∈ Finset.Icc 1 k, X k t ω : ℝ) : ℂ) * I) -
        Complex.exp (-((∑ t ∈ Finset.Icc 1 k, v k t : ℝ) : ℂ) / 2)) =
        fun ω => ∑ t ∈ Finset.Icc 1 k,
          Z t ω * (Complex.exp ((X k t ω : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2)) := by
      ext ω
      exact cexp_sum_sub_exp_neg_half k (fun s => X k s ω) (fun s => v k s)
    rw [htel_eq]
    have hterm_int : ∀ t ∈ Finset.Icc 1 k,
        Integrable (fun ω => Z t ω *
          (Complex.exp ((X k t ω : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2))) μ := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      refine Integrable.of_bound ?_ 2 (ae_of_all _ fun ω => ?_)
      · have hsm2 : StronglyMeasurable (fun ω =>
            Complex.exp ((X k t ω : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2)) := by
          have hcont : Continuous (fun r : ℝ =>
              Complex.exp ((r : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2)) := by fun_prop
          exact hcont.comp_stronglyMeasurable (hX_meas k t ht.1 ht.2).stronglyMeasurable
        exact ((hZ_sm0 t ht.1 ht.2).mul hsm2).aestronglyMeasurable
      · calc ‖Z t ω * (Complex.exp ((X k t ω : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2))‖
            = ‖Z t ω‖ * ‖Complex.exp ((X k t ω : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2)‖ :=
              norm_mul _ _
          _ ≤ 1 * (‖Complex.exp ((X k t ω : ℂ) * I)‖ + ‖Complex.exp (-(v k t : ℂ) / 2)‖) := by
              gcongr
              · exact hZ_norm_le t ω
              · exact norm_sub_le _ _
          _ ≤ 1 * (1 + 1) := by
              gcongr
              · simp
              · rw [Complex.norm_exp]
                have hre : (-(v k t : ℂ) / 2).re = -(v k t) / 2 := by simp [neg_div]
                rw [hre]
                exact Real.exp_le_one_iff.mpr (by linarith [hv_nonneg k t])
          _ = 2 := by norm_num
    rw [integral_finsetSum _ hterm_int]
    -- Bound each term t ∈ Icc 1 k using the per-step martingale bound
    have hterm_bound : ∀ t ∈ Finset.Icc 1 k,
        ‖∫ ω, Z t ω * (Complex.exp ((X k t ω : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2)) ∂μ‖ ≤
        (δ / 6) * v k t +
        ∫ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω ∂μ +
        (1 / 2) * ∫ ω, |v k t - V k t ω| ∂μ +
        v k t ^ 2 / 8 := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      exact martingale_step_charFun_bound (rowPast_le ξ hmeas (by omega)) hδ_pos
        (hX_meas k t ht.1 ht.2) (hX_int k t ht.1 ht.2) (hX_sq_int k t ht.1 ht.2)
        (hX_condExp_zero k t ht.1 ht.2) (hZ_sm t) (hZ_norm_le t)
    -- Bound v k t ≤ δ^2 + L k for each t ∈ Icc 1 k
    have hv_le_δ : ∀ t ∈ Finset.Icc 1 k, v k t ≤ δ ^ 2 + L k := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have hm_set : MeasurableSet {ω' | δ ≤ |X k t ω'|} :=
        measurableSet_le measurable_const (hX_meas k t ht.1 ht.2).abs
      have h1 : v k t ≤ δ ^ 2 +
          ∫ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω ∂μ := by
        calc v k t = ∫ ω, X k t ω ^ 2 ∂μ := rfl
          _ ≤ ∫ ω, (δ ^ 2 +
                Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω) ∂μ := by
              refine integral_mono (hX_sq_int k t ht.1 ht.2)
                ((integrable_const _).add ((hX_sq_int k t ht.1 ht.2).indicator hm_set)) fun ω => ?_
              by_cases hmem : δ ≤ |X k t ω|
              · rw [Set.indicator_of_mem (show ω ∈ {ω' | δ ≤ |X k t ω'|} from hmem)]
                linarith [sq_nonneg δ]
              · push Not at hmem
                have hnot : ω ∉ {ω' | δ ≤ |X k t ω'|} := not_le.mpr hmem
                rw [Set.indicator_of_notMem hnot, add_zero]
                have h2 : |X k t ω| ^ 2 ≤ δ ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hmem.le 2
                simpa [sq_abs] using h2
          _ = δ ^ 2 +
                ∫ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω ∂μ := by
              rw [integral_add (integrable_const _) ((hX_sq_int k t ht.1 ht.2).indicator hm_set)]
              simp
      have h2 : ∫ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω ∂μ ≤ L k :=
        Finset.single_le_sum
          (f := fun s => ∫ ω, Set.indicator {ω' | δ ≤ |X k s ω'|} (fun ω' => X k s ω' ^ 2) ω ∂μ)
          (fun s _ => integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω)
          (Finset.mem_Icc.mpr ht)
      linarith
    -- Sum everything over t ∈ Icc 1 k
    have hsum_vsq : ∑ t ∈ Finset.Icc 1 k, v k t ^ 2 / 8 ≤
        (δ ^ 2 + L k) * (‖u‖ ^ 2 * (C : ℝ)) / 8 := by
      calc ∑ t ∈ Finset.Icc 1 k, v k t ^ 2 / 8
          ≤ ∑ t ∈ Finset.Icc 1 k, (δ ^ 2 + L k) * v k t / 8 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hvt := hv_le_δ t ht
            have hnn := hv_nonneg k t
            nlinarith
        _ = (δ ^ 2 + L k) * (∑ t ∈ Finset.Icc 1 k, v k t) / 8 := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ (δ ^ 2 + L k) * (‖u‖ ^ 2 * (C : ℝ)) / 8 := by
            have hLnn : 0 ≤ L k := Finset.sum_nonneg fun s _ =>
              integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω
            have h1 : 0 ≤ δ ^ 2 + L k := by positivity
            have h2 := hv_sum_le k hk1
            nlinarith
    have hsum_V : ∑ t ∈ Finset.Icc 1 k, (1 / 2) * ∫ ω, |v k t - V k t ω| ∂μ ≤
        (1 / 2) * ‖u‖ ^ 2 * B k := by
      calc ∑ t ∈ Finset.Icc 1 k, (1 / 2) * ∫ ω, |v k t - V k t ω| ∂μ
          ≤ ∑ t ∈ Finset.Icc 1 k, (1 / 2) * (‖u‖ ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
              ∫ ω, |(∫ ω', ξ k t ω' i * ξ k t ω' j ∂μ) -
                (μ[fun ω' => ξ k t ω' i * ξ k t ω' j | rowPast ξ k t]) ω| ∂μ) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [Finset.mem_Icc] at ht
            gcongr
            exact hV_diff_le k t ht.1 ht.2
        _ = (1 / 2) * ‖u‖ ^ 2 * B k := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
            rfl
    have htail_lt : (1 + ‖u‖ ^ 2 * (C : ℝ) / 8) * L k + (1 / 2) * ‖u‖ ^ 2 * B k < ε / 2 := by
      have hK' := hK k hkK
      rw [Real.dist_eq, sub_zero] at hK'
      exact (le_abs_self _).trans_lt hK'
    calc ‖∑ t ∈ Finset.Icc 1 k,
            ∫ ω, Z t ω * (Complex.exp ((X k t ω : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2)) ∂μ‖
        ≤ ∑ t ∈ Finset.Icc 1 k,
            ‖∫ ω, Z t ω * (Complex.exp ((X k t ω : ℂ) * I) - Complex.exp (-(v k t : ℂ) / 2)) ∂μ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 k, ((δ / 6) * v k t +
            ∫ ω, Set.indicator {ω' | δ ≤ |X k t ω'|} (fun ω' => X k t ω' ^ 2) ω ∂μ +
            (1 / 2) * ∫ ω, |v k t - V k t ω| ∂μ +
            v k t ^ 2 / 8) := Finset.sum_le_sum hterm_bound
      _ = (δ / 6) * (∑ t ∈ Finset.Icc 1 k, v k t) + L k +
          (∑ t ∈ Finset.Icc 1 k, (1 / 2) * ∫ ω, |v k t - V k t ω| ∂μ) +
          (∑ t ∈ Finset.Icc 1 k, v k t ^ 2 / 8) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, L]
      _ ≤ (δ / 6) * (‖u‖ ^ 2 * (C : ℝ)) + L k +
          (1 / 2) * ‖u‖ ^ 2 * B k +
          (δ ^ 2 + L k) * (‖u‖ ^ 2 * (C : ℝ)) / 8 := by
            have h1 := hv_sum_le k hk1
            have h2 : (δ / 6) * (∑ t ∈ Finset.Icc 1 k, v k t) ≤
                (δ / 6) * (‖u‖ ^ 2 * (C : ℝ)) := by
              gcongr
            linarith [h2, hsum_V, hsum_vsq]
      _ = (δ / 6 + δ ^ 2 / 8) * (‖u‖ ^ 2 * (C : ℝ)) +
          ((1 + ‖u‖ ^ 2 * (C : ℝ) / 8) * L k + (1 / 2) * ‖u‖ ^ 2 * B k) := by ring
      _ < ε / 2 + ε / 2 := add_lt_add hδ_bound htail_lt
      _ = ε := add_halves ε
  -- Combine hdiff_tendsto and hexp_v_tendsto
  have hfinal := hdiff_tendsto.add hexp_v_tendsto
  simp only [sub_add_cancel, zero_add] at hfinal
  simpa [neg_div] using hfinal
