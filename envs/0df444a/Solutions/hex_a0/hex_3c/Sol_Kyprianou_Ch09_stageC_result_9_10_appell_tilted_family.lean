-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_appell_tilted_family
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T13:02:56.503945+00:00
-- url     : https://prove2.me/submissions/16547d19-e1af-478a-bfdc-3769a5a567a0

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

set_option maxHeartbeats 0 in
theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hYsm : AEStronglyMeasurable Y μ)
    (n : ℕ),
    ∃ (β : ℝ → ℕ → ℝ) (Q : ℝ → ℕ → Polynomial ℝ),
      (∀ θ : ℝ, 0 < θ → β θ 0 = 1) ∧
      (∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 1 ≤ k →
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * β θ (k - i) *
          (if i = 0 then 1 else
            (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) /
              (∫ ω, Real.exp (-θ * Y ω) ∂μ))) = 0) ∧
      (∀ θ : ℝ, 0 < θ → ∀ k : ℕ,
        Q θ k = ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k i : ℝ) * β θ (k - i)) * Polynomial.X ^ i) ∧
      (∀ θ : ℝ, 0 < θ →
        Kyprianou.Ch09.B1.AppellPolynomialFamily
          ((ENNReal.ofReal (∫ ω, Real.exp (-θ * Y ω) ∂μ))⁻¹ •
            μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-θ * Y ω))))
          Y n (Q θ)) := by
  intro Ω _ μ _ Y hY0 hYsm n
  classical
  -- The tilted normalisation, moments, and normalised moments.
  let φ : ℝ → ℝ := fun θ => ∫ ω, Real.exp (-θ * Y ω) ∂μ
  let w : ℝ → ℕ → ℝ := fun θ i => ∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ
  let v : ℝ → ℕ → ℝ := fun θ i => if i = 0 then 1 else w θ i / φ θ
  -- Course-of-values recursion: b θ m is the m-th approximant function.
  let b : ℝ → ℕ → ℕ → ℝ := fun θ =>
    Nat.rec (motive := fun _ => ℕ → ℝ)
      (fun j => if j = 0 then 1 else 0)
      (fun m bm => Function.update bm (m + 1)
        (- ∑ i ∈ Finset.range (m + 1), (Nat.choose (m + 1) (i + 1) : ℝ) *
          bm (m + 1 - (i + 1)) * v θ (i + 1)))
  have hφe : ∀ θ, φ θ = ∫ ω, Real.exp (-θ * Y ω) ∂μ := fun θ => rfl
  have hwe : ∀ θ i, w θ i = ∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ :=
    fun θ i => rfl
  have hve : ∀ θ i, v θ i = if i = 0 then 1 else w θ i / φ θ := fun θ i => rfl
  have hb0 : ∀ θ, b θ 0 = fun j => if j = 0 then 1 else 0 := fun θ => rfl
  have hbS : ∀ θ m, b θ (m + 1) = Function.update (b θ m) (m + 1)
      (- ∑ i ∈ Finset.range (m + 1), (Nat.choose (m + 1) (i + 1) : ℝ) *
        b θ m (m + 1 - (i + 1)) * v θ (i + 1)) := fun θ m => rfl
  have hv0 : ∀ θ, v θ 0 = 1 := by
    intro θ; simp [hve θ 0]
  have hvi : ∀ θ i, i ≠ 0 → v θ i = w θ i / φ θ := by
    intro θ i hi; rw [hve θ i]; exact if_neg hi
  -- Measurability and integrability of the tilted integrands.
  have hexp_aesm : ∀ θ, AEStronglyMeasurable (fun ω => Real.exp (-θ * Y ω)) μ :=
    fun θ => Real.continuous_exp.comp_aestronglyMeasurable (hYsm.const_mul (-θ))
  have hexp_int : ∀ θ, 0 < θ → Integrable (fun ω => Real.exp (-θ * Y ω)) μ := by
    intro θ hθ
    apply (integrable_const (1 : ℝ)).mono' (hexp_aesm θ)
    filter_upwards [hY0] with ω hω
    have h1 : Real.exp (-θ * Y ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hω)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa using h1
  have hφpos : ∀ θ, 0 < θ → 0 < φ θ := by
    intro θ hθ
    rw [hφe, integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ω => le_of_lt (Real.exp_pos _)) (hexp_int θ hθ)]
    have hsupp : Function.support (fun ω => Real.exp (-θ * Y ω)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      simp [Function.mem_support, Real.exp_ne_zero]
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hφne : ∀ θ, 0 < θ → φ θ ≠ 0 := fun θ hθ => ne_of_gt (hφpos θ hθ)
  have hw0 : ∀ θ, w θ 0 = φ θ := by
    intro θ
    rw [hwe, hφe]
    simp
  -- Pointwise bound t^i e^{-θt} ≤ i! / θ^i for t ≥ 0.
  have hbound : ∀ (θ : ℝ), 0 < θ → ∀ (i : ℕ) (t : ℝ), 0 ≤ t →
      t ^ i * Real.exp (-θ * t) ≤ (Nat.factorial i : ℝ) / θ ^ i := by
    intro θ hθ i t ht
    have hθt : 0 ≤ θ * t := mul_nonneg hθ.le ht
    have hfact : (0 : ℝ) < (Nat.factorial i : ℝ) := by exact_mod_cast Nat.factorial_pos i
    have h1 : (θ * t) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp (θ * t) :=
      Real.pow_div_factorial_le_exp (θ * t) hθt i
    have h2 : (θ * t) ^ i ≤ (Nat.factorial i : ℝ) * Real.exp (θ * t) := by
      rw [mul_comm ((Nat.factorial i : ℝ)) (Real.exp (θ * t))]
      exact (div_le_iff₀ hfact).mp h1
    have hE : (0 : ℝ) < Real.exp (θ * t) := Real.exp_pos _
    have hE' : Real.exp (θ * t) ≠ 0 := hE.ne'
    have hθi : (0 : ℝ) < θ ^ i := pow_pos hθ i
    have hθi' : θ ^ i ≠ 0 := hθi.ne'
    have h4 : t ^ i * Real.exp (-θ * t)
        = (θ * t) ^ i / (θ ^ i * Real.exp (θ * t)) := by
      rw [show (-θ * t) = -(θ * t) by ring, Real.exp_neg, mul_pow,
        eq_div_iff (mul_ne_zero hθi' hE')]
      have hE'' : (Real.exp (θ * t))⁻¹ * Real.exp (θ * t) = 1 := inv_mul_cancel₀ hE'
      have hrw : t ^ i * (Real.exp (θ * t))⁻¹ * (θ ^ i * Real.exp (θ * t))
          = (t ^ i * θ ^ i) * ((Real.exp (θ * t))⁻¹ * Real.exp (θ * t)) := by ring
      rw [hrw, hE'', mul_one]
      ring
    rw [h4, div_le_div_iff₀ (mul_pos hθi hE) (pow_pos hθ i)]
    have h8 : (θ * t) ^ i * θ ^ i
        ≤ ((Nat.factorial i : ℝ) * Real.exp (θ * t)) * θ ^ i :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg hθ.le i)
    refine h8.trans_eq ?_
    ring
  have hw_int : ∀ θ, 0 < θ → ∀ i,
      Integrable (fun ω => (Y ω) ^ i * Real.exp (-θ * Y ω)) μ := by
    intro θ hθ i
    apply (integrable_const ((Nat.factorial i : ℝ) / θ ^ i)).mono'
      ((hYsm.pow i).mul (hexp_aesm θ))
    filter_upwards [hY0] with ω hω
    simp only [Pi.mul_apply, Pi.pow_apply]
    have hb := hbound θ hθ i (Y ω) hω
    have hC : (0 : ℝ) ≤ (Nat.factorial i : ℝ) / θ ^ i :=
      div_nonneg (by exact_mod_cast (Nat.factorial_pos i).le) (pow_nonneg hθ.le i)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg hω i) (Real.exp_pos _).le)]
    exact hb
  -- Stability of the approximants and the diagonal property.
  have hbstab : ∀ θ m j, j ≤ m → b θ (m + 1) j = b θ m j := by
    intro θ m j hj
    rw [hbS, Function.update_of_ne (show j ≠ m + 1 by omega)]
  have hbdiag : ∀ θ m j, j ≤ m → b θ m j = b θ j j := by
    intro θ m
    induction m with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      rw [hj0]
    | succ m ih =>
      intro j hj
      show b θ (m + 1) j = b θ j j
      by_cases hjm : j = m + 1
      · rw [hjm]
      · have hj' : j ≤ m := by omega
        rw [hbstab θ m j hj', ih j hj']
  -- The convolution identity for the diagonal β θ j = b θ j j.
  have hconv : ∀ θ, 0 < θ → ∀ k, 1 ≤ k →
      (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * b θ (k - i) (k - i) *
        v θ i) = 0 := by
    intro θ hθ k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hval : b θ (m + 1) (m + 1) =
        - ∑ i ∈ Finset.range (m + 1), (Nat.choose (m + 1) (i + 1) : ℝ) *
          b θ (m + 1 - (i + 1)) (m + 1 - (i + 1)) * v θ (i + 1) := by
      have h1 : b θ (m + 1) (m + 1) =
          - ∑ i ∈ Finset.range (m + 1), (Nat.choose (m + 1) (i + 1) : ℝ) *
            b θ m (m + 1 - (i + 1)) * v θ (i + 1) := by
        rw [hbS θ m, Function.update_self]
      rw [h1]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hbdiag θ m (m + 1 - (i + 1)) (by omega)]
    rw [Finset.sum_range_succ']
    have hf0 : (Nat.choose (m + 1) 0 : ℝ) * b θ (m + 1 - 0) (m + 1 - 0) * v θ 0
        = b θ (m + 1) (m + 1) := by
      simp [hv0 θ]
    rw [hf0, hval, add_neg_cancel]
  -- Eval of the Appell polynomials as a finite sum.
  have hev : ∀ (s : Finset ℕ) (p : ℕ → Polynomial ℝ) (x : ℝ),
      (∑ i ∈ s, p i).eval x = ∑ i ∈ s, (p i).eval x := by
    intro s p x; exact Polynomial.eval_finsetSum s p x
  have hexpand : ∀ θ k (y : ℝ),
      (∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : ℝ) *
        b θ (k - i) (k - i)) * Polynomial.X ^ i).eval y
      = ∑ i ∈ Finset.range (k + 1), ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
        y ^ i := by
    intro θ k y
    rw [hev]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hfun : ∀ θ k, (fun ω => (∑ i ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
        Polynomial.X ^ i).eval (Y ω) * Real.exp (-θ * Y ω))
      = fun ω => ∑ i ∈ Finset.range (k + 1), ((Nat.choose k i : ℝ) *
        b θ (k - i) (k - i)) * ((Y ω) ^ i * Real.exp (-θ * Y ω)) := by
    intro θ k
    funext ω
    rw [hexpand, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨fun θ j => b θ j j,
    fun θ k => ∑ i ∈ Finset.range (k + 1),
      Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) * Polynomial.X ^ i,
    ?_, ?_, ?_, ?_⟩
  · -- β θ 0 = 1
    intro θ _
    show b θ 0 0 = 1
    rfl
  · -- The convolution clause.
    intro θ hθ k hk
    show (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * b θ (k - i) (k - i) *
      v θ i) = 0
    exact hconv θ hθ k hk
  · -- Q is given by the displayed formula.
    intro θ _ k
    rfl
  · -- The Appell family clauses for the tilted measure.
    intro θ hθ
    refine ⟨?_, ?_, ?_⟩
    · show (∑ i ∈ Finset.range (0 + 1), Polynomial.C ((Nat.choose 0 i : ℝ) *
        b θ (0 - i) (0 - i)) * Polynomial.X ^ i) = 1
      simp [Finset.sum_range_one, hb0]
    · intro k _
      show (∑ i ∈ Finset.range (k + 1 + 1), Polynomial.C ((Nat.choose (k + 1) i : ℝ) *
          b θ (k + 1 - i) (k + 1 - i)) * Polynomial.X ^ i).derivative
        = Polynomial.C (k + 1 : ℝ) * ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) * Polynomial.X ^ i
      rw [Polynomial.derivative_sum, Finset.sum_range_succ']
      have hd0 : Polynomial.derivative (Polynomial.C ((Nat.choose (k + 1) 0 : ℝ) *
          b θ (k + 1 - 0) (k + 1 - 0)) * Polynomial.X ^ 0) = 0 := by
        rw [Polynomial.derivative_C_mul_X_pow]
        simp
      rw [hd0, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.derivative_C_mul_X_pow]
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub, Nat.add_sub_cancel]
      have hchoose : (Nat.choose (k + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)
          = (k + 1 : ℝ) * (Nat.choose k i : ℝ) := by
        have h := Nat.add_one_mul_choose_eq k i
        exact_mod_cast h.symm
      have hsc : (Nat.choose (k + 1) (i + 1) : ℝ) * b θ (k - i) (k - i) *
            ((i + 1 : ℕ) : ℝ)
          = (k + 1 : ℝ) * ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) := by
        calc (Nat.choose (k + 1) (i + 1) : ℝ) * b θ (k - i) (k - i) *
              ((i + 1 : ℕ) : ℝ)
            = ((Nat.choose (k + 1) (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
              b θ (k - i) (k - i) := by
              ring
          _ = ((k + 1 : ℝ) * (Nat.choose k i : ℝ)) * b θ (k - i) (k - i) := by
              rw [hchoose]
          _ = (k + 1 : ℝ) * ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) := by ring
      rw [hsc, Polynomial.C_mul, mul_assoc]
    · intro k hk1 _
      show Integrable (fun ω => (∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
            Polynomial.X ^ i).eval (Y ω))
          ((ENNReal.ofReal (φ θ))⁻¹ •
            μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-θ * Y ω)))) ∧
        (∫ ω, (∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
            Polynomial.X ^ i).eval (Y ω)
          ∂((ENNReal.ofReal (φ θ))⁻¹ •
            μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-θ * Y ω))))) = 0
      have hd_ae : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-θ * Y ω))) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable (hexp_aesm θ).aemeasurable
      have hd_top : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (-θ * Y ω)) < ∞ :=
        Eventually.of_forall fun ω => ENNReal.ofReal_lt_top
      have hIntμ : Integrable (fun ω => (∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
          Polynomial.X ^ i).eval (Y ω) * Real.exp (-θ * Y ω)) μ := by
        rw [hfun θ k]
        exact integrable_finsetSum _ (fun i _ => (hw_int θ hθ i).const_mul _)
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (∫ ω, ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
            ((Y ω) ^ i * Real.exp (-θ * Y ω)) ∂μ)
          = φ θ * ((Nat.choose k i : ℝ) * b θ (k - i) (k - i) * v θ i) := by
        intro i _
        rw [integral_const_mul, ← hwe]
        by_cases hi : i = 0
        · subst hi
          rw [hw0, hv0]
          ring
        · rw [hvi θ i hi]
          have hφn := hφne θ hθ
          field_simp
      have hValμ : (∫ ω, (∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
          Polynomial.X ^ i).eval (Y ω) * Real.exp (-θ * Y ω) ∂μ) = 0 := by
        rw [hfun θ k, integral_finsetSum _ (fun i _ => (hw_int θ hθ i).const_mul _),
          Finset.sum_congr rfl hterm, ← Finset.mul_sum, hconv θ hθ k hk1, mul_zero]
      constructor
      · have hI1 : Integrable (fun ω => (∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
            Polynomial.X ^ i).eval (Y ω))
            (μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-θ * Y ω)))) := by
          rw [integrable_withDensity_iff_integrable_smul₀' hd_ae hd_top]
          apply Integrable.congr hIntμ
          filter_upwards with ω
          show (∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : ℝ) *
              b θ (k - i) (k - i)) * Polynomial.X ^ i).eval (Y ω) * Real.exp (-θ * Y ω)
            = (ENNReal.ofReal (Real.exp (-θ * Y ω))).toReal •
              (∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : ℝ) *
                b θ (k - i) (k - i)) * Polynomial.X ^ i).eval (Y ω)
          rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
        have h1 : ENNReal.ofReal (φ θ) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (hφpos θ hθ)).ne'
        have h2 : ENNReal.ofReal (φ θ) ≠ ∞ := ENNReal.ofReal_ne_top
        exact (integrable_inv_smul_measure h1 h2).mpr hI1
      · rw [integral_smul_measure]
        have hI2 : (∫ ω, (∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((Nat.choose k i : ℝ) * b θ (k - i) (k - i)) *
            Polynomial.X ^ i).eval (Y ω)
            ∂(μ.withDensity (fun ω => ENNReal.ofReal (Real.exp (-θ * Y ω))))) = 0 := by
          have hcong : (∫ ω, (ENNReal.ofReal (Real.exp (-θ * Y ω))).toReal •
              (∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : ℝ) *
                b θ (k - i) (k - i)) * Polynomial.X ^ i).eval (Y ω) ∂μ)
              = ∫ ω, (∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : ℝ) *
                b θ (k - i) (k - i)) * Polynomial.X ^ i).eval (Y ω) *
                Real.exp (-θ * Y ω) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            show (ENNReal.ofReal (Real.exp (-θ * Y ω))).toReal •
                (∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : ℝ) *
                  b θ (k - i) (k - i)) * Polynomial.X ^ i).eval (Y ω)
              = (∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : ℝ) *
                  b θ (k - i) (k - i)) * Polynomial.X ^ i).eval (Y ω) *
                Real.exp (-θ * Y ω)
            rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
          trans (∫ ω, (ENNReal.ofReal (Real.exp (-θ * Y ω))).toReal •
              (∑ i ∈ Finset.range (k + 1), Polynomial.C ((Nat.choose k i : ℝ) *
                b θ (k - i) (k - i)) * Polynomial.X ^ i).eval (Y ω) ∂μ)
          · exact integral_withDensity_eq_integral_toReal_smul₀ hd_ae hd_top _
          · rw [hcong]
            exact hValμ
        rw [hI2, smul_zero]
