-- Prove2me | solution 1 for LefebvreVariations.matrix_hoeffding_biased_signs_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:05:31.305452+00:00
-- url     : https://prove2.me/submissions/762bf72d-7d04-4cc4-836d-fdbe6c1b5472

import Mathlib

set_option autoImplicit false


open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
open scoped ENNReal

/-- The scalar case `N = 1` of `SpencerEight.fact_4_7` (matrix Hoeffding bound for biased signs): for real coefficients
`a_i` with `∑ a_i² ≤ σ²` and independent signs `ε_i` of means `y_i`, `P(|∑ (ε_i - y_i) a_i| ≥ t) ≤ 2 exp(-t²/(2σ²))`, and
`|∑ (ε_i - y_i) a_i| ≤ σ √(2 log 4)` with probability at least `1/2`. This is Hoeffding's inequality for bounded summands.
Source: W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963) (cited from memory). -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m N : ℕ} (hN : 1 ≤ N) (hN1 : N = 1) (A : Fin m → Matrix (Fin N) (Fin N) ℝ) (hA : ∀ i, (A i).IsSymm)
    {σ : ℝ} (hσ : 0 < σ)
    (hS : (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ) - ∑ i, A i ^ 2).PosSemidef)
    (ε : Fin m → Ω → ℝ) (hεm : ∀ i, Measurable (ε i)) (hεi : iIndepFun ε P)
    (hε : ∀ i ω, ε i ω = 1 ∨ ε i ω = -1) (y : Fin m → ℝ) (hy : ∀ i, ∫ ω, ε i ω ∂P = y i) :
    (∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ ‖∑ i, (ε i ω - y i) • A i‖} ≤
        ENNReal.ofReal (2 * N * Real.exp (-t ^ 2 / (2 * σ ^ 2)))) ∧
    (1 / 2 : ℝ≥0∞) ≤
      P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ Real.sqrt (2 * σ ^ 2 * Real.log (4 * N))} := by
  subst hN1
  have key : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ u : ℝ,
      p * Real.exp ((2 * (1 - p)) * u) + (1 - p) * Real.exp ((-2 * p) * u) ≤ Real.exp (u ^ 2 / 2) := by
    intro p hp0 hp1 u
    have hq0 : 0 ≤ 1 - p := by linarith
    set E : ℝ → ℝ := fun u => p * Real.exp ((2 * (1 - p)) * u) + (1 - p) * Real.exp ((-2 * p) * u) with hEdef
    set N : ℝ → ℝ := fun u => p * (Real.exp ((2 * (1 - p)) * u) * (2 * (1 - p))) + (1 - p) * (Real.exp ((-2 * p) * u) * (-2 * p)) with hNdef
    set N2 : ℝ → ℝ := fun u => p * (Real.exp ((2 * (1 - p)) * u) * (2 * (1 - p)) * (2 * (1 - p))) + (1 - p) * (Real.exp ((-2 * p) * u) * (-2 * p) * (-2 * p)) with hN2def
    set F : ℝ → ℝ := fun u => Real.log (E u) - u ^ 2 / 2 with hFdef
    set G : ℝ → ℝ := fun u => N u / E u - u with hGdef
    have hEpos : ∀ u, 0 < E u := by
      intro u
      rw [hEdef]
      simp only []
      rcases hp0.eq_or_lt with rfl | hp
      · simp
      · have h1 : 0 < p * Real.exp ((2 * (1 - p)) * u) := mul_pos hp (Real.exp_pos _)
        have h2 : 0 ≤ (1 - p) * Real.exp ((-2 * p) * u) := mul_nonneg hq0 (Real.exp_nonneg _)
        linarith
    have hexp1 : ∀ u, HasDerivAt (fun x => Real.exp ((2 * (1 - p)) * x)) (Real.exp ((2 * (1 - p)) * u) * (2 * (1 - p))) u := by
      intro u
      simpa using ((hasDerivAt_id u).const_mul (2 * (1 - p))).exp
    have hexp2 : ∀ u, HasDerivAt (fun x => Real.exp ((-2 * p) * x)) (Real.exp ((-2 * p) * u) * (-2 * p)) u := by
      intro u
      simpa using ((hasDerivAt_id u).const_mul (-2 * p)).exp
    have hE : ∀ u, HasDerivAt E (N u) u := by
      intro u
      rw [hEdef, hNdef]
      exact ((hexp1 u).const_mul p).add ((hexp2 u).const_mul (1 - p))
    have hN : ∀ u, HasDerivAt N (N2 u) u := by
      intro u
      rw [hNdef, hN2def]
      exact (((hexp1 u).mul_const _).const_mul p).add (((hexp2 u).mul_const _).const_mul (1 - p))
    have hG : ∀ u, HasDerivAt G ((N2 u * E u - N u * N u) / (E u) ^ 2 - 1) u := by
      intro u
      rw [hGdef]
      exact ((hN u).div (hE u) (hEpos u).ne').sub (hasDerivAt_id u)
    have hF : ∀ u, HasDerivAt F (G u) u := by
      intro u
      have hlog : HasDerivAt (fun x => Real.log (E x)) (N u / E u) u := (hE u).log (hEpos u).ne'
      have hpow : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      rw [hFdef, hGdef]
      exact hlog.sub hpow
    have hderivG : ∀ x, deriv G x ≤ 0 := by
      intro x
      rw [(hG x).deriv]
      have hE2 : (0 : ℝ) < (E x) ^ 2 := sq_pos_of_pos (hEpos x)
      have hid : N2 x * E x - N x * N x = 4 * (p * Real.exp ((2 * (1 - p)) * x)) * ((1 - p) * Real.exp ((-2 * p) * x)) := by
        rw [hEdef, hNdef, hN2def]
        simp only []
        ring
      have hle : N2 x * E x - N x * N x ≤ (E x) ^ 2 := by
        have hsq : (E x) ^ 2 = (p * Real.exp ((2 * (1 - p)) * x) - (1 - p) * Real.exp ((-2 * p) * x)) ^ 2 + 4 * (p * Real.exp ((2 * (1 - p)) * x)) * ((1 - p) * Real.exp ((-2 * p) * x)) := by
          rw [hEdef]
          simp only []
          ring
        rw [hid, hsq]
        linarith [sq_nonneg (p * Real.exp ((2 * (1 - p)) * x) - (1 - p) * Real.exp ((-2 * p) * x))]
      have hdiv : (N2 x * E x - N x * N x) / (E x) ^ 2 ≤ 1 := by
        rw [div_le_one hE2]
        exact hle
      linarith
    have hanti : AntitoneOn G Set.univ := by
      apply antitoneOn_of_deriv_nonpos convex_univ
      · intro x _
        exact (hG x).continuousAt.continuousWithinAt
      · intro x _
        exact (hG x).differentiableAt.differentiableWithinAt
      · intro x _
        exact hderivG x
    have hG0 : G 0 = 0 := by
      rw [hGdef, hNdef, hEdef]
      simp only []
      simp
      ring
    have hF0 : F 0 = 0 := by
      rw [hFdef]
      simp only []
      have hE0 : E 0 = 1 := by
        rw [hEdef]
        simp only []
        simp
      rw [hE0]
      simp
    have hFle : F u ≤ 0 := by
      have hderivF : ∀ x, deriv F x = G x := fun x => (hF x).deriv
      by_cases hu : 0 ≤ u
      · rcases hu.eq_or_lt with rfl | hu0
        · simp [hF0]
        · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope F hu0
            (fun x _ => (hF x).continuousAt.continuousWithinAt)
            (fun x _ => (hF x).differentiableAt.differentiableWithinAt)
          rw [hderivF c, hF0] at hc'
          have hcG : G c ≤ 0 := by
            have h := hanti (Set.mem_univ 0) (Set.mem_univ c) hc.1.le
            rwa [hG0] at h
          have hc'' : G c = F u / u := by simpa using hc'
          have hle : F u / u ≤ 0 := by rw [← hc'']; exact hcG
          have h2 := (div_le_iff₀ hu0).mp hle
          simpa using h2
      · have hu0 : u < 0 := not_le.mp hu
        obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope F hu0
          (fun x _ => (hF x).continuousAt.continuousWithinAt)
          (fun x _ => (hF x).differentiableAt.differentiableWithinAt)
        rw [hderivF c, hF0] at hc'
        have hcG : 0 ≤ G c := by
          have h := hanti (Set.mem_univ c) (Set.mem_univ 0) hc.2.le
          rwa [hG0] at h
        have hc'' : G c = (- F u) / (0 - u) := by simpa using hc'
        have hpos : (0 : ℝ) < 0 - u := by linarith
        have hle : 0 ≤ (- F u) / (0 - u) := by rw [← hc'']; exact hcG
        have h2 := (le_div_iff₀ hpos).mp hle
        linarith
    have hlog : Real.log (E u) ≤ u ^ 2 / 2 := by
      have hFeq : F u = Real.log (E u) - u ^ 2 / 2 := rfl
      linarith
    have hgoal : E u ≤ Real.exp (u ^ 2 / 2) := (Real.log_le_iff_le_exp (hEpos u)).mp hlog
    rw [hEdef] at hgoal
    simp only [] at hgoal
    exact hgoal
  set a : Fin m → ℝ := fun i => A i 0 0 with hadef
  set X : Fin m → Ω → ℝ := fun i ω => (ε i ω - y i) * a i with hXdef
  have hnorm1 : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, ‖M‖ = |M 0 0| := by
    intro M
    have hM : M = Matrix.diagonal (fun _ => M 0 0) := by
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      simp [Matrix.diagonal]
    rw [hM, Matrix.l2_opNorm_diagonal]
    simp [Pi.norm_def]
  have hnorm : ∀ ω, ‖∑ i, (ε i ω - y i) • A i‖ = |∑ i, X i ω| := by
    intro ω
    rw [hnorm1]
    congr 1
    simp [hXdef, hadef, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsuma : ∑ i, (a i) ^ 2 ≤ σ ^ 2 := by
    have h := hS.2 (Finsupp.single (0 : Fin 1) (1 : ℝ))
    simp [Finsupp.sum] at h
    have he : (∑ i, A i ^ 2) 0 0 = ∑ i, (A i 0 0) ^ 2 := by
      simp [pow_two, Matrix.sum_apply, Matrix.mul_apply]
    rw [he] at h
    exact h
  have hs_meas : ∀ i, MeasurableSet {ω | ε i ω = 1} := fun i => hεm i (measurableSet_singleton 1)
  have hreal_nn : ∀ s : Set Ω, 0 ≤ P.real s := fun s => ENNReal.toReal_nonneg
  have hp_le : ∀ i, P.real {ω | ε i ω = 1} ≤ 1 := by
    intro i
    have h : P {ω | ε i ω = 1} ≤ 1 := by
      have h2 : P {ω | ε i ω = 1} ≤ P Set.univ := measure_mono (Set.subset_univ _)
      simpa using h2
    rw [Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top h
  have hpq : ∀ i, P.real {ω | ε i ω = 1} + P.real {ω | ε i ω = 1}ᶜ = 1 := by
    intro i
    have h := measure_add_measure_compl (μ := P) (hs_meas i)
    rw [measure_univ] at h
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h2
    simpa [Measure.real, ENNReal.toReal_one] using h2
  have hεint : ∀ i, Integrable (ε i) P := by
    intro i
    refine Integrable.of_bound (hεm i).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rcases hε i ω with h | h <;> rw [h] <;> simp
  have hεabs : ∀ i ω, |ε i ω| = 1 := by
    intro i ω
    rcases hε i ω with h | h <;> simp [h]
  have hy_eq : ∀ i, y i = 2 * P.real {ω | ε i ω = 1} - 1 := by
    intro i
    have hsplit := integral_add_compl (hs_meas i) (hεint i)
    have h1 : ∫ ω in {ω | ε i ω = 1}, ε i ω ∂P = P.real {ω | ε i ω = 1} := by
      rw [setIntegral_congr_fun (hs_meas i) (g := fun _ => (1 : ℝ)) (fun ω hω => hω)]
      rw [setIntegral_const]
      simp
    have h2 : ∫ ω in {ω | ε i ω = 1}ᶜ, ε i ω ∂P = - P.real {ω | ε i ω = 1}ᶜ := by
      have hEq : Set.EqOn (ε i) (fun _ => (-1 : ℝ)) {ω | ε i ω = 1}ᶜ := by
        intro ω hω
        have hne : ε i ω ≠ 1 := hω
        rcases hε i ω with h | h
        · exact absurd h hne
        · exact h
      rw [setIntegral_congr_fun (hs_meas i).compl hEq]
      rw [setIntegral_const]
      simp
    have hpi := hpq i
    rw [← hy i, ← hsplit, h1, h2]
    linarith
  have hy_abs : ∀ i, |y i| ≤ 1 := by
    intro i
    rw [hy_eq i, abs_le]
    have h1 := hp_le i
    have h2 := hreal_nn {ω | ε i ω = 1}
    constructor <;> linarith
  have hXm : ∀ i, Measurable (X i) := fun i => ((hεm i).sub_const _).mul_const _
  have hXindep : iIndepFun X P := by
    have h := hεi.comp (fun i ω => (ω - y i) * a i) (fun i => (measurable_id.sub_const _).mul_const _)
    exact h
  have hXbound : ∀ i ω, |X i ω| ≤ 2 * |a i| := by
    intro i ω
    have h1 : |ε i ω - y i| ≤ 2 := by
      calc |ε i ω - y i| = |ε i ω + (- y i)| := by rw [sub_eq_add_neg]
        _ ≤ |ε i ω| + |- y i| := abs_add_le _ _
        _ = |ε i ω| + |y i| := by rw [abs_neg]
        _ ≤ 1 + 1 := by rw [hεabs i ω]; linarith [hy_abs i]
        _ = 2 := by norm_num
    show |(ε i ω - y i) * a i| ≤ 2 * |a i|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hmgf_eq : ∀ i t, mgf (X i) P t =
      P.real {ω | ε i ω = 1} * Real.exp (t * ((1 - y i) * a i)) +
      P.real {ω | ε i ω = 1}ᶜ * Real.exp (t * ((-1 - y i) * a i)) := by
    intro i t
    have hint : Integrable (fun ω => Real.exp (t * X i ω)) P := by
      refine Integrable.of_bound ?_ (Real.exp (2 * |t| * |a i|)) ?_
      · exact (Real.continuous_exp.measurable.comp (((hεm i).sub_const _).mul_const _ |>.const_mul t)).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        calc t * X i ω ≤ |t * X i ω| := le_abs_self _
          _ = |t| * |X i ω| := abs_mul _ _
          _ ≤ |t| * (2 * |a i|) := mul_le_mul_of_nonneg_left (hXbound i ω) (abs_nonneg t)
          _ = 2 * |t| * |a i| := by ring
    have hsplit := integral_add_compl (hs_meas i) hint
    have h1 : ∫ ω in {ω | ε i ω = 1}, Real.exp (t * X i ω) ∂P =
        P.real {ω | ε i ω = 1} * Real.exp (t * ((1 - y i) * a i)) := by
      calc ∫ ω in {ω | ε i ω = 1}, Real.exp (t * X i ω) ∂P
          = ∫ ω in {ω | ε i ω = 1}, Real.exp (t * ((1 - y i) * a i)) ∂P := by
            apply setIntegral_congr_fun (hs_meas i)
            intro ω hω
            have hω' : ε i ω = 1 := hω
            show Real.exp (t * X i ω) = Real.exp (t * ((1 - y i) * a i))
            congr 2
            show (ε i ω - y i) * a i = (1 - y i) * a i
            rw [hω']
        _ = P.real {ω | ε i ω = 1} * Real.exp (t * ((1 - y i) * a i)) := by
            rw [setIntegral_const]; simp [smul_eq_mul]
    have h2 : ∫ ω in {ω | ε i ω = 1}ᶜ, Real.exp (t * X i ω) ∂P =
        P.real {ω | ε i ω = 1}ᶜ * Real.exp (t * ((-1 - y i) * a i)) := by
      calc ∫ ω in {ω | ε i ω = 1}ᶜ, Real.exp (t * X i ω) ∂P
          = ∫ ω in {ω | ε i ω = 1}ᶜ, Real.exp (t * ((-1 - y i) * a i)) ∂P := by
            apply setIntegral_congr_fun (hs_meas i).compl
            intro ω hω
            have hne : ε i ω ≠ 1 := hω
            have hω' : ε i ω = -1 := by
              rcases hε i ω with h | h
              · exact absurd h hne
              · exact h
            show Real.exp (t * X i ω) = Real.exp (t * ((-1 - y i) * a i))
            congr 2
            show (ε i ω - y i) * a i = (-1 - y i) * a i
            rw [hω']
        _ = P.real {ω | ε i ω = 1}ᶜ * Real.exp (t * ((-1 - y i) * a i)) := by
            rw [setIntegral_const]; simp [smul_eq_mul]
    show (∫ ω, Real.exp (t * X i ω) ∂P) = _
    rw [← hsplit, h1, h2]
  have hmgf_le : ∀ i t, mgf (X i) P t ≤ Real.exp ((a i) ^ 2 * t ^ 2 / 2) := by
    intro i t
    rw [hmgf_eq i t]
    have hnn := hreal_nn {ω | ε i ω = 1}
    have hp1i := hp_le i
    have hqc : P.real {ω | ε i ω = 1}ᶜ = 1 - P.real {ω | ε i ω = 1} := by
      have hpi := hpq i
      linarith
    rw [hqc]
    have e1 : t * ((1 - y i) * a i) = (2 * (1 - P.real {ω | ε i ω = 1})) * (t * a i) := by
      rw [hy_eq i]; ring
    have e2 : t * ((-1 - y i) * a i) = (-2 * P.real {ω | ε i ω = 1}) * (t * a i) := by
      rw [hy_eq i]; ring
    rw [e1, e2]
    have hk := key (P.real {ω | ε i ω = 1}) hnn hp1i (t * a i)
    have e3 : (t * a i) ^ 2 / 2 = (a i) ^ 2 * t ^ 2 / 2 := by ring
    rw [e3] at hk
    exact hk
  have hmgf_nn : ∀ i t, 0 ≤ mgf (X i) P t := by
    intro i t
    show 0 ≤ ∫ ω, Real.exp (t * X i ω) ∂P
    exact integral_nonneg fun ω => Real.exp_nonneg _
  set S : Ω → ℝ := ∑ i, X i with hSdef
  have hSw : ∀ ω, S ω = ∑ i, X i ω := fun ω => by simp [hSdef, Finset.sum_apply]
  have hSm : Measurable S := by
    have hSeq : S = fun ω => ∑ i, X i ω := funext hSw
    rw [hSeq]
    exact Finset.measurable_sum Finset.univ (fun i _ => hXm i)
  have hbound : ∀ ω, |S ω| ≤ ∑ i, 2 * |a i| := by
    intro ω
    rw [hSw ω]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => hXbound i ω)
  set cσ : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩ with hcσdef
  have hcσ : (cσ : ℝ) = σ ^ 2 := rfl
  have hsubG : HasSubgaussianMGF S cσ P := by
    refine ⟨?_, ?_⟩
    · intro t
      refine Integrable.of_bound ?_ (Real.exp (|t| * ∑ i, 2 * |a i|)) ?_
      · exact (Real.continuous_exp.measurable.comp (hSm.const_mul t)).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        calc t * S ω ≤ |t * S ω| := le_abs_self _
          _ = |t| * |S ω| := abs_mul _ _
          _ ≤ |t| * ∑ i, 2 * |a i| := mul_le_mul_of_nonneg_left (hbound ω) (abs_nonneg t)
    · intro t
      have hmgfS : mgf S P t = ∏ i ∈ Finset.univ, mgf (X i) P t := by
        rw [hSdef]
        exact iIndepFun.mgf_sum hXindep hXm Finset.univ
      rw [hmgfS]
      calc ∏ i ∈ Finset.univ, mgf (X i) P t
          ≤ ∏ i ∈ Finset.univ, Real.exp ((a i) ^ 2 * t ^ 2 / 2) :=
            Finset.prod_le_prod (fun i _ => hmgf_nn i t) (fun i _ => hmgf_le i t)
        _ = Real.exp ((∑ i, (a i) ^ 2) * (t ^ 2 / 2)) := by
            rw [← Real.exp_sum]
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ ≤ Real.exp (σ ^ 2 * (t ^ 2 / 2)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right hsuma (by positivity)
        _ = Real.exp ((cσ : ℝ) * t ^ 2 / 2) := by
            rw [hcσ]
            congr 1
            ring
  have hreal : ∀ t, 0 ≤ t → P.real {ω | t ≤ S ω} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
    intro t ht
    have h := hsubG.measure_ge_le ht
    rw [hcσ] at h
    exact h
  have hreal_neg : ∀ t, 0 ≤ t → P.real {ω | t ≤ -S ω} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
    intro t ht
    have h := hsubG.neg.measure_ge_le ht
    rw [hcσ] at h
    exact h
  have hconj1 : ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ ‖∑ i, (ε i ω - y i) • A i‖} ≤
        ENNReal.ofReal (2 * (1 : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
    intro t ht
    have hset : {ω | t ≤ ‖∑ i, (ε i ω - y i) • A i‖} = {ω | t ≤ S ω} ∪ {ω | t ≤ -S ω} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union]
      rw [hnorm ω, hSw ω, le_abs']
      constructor
      · rintro (h | h)
        · right; linarith
        · left; exact h
      · rintro (h | h)
        · right; linarith
        · left; linarith
    have hb1 : P {ω | t ≤ S ω} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hreal t ht)
    have hb2 : P {ω | t ≤ -S ω} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hreal_neg t ht)
    rw [hset]
    calc P ({ω | t ≤ S ω} ∪ {ω | t ≤ -S ω})
        ≤ P {ω | t ≤ S ω} + P {ω | t ≤ -S ω} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ ^ 2))) + ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * σ ^ 2))) :=
          add_le_add hb1 hb2
      _ = ENNReal.ofReal (2 * (1 : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2))) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
          congr 1
          ring
  refine ⟨?_, ?_⟩
  · intro t ht
    simpa using hconj1 t ht
  · set t0 : ℝ := Real.sqrt (2 * σ ^ 2 * Real.log (4 * ((1 : ℕ) : ℝ))) with ht0def
    have ht0nn : 0 ≤ t0 := Real.sqrt_nonneg _
    have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have ht0sq : t0 ^ 2 = 2 * σ ^ 2 * Real.log 4 := by
      rw [ht0def]
      simp only [Nat.cast_one, mul_one]
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg σ)) hlog4)]
    have hexp : Real.exp (-t0 ^ 2 / (2 * σ ^ 2)) = 1 / 4 := by
      rw [ht0sq]
      have hσne : σ ≠ 0 := ne_of_gt hσ
      have harg : -(2 * σ ^ 2 * Real.log 4) / (2 * σ ^ 2) = -Real.log 4 := by
        field_simp
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
    have hs0eq : {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0} = {ω | |S ω| ≤ t0} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [hnorm ω, hSw ω]
    have hmeas : MeasurableSet {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0} := by
      rw [hs0eq]
      exact (measurable_abs.comp hSm) measurableSet_Iic
    have hcompl_le : P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0}ᶜ ≤ 1 / 2 := by
      have hsub : {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0}ᶜ ⊆ {ω | t0 ≤ ‖∑ i, (ε i ω - y i) • A i‖} := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω ⊢
        exact hω.le
      calc P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0}ᶜ
          ≤ P {ω | t0 ≤ ‖∑ i, (ε i ω - y i) • A i‖} := measure_mono hsub
        _ ≤ ENNReal.ofReal (2 * (1 : ℝ) * Real.exp (-t0 ^ 2 / (2 * σ ^ 2))) := hconj1 t0 ht0nn
        _ = 1 / 2 := by
            rw [hexp]
            have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
              rw [ENNReal.ofReal_div_of_pos (by norm_num)]
              simp
            rw [show (2 : ℝ) * (1 : ℝ) * (1 / 4) = 1 / 2 by norm_num, h12]
    have hsum1 : P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0} + P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0}ᶜ = 1 := by
      have h := measure_add_measure_compl (μ := P) hmeas
      simpa using h
    by_contra hlt
    push_neg at hlt
    have hle1 : P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0} + P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0}ᶜ
        ≤ P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0} + 1 / 2 :=
      add_le_add le_rfl hcompl_le
    have hlt2 : P {ω | ‖∑ i, (ε i ω - y i) • A i‖ ≤ t0} + (1 / 2 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) :=
      (ENNReal.add_lt_add_iff_right (by simp)).mpr hlt
    have h12 : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
      rw [one_div]
      exact ENNReal.inv_two_add_inv_two
    rw [hsum1] at hle1
    have hcontra : (1 : ℝ≥0∞) < 1 := by
      have h := lt_of_le_of_lt hle1 hlt2
      rwa [h12] at h
    exact lt_irrefl _ hcontra

