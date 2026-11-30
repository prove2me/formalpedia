-- Prove2me | solution 1 for ChenOutlierPricing.General.lemma_EC4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T07:25:48.935771+00:00
-- url     : https://prove2.me/submissions/6a953cf8-3233-4f13-8591-7cb18a9b7cf7

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators

private lemma bernstein_exp_le {a u : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hu : |u| ≤ a) :
    Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - a)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rcases le_total u 0 with hu0 | hu0
  · let f : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 - Real.exp x
    have hf0 : f 0 = 0 := by dsimp [f]; norm_num
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 + x - Real.exp x) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa [sq, two_mul] using (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
        simpa [show 2 * x / 2 = x by ring] using hp2.div_const 2
      exact (h1.fun_add h2).fun_sub (Real.hasDerivAt_exp x)
    have hf_anti : AntitoneOn f (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
        fun x _ => by
          rw [(hf_deriv x).deriv]
          exact sub_nonpos.mpr (by linarith [Real.add_one_le_exp x])
    have hfu : 0 ≤ f u := by
      rw [← hf0]
      exact hf_anti (Set.mem_Iic.mpr hu0) (Set.mem_Iic.mpr le_rfl) hu0
    have hexp_le : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      dsimp [f] at hfu; linarith
    have hquad : u ^ 2 / 2 ≤ u ^ 2 / (2 * (1 - a)) := by
      refine div_le_div_of_nonneg_left (sq_nonneg u) (mul_pos (by norm_num) h1a) ?_
      linarith
    linarith
  · have hua : u ≤ a := (le_abs_self u).trans hu
    have h1u : 0 < 1 - u := by linarith
    let h : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 - (1 - x) * Real.exp x
    have hh0 : h 0 = 0 := by dsimp [h]; norm_num
    have hh_deriv : ∀ x : ℝ, HasDerivAt h (x * (Real.exp x - 1)) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (-x) x := by
        have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa [sq, two_mul] using (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
        have hp : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          simpa [show 2 * x / 2 = x by ring] using hp2.div_const 2
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hp
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.exp t)
          (-1 * Real.exp x + (1 - x) * Real.exp x) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_mul (Real.hasDerivAt_exp x)
      simpa [show -x - (-Real.exp x + (1 - x) * Real.exp x) = x * (Real.exp x - 1) by ring] using
        h1.fun_sub h2
    have hh_mono : MonotoneOn h (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx => by
          have hx0 : 0 ≤ x := interior_subset hx
          rw [(hh_deriv x).deriv]
          exact mul_nonneg hx0 (sub_nonneg.mpr (Real.one_le_exp hx0))
    have hhu : 0 ≤ h u := by
      rw [← hh0]
      exact hh_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0) hu0
    have hprod : (1 - u) * Real.exp u ≤ 1 - u ^ 2 / 2 := by
      dsimp [h] at hhu; linarith
    have hdiv : Real.exp u ≤ (1 - u ^ 2 / 2) / (1 - u) :=
      (le_div_iff₀ h1u).mpr (by rwa [mul_comm])
    have hid : (1 - u ^ 2 / 2) / (1 - u) = 1 + u + u ^ 2 / (2 * (1 - u)) := by
      field_simp [h1u.ne']
      ring
    rw [hid] at hdiv
    have hquad : u ^ 2 / (2 * (1 - u)) ≤ u ^ 2 / (2 * (1 - a)) := by
      refine div_le_div_of_nonneg_left (sq_nonneg u) (mul_pos (by norm_num) h1a) ?_
      linarith
    linarith

theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (w : ℕ → Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (hadapt : ∀ j, 1 ≤ j → Measurable[ℱ j] (w j))
    (hmean : ∀ j, 1 ≤ j → μ[w j | ℱ (j-1)] =ᵐ[μ] 0)
    (hbounded : ∀ j, 1 ≤ j → ∀ᵐ ω ∂μ, |w j ω| ≤ c)
    (ε y : ℝ) (hε : 0 < ε) (hy : 0 < y) :
    μ.real {ω | ∃ n : ℕ, 1 ≤ n ∧
      ε ≤ ∑ j ∈ Finset.Icc 1 n, w j ω ∧
      (∑ j ∈ Finset.Icc 1 n, μ[fun ω' => (w j ω')^2 | ℱ (j-1)] ω) ≤ y} ≤
      Real.exp (-ε^2 / (2*(y+c*ε))) := by
  let lam : ℝ := ε / (y + c * ε)
  have hden : 0 < y + c * ε := by positivity
  have hlam : 0 < lam := div_pos hε hden
  let a : ℝ := lam * c
  have ha0 : 0 < a := mul_pos hlam hc
  have ha1 : a < 1 := by
    dsimp [a, lam]
    rw [div_mul_eq_mul_div, div_lt_one hden]
    linarith
  let ψ : ℝ := lam ^ 2 / (2 * (1 - a))
  have hψ : 0 < ψ := div_pos (sq_pos_of_pos hlam) (mul_pos (by norm_num) (sub_pos.mpr ha1))
  have hid_exp : lam * ε - ψ * y = ε ^ 2 / (2 * (y + c * ε)) := by
    have h1a : 1 - a = y / (y + c * ε) := by
      dsimp [a, lam]
      field_simp [hden.ne']
      ring
    dsimp [ψ]
    rw [h1a]
    dsimp [lam]
    field_simp [hden.ne', hy.ne']
    ring
  let v : ℕ → Ω → ℝ := fun j => μ[fun ω' => (w j ω') ^ 2 | ℱ (j - 1)]
  let S : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ Finset.Icc 1 n, w j ω
  let V : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ Finset.Icc 1 n, v j ω
  let M : ℕ → Ω → ℝ := fun n ω => Real.exp (lam * S n ω - ψ * V n ω)
  have hw_smeas : ∀ j, 1 ≤ j → StronglyMeasurable[ℱ j] (w j) := fun j hj =>
    (hadapt j hj).stronglyMeasurable
  have hw_int : ∀ j, 1 ≤ j → Integrable (w j) μ := fun j hj =>
    Integrable.of_mem_Icc (-c) c (((hw_smeas j hj).mono (ℱ.le j)).aemeasurable)
      ((hbounded j hj).mono fun ω hω => abs_le.mp hω)
  have hw2_int : ∀ j, 1 ≤ j → Integrable (fun ω => (w j ω) ^ 2) μ := fun j hj => by
    refine Integrable.of_bound ((((hw_smeas j hj).pow 2).mono (ℱ.le j)).aestronglyMeasurable)
      (c ^ 2) ?_
    filter_upwards [hbounded j hj] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : |w j ω| ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
    simpa [sq_abs] using this
  have hexp_int : ∀ j, 1 ≤ j → Integrable (fun ω => Real.exp (lam * w j ω)) μ := fun j hj => by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul (hw_smeas j hj))).mono
        (ℱ.le j)).aestronglyMeasurable (Real.exp (lam * c)) ?_
    filter_upwards [hbounded j hj] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam.le)
  have hv_nonneg : ∀ j, 1 ≤ j → 0 ≤ᵐ[μ] v j := fun j _ =>
    condExp_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg (w j ω))
  have hS_smeas : ∀ n, StronglyMeasurable[ℱ n] (S n) := fun n => by
    change StronglyMeasurable[ℱ n] (fun ω => ∑ j ∈ Finset.Icc 1 n, w j ω)
    exact Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 n) fun j hj =>
      (hw_smeas j (Finset.mem_Icc.mp hj).1).mono (ℱ.mono (Finset.mem_Icc.mp hj).2)
  have hV_smeas : ∀ n, StronglyMeasurable[ℱ n] (V n) := fun n => by
    change StronglyMeasurable[ℱ n] (fun ω => ∑ j ∈ Finset.Icc 1 n, v j ω)
    exact Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 n) fun j hj =>
      stronglyMeasurable_condExp.mono (ℱ.mono (le_trans (Nat.sub_le j 1) (Finset.mem_Icc.mp hj).2))
  have hM_smeas : ∀ n, StronglyMeasurable[ℱ n] (M n) := fun n =>
    Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_const.mul (hS_smeas n)).sub (stronglyMeasurable_const.mul (hV_smeas n)))
  have hstep_lint : ∀ n, ∀ A : Set Ω, MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂μ ≤ ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂μ := by
    intro n A hA
    have hn1 : 1 ≤ n + 1 := by omega
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    have hM_succ : ∀ ω, M (n + 1) ω = M n ω * Real.exp (-ψ * v (n + 1) ω) *
        Real.exp (lam * w (n + 1) ω) := fun ω => by
      have hS_eq : S (n + 1) ω = w (n + 1) ω + S n ω := by
        dsimp [S]; rw [hIcc, Finset.sum_insert hnot]
      have hV_eq : V (n + 1) ω = v (n + 1) ω + V n ω := by
        dsimp [V]; rw [hIcc, Finset.sum_insert hnot]
      dsimp [M]
      rw [hS_eq, hV_eq, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hv_smeas : StronglyMeasurable[ℱ n] (v (n + 1)) := by
      simpa [v, Nat.add_sub_cancel] using
        (stronglyMeasurable_condExp : StronglyMeasurable[ℱ ((n + 1) - 1)] (v (n + 1)))
    have hstep_K : ∀ K : ℕ,
        let B : Set Ω := A ∩ {ω | M n ω ≤ K ∧ 0 ≤ v (n + 1) ω}
        ∫⁻ ω in B, ENNReal.ofReal (M (n + 1) ω) ∂μ ≤
          ∫⁻ ω in B, ENNReal.ofReal (M n ω) ∂μ := fun K => by
      intro B
      have hB_F : MeasurableSet[ℱ n] B :=
        hA.inter ((measurableSet_le (hM_smeas n).measurable measurable_const).inter
          (measurableSet_le measurable_const hv_smeas.measurable))
      have hB_mΩ : MeasurableSet B := ℱ.le n B hB_F
      let W : Ω → ℝ := B.indicator (fun ω => M n ω * Real.exp (-ψ * v (n + 1) ω))
      have hW_smeas : StronglyMeasurable[ℱ n] W :=
        ((hM_smeas n).mul (Real.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_const.mul hv_smeas))).indicator hB_F
      have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω => by
        by_cases hω : ω ∈ B
        · simp only [W, Set.indicator_of_mem hω]
          exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        · simp [W, Set.indicator_of_notMem hω]
      have hW_bound : ∀ ω, ‖W ω‖ ≤ K := fun ω => by
        by_cases hω : ω ∈ B
        · simp only [W, Set.indicator_of_mem hω, Real.norm_eq_abs]
          rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
          have hexp_le1 : Real.exp (-ψ * v (n + 1) ω) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hψ.le) hω.2.2)
          exact (mul_le_of_le_one_right (Real.exp_pos _).le hexp_le1).trans hω.2.1
        · simp only [W, Set.indicator_of_notMem hω, norm_zero]
          exact Nat.cast_nonneg K
      have hW_int : Integrable W μ :=
        Integrable.of_bound (hW_smeas.mono (ℱ.le n)).aestronglyMeasurable (K : ℝ)
          (Filter.Eventually.of_forall hW_bound)
      have hWw_int : Integrable (fun ω => W ω * w (n + 1) ω) μ :=
        (hw_int (n + 1) hn1).bdd_mul (hW_smeas.mono (ℱ.le n)).aestronglyMeasurable
          (Filter.Eventually.of_forall hW_bound)
      have hWw2_int : Integrable (fun ω => W ω * (w (n + 1) ω) ^ 2) μ :=
        (hw2_int (n + 1) hn1).bdd_mul (hW_smeas.mono (ℱ.le n)).aestronglyMeasurable
          (Filter.Eventually.of_forall hW_bound)
      have hWexp_int : Integrable (fun ω => W ω * Real.exp (lam * w (n + 1) ω)) μ :=
        (hexp_int (n + 1) hn1).bdd_mul (hW_smeas.mono (ℱ.le n)).aestronglyMeasurable
          (Filter.Eventually.of_forall hW_bound)
      have hWv_int : Integrable (fun ω => W ω * v (n + 1) ω) μ := by
        have hce := condExp_mul_of_stronglyMeasurable_left hW_smeas hWw2_int (hw2_int (n + 1) hn1)
        exact integrable_condExp.congr (by
          filter_upwards [hce] with ω hω
          simpa [v, Nat.add_sub_cancel, Pi.mul_apply] using hω)
      have hint_Ww0 : ∫ ω, W ω * w (n + 1) ω ∂μ = 0 := by
        have hce := condExp_mul_of_stronglyMeasurable_left hW_smeas hWw_int (hw_int (n + 1) hn1)
        have hmart_n : μ[w (n + 1) | ℱ n] =ᵐ[μ] 0 := by
          simpa [Nat.add_sub_cancel] using hmean (n + 1) hn1
        calc ∫ ω, W ω * w (n + 1) ω ∂μ
            = ∫ ω, (μ[fun ω => W ω * w (n + 1) ω | ℱ n]) ω ∂μ := (integral_condExp (ℱ.le n)).symm
          _ = ∫ ω, W ω * (μ[w (n + 1) | ℱ n]) ω ∂μ := integral_congr_ae hce
          _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae (by
              filter_upwards [hmart_n] with ω hω; rw [hω, Pi.zero_apply, mul_zero])
          _ = 0 := by simp
      have hint_Ww2 : ∫ ω, W ω * (w (n + 1) ω) ^ 2 ∂μ = ∫ ω, W ω * v (n + 1) ω ∂μ := by
        have hce0 := condExp_mul_of_stronglyMeasurable_left hW_smeas hWw2_int (hw2_int (n + 1) hn1)
        have hpi : (W * fun ω => (w (n + 1) ω) ^ 2) = fun ω => W ω * (w (n + 1) ω) ^ 2 := rfl
        rw [hpi] at hce0
        have hce : μ[fun ω => W ω * (w (n + 1) ω) ^ 2 | ℱ n] =ᵐ[μ] fun ω => W ω * v (n + 1) ω := by
          filter_upwards [hce0] with ω hω
          simpa [v, Nat.add_sub_cancel, Pi.mul_apply] using hω
        calc ∫ ω, W ω * (w (n + 1) ω) ^ 2 ∂μ
            = ∫ ω, (μ[fun ω => W ω * (w (n + 1) ω) ^ 2 | ℱ n]) ω ∂μ :=
                (integral_condExp (ℱ.le n)).symm
          _ = ∫ ω, W ω * v (n + 1) ω ∂μ := integral_congr_ae hce
      have hBMn1_eq : B.indicator (M (n + 1)) = fun ω => W ω * Real.exp (lam * w (n + 1) ω) := by
        ext ω
        by_cases hω : ω ∈ B
        · simp [W, Set.indicator_of_mem hω, hM_succ]
        · simp [W, Set.indicator_of_notMem hω]
      have hpoint1 : (fun ω => W ω * Real.exp (lam * w (n + 1) ω)) ≤ᵐ[μ]
          fun ω => (W ω + lam * (W ω * w (n + 1) ω)) + ψ * (W ω * (w (n + 1) ω) ^ 2) := by
        filter_upwards [hbounded (n + 1) hn1] with ω hω
        have hlu : |lam * w (n + 1) ω| ≤ a := by
          rw [abs_mul, abs_of_pos hlam]
          exact mul_le_mul_of_nonneg_left hω hlam.le
        have hb := bernstein_exp_le ha0 ha1 hlu
        have hquad : (lam * w (n + 1) ω) ^ 2 / (2 * (1 - a)) = ψ * (w (n + 1) ω) ^ 2 := by
          dsimp [ψ]; ring
        rw [hquad] at hb
        have hmul := mul_le_mul_of_nonneg_left hb (hW_nonneg ω)
        linarith
      have hpoint2 : (fun ω => W ω + ψ * (W ω * v (n + 1) ω)) ≤ᵐ[μ] B.indicator (M n) :=
        Filter.Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ B
          · simp only [W, Set.indicator_of_mem hω]
            have hadd : 1 + ψ * v (n + 1) ω ≤ Real.exp (ψ * v (n + 1) ω) := by
              linarith [Real.add_one_le_exp (ψ * v (n + 1) ω)]
            have hmul := mul_le_mul_of_nonneg_left hadd
              (mul_nonneg (Real.exp_pos (lam * S n ω - ψ * V n ω)).le
                (Real.exp_pos (-ψ * v (n + 1) ω)).le)
            calc M n ω * Real.exp (-ψ * v (n + 1) ω) + ψ * (M n ω * Real.exp (-ψ * v (n + 1) ω) * v (n + 1) ω)
                = M n ω * Real.exp (-ψ * v (n + 1) ω) * (1 + ψ * v (n + 1) ω) := by ring
              _ ≤ M n ω * Real.exp (-ψ * v (n + 1) ω) * Real.exp (ψ * v (n + 1) ω) := hmul
              _ = M n ω := by
                  rw [mul_assoc, ← Real.exp_add]
                  have hz : -ψ * v (n + 1) ω + ψ * v (n + 1) ω = 0 := by ring
                  rw [hz, Real.exp_zero, mul_one]
          · simp [W, Set.indicator_of_notMem hω]
      have hBMn_int : Integrable (B.indicator (M n)) μ := by
        refine Integrable.of_bound (((hM_smeas n).indicator hB_F).mono (ℱ.le n)).aestronglyMeasurable
          (K : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hω.2.1
        · rw [Set.indicator_of_notMem hω, norm_zero]; exact Nat.cast_nonneg K
      have hint_ineq : ∫ ω, B.indicator (M (n + 1)) ω ∂μ ≤ ∫ ω, B.indicator (M n) ω ∂μ := by
        rw [hBMn1_eq]
        calc ∫ ω, W ω * Real.exp (lam * w (n + 1) ω) ∂μ
            ≤ ∫ ω, ((W ω + lam * (W ω * w (n + 1) ω)) + ψ * (W ω * (w (n + 1) ω) ^ 2)) ∂μ :=
                integral_mono_ae hWexp_int ((hW_int.add (hWw_int.const_mul lam)).add (hWw2_int.const_mul ψ)) hpoint1
          _ = ∫ ω, (W ω + lam * (W ω * w (n + 1) ω)) ∂μ +
                ∫ ω, ψ * (W ω * (w (n + 1) ω) ^ 2) ∂μ :=
                integral_add (hW_int.add (hWw_int.const_mul lam)) (hWw2_int.const_mul ψ)
          _ = (∫ ω, W ω ∂μ + lam * ∫ ω, W ω * w (n + 1) ω ∂μ) +
                ψ * ∫ ω, W ω * (w (n + 1) ω) ^ 2 ∂μ := by
                rw [integral_add hW_int (hWw_int.const_mul lam), integral_const_mul, integral_const_mul]
          _ = ∫ ω, W ω ∂μ + ψ * ∫ ω, W ω * v (n + 1) ω ∂μ := by
                rw [hint_Ww0, mul_zero, add_zero, hint_Ww2]
          _ = ∫ ω, (W ω + ψ * (W ω * v (n + 1) ω)) ∂μ := by
                rw [← integral_const_mul, ← integral_add hW_int (hWv_int.const_mul ψ)]
          _ ≤ ∫ ω, B.indicator (M n) ω ∂μ :=
                integral_mono_ae (hW_int.add (hWv_int.const_mul ψ)) hBMn_int hpoint2
      have hlint1 : ∫⁻ ω in B, ENNReal.ofReal (M (n + 1) ω) ∂μ =
          ENNReal.ofReal (∫ ω, B.indicator (M (n + 1)) ω ∂μ) := by
        rw [← lintegral_indicator hB_mΩ]
        have hcongr : (fun ω => B.indicator (fun ω => ENNReal.ofReal (M (n + 1) ω)) ω) =
            fun ω => ENNReal.ofReal (B.indicator (M (n + 1)) ω) := by
          ext ω
          by_cases hω : ω ∈ B
          · simp [Set.indicator_of_mem hω]
          · simp [Set.indicator_of_notMem hω]
        rw [hcongr]
        refine (ofReal_integral_eq_lintegral_ofReal (hBMn1_eq ▸ hWexp_int)
          (Filter.Eventually.of_forall fun ω => ?_)).symm
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω]; exact (Real.exp_pos _).le
        · rw [Set.indicator_of_notMem hω]; exact le_rfl
      have hlint2 : ∫⁻ ω in B, ENNReal.ofReal (M n ω) ∂μ =
          ENNReal.ofReal (∫ ω, B.indicator (M n) ω ∂μ) := by
        rw [← lintegral_indicator hB_mΩ]
        have hcongr : (fun ω => B.indicator (fun ω => ENNReal.ofReal (M n ω)) ω) =
            fun ω => ENNReal.ofReal (B.indicator (M n) ω) := by
          ext ω
          by_cases hω : ω ∈ B
          · simp [Set.indicator_of_mem hω]
          · simp [Set.indicator_of_notMem hω]
        rw [hcongr]
        refine (ofReal_integral_eq_lintegral_ofReal hBMn_int
          (Filter.Eventually.of_forall fun ω => ?_)).symm
        by_cases hω : ω ∈ B
        · rw [Set.indicator_of_mem hω]; exact (Real.exp_pos _).le
        · rw [Set.indicator_of_notMem hω]; exact le_rfl
      rw [hlint1, hlint2]
      exact ENNReal.ofReal_le_ofReal hint_ineq
    let A0 : Set Ω := A ∩ {ω | 0 ≤ v (n + 1) ω}
    have hA0_ae : A =ᵐ[μ] A0 := by
      have hv_ae := hv_nonneg (n + 1) hn1
      refine Filter.Eventually.mono hv_ae fun ω hω => ?_
      simp only [A0, Pi.zero_apply] at hω ⊢
      exact propext ⟨fun h => ⟨h, hω⟩, fun h => h.1⟩
    let Bseq : ℕ → Set Ω := fun K => A ∩ {ω | M n ω ≤ K ∧ 0 ≤ v (n + 1) ω}
    have hB_mΩ : ∀ K, MeasurableSet (Bseq K) := fun K =>
      ℱ.le n _ (hA.inter ((measurableSet_le (hM_smeas n).measurable measurable_const).inter
        (measurableSet_le measurable_const hv_smeas.measurable)))
    have hmono_B : Monotone Bseq := fun K₁ K₂ h12 ω hω =>
      ⟨hω.1, hω.2.1.trans (Nat.cast_le.mpr h12), hω.2.2⟩
    have hUnion_B : ⋃ K : ℕ, Bseq K = A0 := by
      ext ω
      simp only [Set.mem_iUnion, Bseq, A0, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨K, hAω, _, hv⟩; exact ⟨hAω, hv⟩
      · rintro ⟨hAω, hv⟩
        obtain ⟨K, hK⟩ := exists_nat_ge (M n ω)
        exact ⟨K, hAω, hK, hv⟩
    let f₁ : ℕ → Ω → ENNReal := fun K => (Bseq K).indicator (fun ω => ENNReal.ofReal (M (n + 1) ω))
    have hf₁_meas : ∀ K, Measurable (f₁ K) := fun K =>
      (ENNReal.continuous_ofReal.measurable.comp
        ((hM_smeas (n + 1)).mono (ℱ.le (n + 1))).measurable).indicator (hB_mΩ K)
    have hf₁_mono : Monotone f₁ := fun K₁ K₂ h12 ω => by
      dsimp [f₁]
      by_cases hω : ω ∈ Bseq K₁
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmono_B h12 hω)]
      · rw [Set.indicator_of_notMem hω]; exact zero_le
    have hf₁_sup : (fun ω => ⨆ K, f₁ K ω) = A0.indicator (fun ω => ENNReal.ofReal (M (n + 1) ω)) := by
      ext ω
      by_cases hω : ω ∈ A0
      · have hmem : ω ∈ ⋃ K, Bseq K := hUnion_B ▸ hω
        rcases Set.mem_iUnion.mp hmem with ⟨K0, hK0⟩
        rw [Set.indicator_of_mem hω]
        refine le_antisymm (iSup_le fun K => by
          by_cases hK : ω ∈ Bseq K
          · simp [f₁, Set.indicator_of_mem hK]
          · simp [f₁, Set.indicator_of_notMem hK]) ?_
        calc ENNReal.ofReal (M (n + 1) ω) = f₁ K0 ω := by simp [f₁, Set.indicator_of_mem hK0]
          _ ≤ ⨆ K, f₁ K ω := le_iSup (fun K => f₁ K ω) K0
      · rw [Set.indicator_of_notMem hω]
        refine le_antisymm (iSup_le fun K => by
          have hnot : ω ∉ Bseq K := fun h => hω ⟨h.1, h.2.2⟩
          simp [f₁, Set.indicator_of_notMem hnot]) zero_le
    have hA0_mΩ : MeasurableSet A0 :=
      (ℱ.le n A hA).inter (ℱ.le n _ (measurableSet_le measurable_const hv_smeas.measurable))
    have hcongr_A : ∫⁻ ω in A, ENNReal.ofReal (M (n + 1) ω) ∂μ =
        ∫⁻ ω in A0, ENNReal.ofReal (M (n + 1) ω) ∂μ :=
      setLIntegral_congr hA0_ae
    rw [hcongr_A, ← lintegral_indicator hA0_mΩ, ← hf₁_sup, lintegral_iSup hf₁_meas hf₁_mono]
    refine iSup_le fun K => ?_
    calc ∫⁻ ω, f₁ K ω ∂μ = ∫⁻ ω in Bseq K, ENNReal.ofReal (M (n + 1) ω) ∂μ :=
          lintegral_indicator (hB_mΩ K) _
      _ ≤ ∫⁻ ω in Bseq K, ENNReal.ofReal (M n ω) ∂μ := hstep_K K
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal (M n ω) ∂μ := lintegral_mono_set Set.inter_subset_left
  let E : ℕ → Set Ω := fun n => {ω | ε ≤ S n ω ∧ V n ω ≤ y}
  have hE_F : ∀ n, MeasurableSet[ℱ n] (E n) := fun n =>
    (measurableSet_le measurable_const (hS_smeas n).measurable).inter
      (measurableSet_le (hV_smeas n).measurable measurable_const)
  let G : ℕ → Set Ω := fun k => (⋃ j ∈ Finset.Icc 1 k, E j)ᶜ
  let F : ℕ → Set Ω := fun k => E k ∩ G (k - 1)
  have hG_F : ∀ k, MeasurableSet[ℱ k] (G k) := fun k => by
    refine MeasurableSet.compl (Finset.measurableSet_biUnion (Finset.Icc 1 k) fun j hj => ?_)
    exact ℱ.mono (Finset.mem_Icc.mp hj).2 _ (hE_F j)
  have hF_F : ∀ k, MeasurableSet[ℱ k] (F k) := fun k =>
    (hE_F k).inter (ℱ.mono (Nat.sub_le k 1) _ (hG_F (k - 1)))
  have hG0 : G 0 = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro ω
    simp only [G, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_Icc, not_exists]
    rintro j ⟨hj, hj0⟩
    omega
  have hM0 : M 0 = fun _ => 1 := by ext ω; simp [M, S, V]
  have hville : ∀ k : ℕ,
      (∑ t ∈ Finset.Icc 1 k, ∫⁻ ω in F t, ENNReal.ofReal (M t ω) ∂μ) +
        ∫⁻ ω in G k, ENNReal.ofReal (M k ω) ∂μ ≤ 1 := by
    intro k
    induction k with
    | zero => simp [hG0, hM0, Measure.restrict_univ]
    | succ k ih =>
      have hG_split : G k = F (k + 1) ∪ G (k + 1) := by
        ext ω
        simp only [F, G, Nat.add_sub_cancel, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_iUnion, exists_prop, not_exists, not_and]
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [hIcc, Finset.mem_insert]
        by_cases h1 : ∀ j ∈ Finset.Icc 1 k, ω ∉ E j
        · by_cases h2 : ω ∈ E (k + 1)
          · constructor
            · intro _; left; exact ⟨h2, h1⟩
            · intro _; exact h1
          · constructor
            · intro _; right; rintro j (rfl | hj); exact h2; exact h1 j hj
            · intro _; exact h1
        · constructor
          · intro h; exact absurd h1 (not_not.mpr h)
          · rintro (⟨_, h⟩ | h)
            · exact h
            · intro j hj; exact h j (Or.inr hj)
      have hdisj : Disjoint (F (k + 1)) (G (k + 1)) := by
        rw [Set.disjoint_left]
        intro ω hFω hGω
        apply hGω
        refine Set.mem_iUnion.mpr ⟨k + 1, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hFω.1⟩⟩
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      have hG_mΩ : MeasurableSet (G (k + 1)) := ℱ.le (k + 1) _ (hG_F (k + 1))
      have hsplit_int : ∫⁻ ω in G k, ENNReal.ofReal (M (k + 1) ω) ∂μ =
          ∫⁻ ω in F (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ +
            ∫⁻ ω in G (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ := by
        rw [hG_split, lintegral_union hG_mΩ hdisj]
      have hstep_G := hstep_lint k (G k) (hG_F k)
      rw [hIcc, Finset.sum_insert hnot]
      calc ∫⁻ ω in F (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ +
            ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ +
            ∫⁻ ω in G (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ
          = (∫⁻ ω in F (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ +
              ∫⁻ ω in G (k + 1), ENNReal.ofReal (M (k + 1) ω) ∂μ) +
              ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ := by ring
        _ = ∫⁻ ω in G k, ENNReal.ofReal (M (k + 1) ω) ∂μ +
              ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ := by rw [← hsplit_int]
        _ ≤ ∫⁻ ω in G k, ENNReal.ofReal (M k ω) ∂μ +
              ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ :=
              add_le_add hstep_G le_rfl
        _ = ∑ x ∈ Finset.Icc 1 k, ∫⁻ ω in F x, ENNReal.ofReal (M x ω) ∂μ +
              ∫⁻ ω in G k, ENNReal.ofReal (M k ω) ∂μ := add_comm _ _
        _ ≤ 1 := ih
  let Cval : ℝ := Real.exp (ε ^ 2 / (2 * (y + c * ε)))
  have hCval_pos : 0 < Cval := Real.exp_pos _
  let ET : ℕ → Set Ω := fun T => {ω | ∃ n ∈ Finset.Icc 1 T, ε ≤ S n ω ∧ V n ω ≤ y}
  have hET_bound : ∀ T : ℕ, μ (ET T) ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * (y + c * ε)))) := fun T => by
    have hvilleT := le_trans le_self_add (hville T)
    have hF_lower : ∀ t ∈ Finset.Icc 1 T,
        ENNReal.ofReal Cval * μ (F t) ≤ ∫⁻ ω in F t, ENNReal.ofReal (M t ω) ∂μ := fun t _ => by
      have hlow : ∀ ω ∈ F t, ENNReal.ofReal Cval ≤ ENNReal.ofReal (M t ω) := fun ω hω => by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ε ^ 2 / (2 * (y + c * ε)) ≤ lam * S t ω - ψ * V t ω := by
          have hlamS : lam * ε ≤ lam * S t ω := mul_le_mul_of_nonneg_left hω.1.1 hlam.le
          have hψV : ψ * V t ω ≤ ψ * y := mul_le_mul_of_nonneg_left hω.1.2 hψ.le
          linarith
        exact Real.exp_le_exp.mpr h1
      calc ENNReal.ofReal Cval * μ (F t)
          = ∫⁻ _ in F t, ENNReal.ofReal Cval ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ ω in F t, ENNReal.ofReal (M t ω) ∂μ := setLIntegral_mono' (ℱ.le t _ (hF_F t)) hlow
    have hsum_F : ENNReal.ofReal Cval * ∑ t ∈ Finset.Icc 1 T, μ (F t) ≤ 1 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hF_lower).trans hvilleT
    have hUnion_eq : ET T = ⋃ t ∈ Finset.Icc 1 T, F t := by
      ext ω
      simp only [ET, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨t, ht, hSt, hVt⟩
        have hne : ((Finset.Icc 1 T).filter (fun s => ω ∈ E s)).Nonempty :=
          ⟨t, Finset.mem_filter.mpr ⟨ht, hSt, hVt⟩⟩
        let t₀ := ((Finset.Icc 1 T).filter (fun s => ω ∈ E s)).min' hne
        have ht₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
        refine ⟨t₀, ht₀_mem.1, ht₀_mem.2, ?_⟩
        simp only [G, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
        intro j hj hEj
        have ht₀1 : 1 ≤ t₀ := (Finset.mem_Icc.mp ht₀_mem.1).1
        have ht₀T : t₀ ≤ T := (Finset.mem_Icc.mp ht₀_mem.1).2
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjt₀ : j ≤ t₀ - 1 := (Finset.mem_Icc.mp hj).2
        have hj_lt : j < t₀ := by omega
        have hj_mem : j ∈ (Finset.Icc 1 T).filter (fun s => ω ∈ E s) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj_lt.le.trans ht₀T⟩, hEj⟩
        have hle := Finset.min'_le _ j hj_mem
        omega
      · rintro ⟨t, ht, hFt⟩
        exact ⟨t, ht, hFt.1.1, hFt.1.2⟩
    have hmeas_le : μ (ET T) ≤ ∑ t ∈ Finset.Icc 1 T, μ (F t) := by
      rw [hUnion_eq]; exact measure_biUnion_finset_le (Finset.Icc 1 T) F
    have hprod_le : ENNReal.ofReal Cval * μ (ET T) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hmeas_le zero_le).trans hsum_F
    have hinv : Real.exp (-ε ^ 2 / (2 * (y + c * ε))) = Cval⁻¹ := by
      dsimp [Cval]; rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, ENNReal.ofReal_inv_of_pos hCval_pos]
    calc μ (ET T) = (ENNReal.ofReal Cval)⁻¹ * (ENNReal.ofReal Cval * μ (ET T)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCval_pos).ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal Cval)⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod_le zero_le
      _ = (ENNReal.ofReal Cval)⁻¹ := mul_one _
  have hET_mono : Monotone ET := fun T₁ T₂ h12 ω ⟨n, hn, hSn, hVn⟩ =>
    ⟨n, Finset.Icc_subset_Icc_right h12 hn, hSn, hVn⟩
  have hUnion_all : {ω | ∃ n : ℕ, 1 ≤ n ∧ ε ≤ S n ω ∧ V n ω ≤ y} = ⋃ T : ℕ, ET T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ET, Finset.mem_Icc]
    constructor
    · rintro ⟨n, hn, hSn, hVn⟩
      exact ⟨n, n, ⟨hn, le_rfl⟩, hSn, hVn⟩
    · rintro ⟨T, n, ⟨hn, _⟩, hSn, hVn⟩
      exact ⟨n, hn, hSn, hVn⟩
  have hlim : Filter.Tendsto (fun T => μ (ET T)) Filter.atTop (nhds (μ (⋃ T : ℕ, ET T))) :=
    tendsto_measure_iUnion_atTop hET_mono
  have h_enn : μ {ω | ∃ n : ℕ, 1 ≤ n ∧ ε ≤ S n ω ∧ V n ω ≤ y} ≤
      ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * (y + c * ε)))) := by
    rw [hUnion_all]
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hET_bound)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn
  simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hreal
