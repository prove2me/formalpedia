-- Prove2me | solution 1 for FoundationsRL.TailBounds.lemma_35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:51:37.382422+00:00
-- url     : https://prove2.me/submissions/d18ff737-731f-44e9-a87d-069055da18b3

import Mathlib
open MeasureTheory ProbabilityTheory

namespace M35

lemma ville_aux {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ) (hM : Supermartingale M ℱ μ)
    (hnn : ∀ n ω, 0 ≤ M n ω) (N : ℕ) (c : ℝ) (hc : 0 < c) (τ : Ω → WithTop ℕ)
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ N)
    (hval : ∀ ω, (∃ n ≤ N, c ≤ M n ω) → c ≤ stoppedValue M τ ω) :
    c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ ∫ ω, M 0 ω ∂μ := by
  have hsub := hM.neg
  have h1 := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
    (fun ω => by first | exact zero_le _ | exact bot_le | (cases h : τ ω <;> simp)) hb
  rw [stoppedValue_const] at h1
  have hint := hsub.integrable_stoppedValue hτ hb
  have e1 : stoppedValue (-M) τ = fun ω => -(stoppedValue M τ ω) := rfl
  rw [e1] at h1 hint
  have hint' : Integrable (fun ω => stoppedValue M τ ω) μ := by
    have := hint.neg; simpa using this
  have h2 : ∫ ω, stoppedValue M τ ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
    have : ∫ ω, (-M) 0 ω ∂μ = -∫ ω, M 0 ω ∂μ := by
      simp only [Pi.neg_apply]; exact integral_neg _
    rw [this, integral_neg] at h1
    linarith
  have h3 := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => hnn _ ω) hint' c
  have h4 : μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ μ.real {ω | c ≤ stoppedValue M τ ω} :=
    measureReal_mono fun ω hω => hval ω hω
  calc c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω}
      ≤ c * μ.real {ω | c ≤ stoppedValue M τ ω} := mul_le_mul_of_nonneg_left h4 hc.le
    _ ≤ _ := h3
    _ ≤ _ := h2

/-- Finite-horizon Ville inequality for a nonnegative real supermartingale. -/
lemma ville_finite {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (M : ℕ → Ω → ℝ) (hM : Supermartingale M ℱ μ)
    (hnn : ∀ n ω, 0 ≤ M n ω) (N : ℕ) (c : ℝ) :
    c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ ∫ ω, M 0 ω ∂μ := by
  rcases le_or_gt c 0 with hc | hc
  · have : 0 ≤ ∫ ω, M 0 ω ∂μ := integral_nonneg (hnn 0)
    have : c * μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc measureReal_nonneg
    linarith
  have hτ := hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn
    (n := 0) (n' := N) (s := {y : ℝ | c ≤ y}) measurableSet_Ici
  refine ville_aux μ ℱ M hM hnn N c hc _ hτ ?_ ?_
  · intro ω
    exact WithTop.coe_le_coe.2 (hittingBtwn_le (u := M) (s := {y : ℝ | c ≤ y}) (n := 0) ω)
  · rintro ω ⟨n, hn, hcn⟩
    exact stoppedValue_hittingBtwn_mem (s := {y : ℝ | c ≤ y}) ⟨n, ⟨Nat.zero_le _, hn⟩, hcn⟩

end M35

namespace M35

/-- `e^a ≤ 1 + a + a²` for `|a| ≤ 1`. -/
lemma exp_le_quad {a : ℝ} (ha : |a| ≤ 1) : Real.exp a ≤ 1 + a + a ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le ha
  have := (abs_le.1 this).2
  linarith

end M35

open M35 in
theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (T : ℕ) (X : ℕ → Ω → ℝ)
    (hX : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (X t))
    (hmds : ∀ t ∈ Finset.Icc 1 T, μ[X t | ℱ (t - 1)] =ᵐ[μ] 0)
    (R : ℝ) (hbdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, |X t ω| ≤ R)
    (η : ℝ) (hη0 : 0 < η) (hηR : η < 1 / R)
    (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ T' ≤ T,
        ∑ t ∈ Finset.Icc 1 T', X t ω ≤
          η * ∑ t ∈ Finset.Icc 1 T', (μ[fun ω' => X t ω' ^ 2 | ℱ (t - 1)]) ω
            + Real.log δ⁻¹ / η} := by
  have hRpos : 0 < R := by
    by_contra h
    push Not at h
    have : 1 / R ≤ 0 := by
      rcases eq_or_lt_of_le h with h | h
      · simp [h]
      · exact (one_div_neg.2 h).le
    linarith
  have hηR' : η * R ≤ 1 := by
    have := (lt_div_iff₀ hRpos).1 hηR; linarith
  set V : ℕ → Ω → ℝ := fun t => μ[fun ω' => X t ω' ^ 2 | ℱ (t - 1)] with hV
  set D : ℕ → Ω → ℝ := fun t ω => η * X t ω - η ^ 2 * V t ω with hD
  set S : ℕ → Ω → ℝ := fun n ω => ∑ t ∈ Finset.Icc 1 (min n T), D t ω with hS
  set W : ℕ → Ω → ℝ := fun n ω => Real.exp (S n ω) with hW
  -- measurability
  have hXm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[m] (X t) := fun t ht =>
    (hX t ht).mono (ℱ.le t)
  have hXint : ∀ t ∈ Finset.Icc 1 T, Integrable (X t) μ := by
    intro t ht
    refine Integrable.of_bound (hXm t ht).aestronglyMeasurable R ?_
    filter_upwards [hbdd t ht] with ω hω
    rwa [Real.norm_eq_abs]
  have hX2int : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω => X t ω ^ 2) μ := by
    intro t ht
    refine Integrable.of_bound ((hXm t ht).pow 2).aestronglyMeasurable (R ^ 2) ?_
    filter_upwards [hbdd t ht] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hVm : ∀ t, StronglyMeasurable[ℱ (t - 1)] (V t) := fun t => stronglyMeasurable_condExp
  have hVnn : ∀ t, 0 ≤ᵐ[μ] V t := fun t => condExp_nonneg
    (Filter.Eventually.of_forall fun ω => sq_nonneg (X t ω))
  have hDm : ∀ n, ∀ t ∈ Finset.Icc 1 (min n T), StronglyMeasurable[ℱ n] (D t) := by
    intro n t ht
    have ht' : t ∈ Finset.Icc 1 T := by
      simp only [Finset.mem_Icc] at ht ⊢; omega
    have htn : t ≤ n := by simp only [Finset.mem_Icc] at ht; omega
    have h1 : StronglyMeasurable[ℱ n] (X t) := (hX t ht').mono (ℱ.mono htn)
    have h2 : StronglyMeasurable[ℱ n] (V t) := (hVm t).mono (ℱ.mono (by omega))
    exact (h1.const_mul η).sub (h2.const_mul (η ^ 2))
  have hSm : ∀ n, StronglyMeasurable[ℱ n] (S n) := by
    intro n
    have := Finset.stronglyMeasurable_sum (Finset.Icc 1 (min n T)) (hDm n)
    convert this using 1
    funext ω; simp [hS, Finset.sum_apply]
  have hWm : ∀ n, StronglyMeasurable[ℱ n] (W n) := fun n =>
    Real.continuous_exp.comp_stronglyMeasurable (hSm n)
  have hWpos : ∀ n ω, 0 < W n ω := fun n ω => Real.exp_pos _
  -- a.e. bounds
  have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.Icc 1 T, |X t ω| ≤ R ∧ 0 ≤ V t ω := by
    rw [Finset.eventually_all]
    intro t ht
    filter_upwards [hbdd t ht, hVnn t] with ω a b using ⟨a, b⟩
  have hWbd : ∀ n, ∀ᵐ ω ∂μ, ‖W n ω‖ ≤ Real.exp (η * R * T) := by
    intro n
    filter_upwards [hall] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (hWpos n ω)]
    apply Real.exp_le_exp.2
    calc S n ω ≤ ∑ t ∈ Finset.Icc 1 (min n T), η * R := by
          apply Finset.sum_le_sum
          intro t ht
          have ht' : t ∈ Finset.Icc 1 T := by
            simp only [Finset.mem_Icc] at ht ⊢; omega
          obtain ⟨h1, h2⟩ := hω t ht'
          have : X t ω ≤ R := (abs_le.1 h1).2
          simp only [hD]
          nlinarith [sq_nonneg η]
      _ = (min n T : ℕ) * (η * R) := by simp
      _ ≤ T * (η * R) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast min_le_right n T
      _ = η * R * T := by ring
  have hWint : ∀ n, Integrable (W n) μ := fun n =>
    Integrable.of_bound ((hWm n).mono (ℱ.le n)).aestronglyMeasurable _ (hWbd n)
  -- supermartingale
  have hsuper : Supermartingale W ℱ μ := by
    refine supermartingale_nat (fun n => hWm n) hWint ?_
    intro i
    rcases lt_or_ge i T with hiT | hiT
    · -- a genuine step: t = i + 1 ≤ T
      set t := i + 1 with ht
      have htT : t ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
      have hti : t - 1 = i := by omega
      have hSstep : S t = fun ω => S i ω + D t ω := by
        funext ω
        simp only [hS]
        rw [show min t T = i + 1 by omega, show min i T = i by omega]
        rw [Finset.sum_Icc_succ_top (by omega)]
      set F : Ω → ℝ := fun ω => W i ω * Real.exp (-(η ^ 2 * V t ω)) with hF
      have hVi : StronglyMeasurable[ℱ i] (V t) := by
        have := hVm t; rw [hti] at this; exact this
      have hFm : StronglyMeasurable[ℱ i] F :=
        (hWm i).mul (Real.continuous_exp.comp_stronglyMeasurable ((hVi.const_mul (η ^ 2)).neg))
      set G : Ω → ℝ := fun ω => Real.exp (η * X t ω) with hG
      have hGint : Integrable G μ := by
        refine Integrable.of_bound
          (Real.continuous_exp.comp_stronglyMeasurable ((hXm t htT).const_mul η)).aestronglyMeasurable
          (Real.exp (η * R)) ?_
        filter_upwards [hbdd t htT] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        have := (abs_le.1 hω).2
        nlinarith
      have hWeq : W t = F * G := by
        funext ω
        simp only [hW, hSstep, hF, hG, Pi.mul_apply, hD]
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hpull : μ[W t | ℱ i] =ᵐ[μ] F * μ[G | ℱ i] := by
        rw [hWeq]
        exact condExp_mul_of_stronglyMeasurable_left hFm (by rw [← hWeq]; exact hWint t) hGint
      -- bound on the conditional mgf
      have hquad : G ≤ᵐ[μ] fun ω => 1 + η * X t ω + η ^ 2 * X t ω ^ 2 := by
        filter_upwards [hbdd t htT] with ω hω
        have h1 : |η * X t ω| ≤ 1 := by
          rw [abs_mul, abs_of_pos hη0]
          calc η * |X t ω| ≤ η * R := mul_le_mul_of_nonneg_left hω hη0.le
            _ ≤ 1 := hηR'
        have := exp_le_quad h1
        simp only [hG]; nlinarith [this]
      have hQint : Integrable (fun ω => 1 + η * X t ω + η ^ 2 * X t ω ^ 2) μ :=
        ((integrable_const 1).add ((hXint t htT).const_mul η)).add
          ((hX2int t htT).const_mul (η ^ 2))
      have hmono := condExp_mono (m := ℱ i) hGint hQint hquad
      have hlin : μ[fun ω => 1 + η * X t ω + η ^ 2 * X t ω ^ 2 | ℱ i] =ᵐ[μ]
          fun ω => 1 + η ^ 2 * V t ω := by
        have e : (fun ω => 1 + η * X t ω + η ^ 2 * X t ω ^ 2) =
            ((fun _ => (1 : ℝ)) + η • X t) + (η ^ 2) • (fun ω => X t ω ^ 2) := by
          funext ω; simp [smul_eq_mul]
        rw [e]
        have a1 := condExp_add (m := ℱ i)
          ((integrable_const (1 : ℝ)).add ((hXint t htT).smul η))
          ((hX2int t htT).smul (η ^ 2))
        have a2 := condExp_add (m := ℱ i) (integrable_const (1 : ℝ)) ((hXint t htT).smul η)
        have a3 := condExp_smul (μ := μ) η (X t) (ℱ i)
        have a4 := condExp_smul (μ := μ) (η ^ 2) (fun ω => X t ω ^ 2) (ℱ i)
        have a5 : μ[fun _ => (1 : ℝ) | ℱ i] = fun _ => 1 := condExp_const (ℱ.le i) 1
        have a6 := hmds t htT
        rw [hti] at a6
        filter_upwards [a1, a2, a3, a4, a6] with ω b1 b2 b3 b4 b6
        rw [b1, Pi.add_apply, b2, Pi.add_apply, b3, b4, a5]
        simp only [Pi.smul_apply, smul_eq_mul, b6, Pi.zero_apply, mul_zero, add_zero]
        simp only [hV, hti]
      filter_upwards [hpull, hmono, hlin] with ω p1 p2 p3
      rw [p1, Pi.mul_apply]
      rw [p3] at p2
      have hFnn : 0 ≤ F ω := by
        simp only [hF]; exact mul_nonneg (hWpos i ω).le (Real.exp_pos _).le
      calc F ω * μ[G | ℱ i] ω ≤ F ω * (1 + η ^ 2 * V t ω) :=
            mul_le_mul_of_nonneg_left p2 hFnn
        _ ≤ F ω * Real.exp (η ^ 2 * V t ω) := by
            apply mul_le_mul_of_nonneg_left _ hFnn
            have := Real.add_one_le_exp (η ^ 2 * V t ω); linarith
        _ = W i ω := by
            simp only [hF]; rw [mul_assoc, ← Real.exp_add]; simp
    · -- frozen after T
      have hfreeze : W (i + 1) = W i := by
        funext ω; simp only [hW, hS]
        rw [show min (i + 1) T = T by omega, show min i T = T by omega]
      rw [hfreeze, condExp_of_stronglyMeasurable (ℱ.le i) (hWm i) (hWint i)]
  -- Ville
  have hV0 : ∫ ω, W 0 ω ∂μ = 1 := by
    have : W 0 = fun _ => 1 := by
      funext ω; simp [hW, hS]
    rw [this]; simp
  have hville := ville_finite μ ℱ W hsuper (fun n ω => (hWpos n ω).le) T δ⁻¹
  rw [hV0] at hville
  set B := {ω | ∃ n ≤ T, δ⁻¹ ≤ W n ω} with hB
  have hBle : μ.real B ≤ δ := by
    have := hville
    rw [inv_mul_le_iff₀ hδ] at this; linarith
  have hBm : MeasurableSet B := by
    have : B = ⋃ n ∈ Finset.range (T + 1), {ω | δ⁻¹ ≤ W n ω} := by
      ext ω; simp [hB, Nat.lt_succ_iff]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun n _ =>
      measurableSet_le measurable_const ((hWm n).mono (ℱ.le n)).measurable
  have hcompl : μ.real Bᶜ = 1 - μ.real B := probReal_compl_eq_one_sub hBm
  have hsub : Bᶜ ⊆ {ω | ∀ T' ≤ T,
        ∑ t ∈ Finset.Icc 1 T', X t ω ≤
          η * ∑ t ∈ Finset.Icc 1 T', (μ[fun ω' => X t ω' ^ 2 | ℱ (t - 1)]) ω
            + Real.log δ⁻¹ / η} := by
    intro ω hω T' hT'
    simp only [hB, Set.mem_compl_iff, Set.mem_setOf_eq, not_exists, not_and, not_le] at hω
    have h1 := hω T' hT'
    have h2 : S T' ω < Real.log δ⁻¹ := by
      rw [Real.lt_log_iff_exp_lt (inv_pos.2 hδ)]; exact h1
    have h3 : S T' ω = η * ∑ t ∈ Finset.Icc 1 T', X t ω -
        η ^ 2 * ∑ t ∈ Finset.Icc 1 T', V t ω := by
      simp only [hS, hD]
      rw [show min T' T = T' by omega, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [h3] at h2
    have h4 : ∑ t ∈ Finset.Icc 1 T', X t ω <
        η * ∑ t ∈ Finset.Icc 1 T', V t ω + Real.log δ⁻¹ / η := by
      have : η * (∑ t ∈ Finset.Icc 1 T', X t ω) < η * (η * ∑ t ∈ Finset.Icc 1 T', V t ω + Real.log δ⁻¹ / η) := by
        rw [mul_add, mul_div_cancel₀ _ hη0.ne']; nlinarith
      exact lt_of_mul_lt_mul_left this hη0.le
    exact h4.le
  calc 1 - δ ≤ 1 - μ.real B := by linarith
    _ = μ.real Bᶜ := hcompl.symm
    _ ≤ _ := measureReal_mono hsub
