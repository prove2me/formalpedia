-- Prove2me | solution 1 for StochApproxDyn.WeakAPT.Supplement.process_not_tendsto_zero_of_not_summable
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:30.803659+00:00
-- url     : https://prove2.me/submissions/15f4aa25-589b-4525-9dc5-97df13a48b9e

import Mathlib

open MeasureTheory Filter


/-- Lemma 9.7 (Benaïm 1999, p. 58). Let `{S_n}` be a stochastic process,
`S_n = S_0 + ∑_{i=1}^n X_i`, where `X_n` is `ℱ_n`-measurable (and `S_0` is `ℱ_0`-measurable) and
`|X_n| ≤ C`. Let `{γ_n}` be such that `∑_i γ_i² = ∞`. Assume there exist `a₁ > 0` and an integer
`N₀` such that for all `n ≥ N₀`, `E(S_{n+1}² − S_n² | ℱ_n) ≥ a₁ γ_{n+1}²`. Then
`P(lim_{n → ∞} S_n = 0) = 0`.

The process is not assumed nonnegative. The conditional expectation of
`S_{n+1}² − S_n² = 2 S_n X_{n+1} + X_{n+1}²` is written as
`2 S_n E(X_{n+1} | ℱ_n) + E(X_{n+1}² | ℱ_n)`, its value for the `ℱ_n`-measurable `S_n`. -/
theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (S X : ℕ → Ω → ℝ) (hS0 : StronglyMeasurable[ℱ 0] (S 0))
    (hX : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (X (n + 1)))
    (hSX : ∀ n ω, S (n + 1) ω = S n ω + X (n + 1) ω)
    (C : ℝ) (hC : ∀ n ω, |X (n + 1) ω| ≤ C)
    (γ : ℕ → ℝ) (hγ : ¬ Summable (fun n : ℕ => γ (n + 1) ^ 2))
    (a₁ : ℝ) (ha₁ : 0 < a₁) (N₀ : ℕ)
    (h_iii : ∀ n, N₀ ≤ n → ∀ᵐ ω ∂P,
      a₁ * γ (n + 1) ^ 2 ≤ 2 * S n ω * (P[X (n + 1) | ℱ n]) ω +
        (P[fun ω => X (n + 1) ω ^ 2 | ℱ n]) ω) :
    P {ω | Tendsto (fun n => S n ω) atTop (nhds 0)} = 0 := by
      classical
      have hSm : ∀ n, StronglyMeasurable[ℱ n] (S n) := by
        intro n
        induction n with
        | zero => exact hS0
        | succ n ih =>
          have he : S (n+1) = S n + X (n+1) := funext (hSX n)
          rw [he]
          exact (ih.mono (ℱ.mono (Nat.le_succ n))).add (hX n)
      have hXi : ∀ n, Integrable (X (n+1)) P := by
        intro n
        exact Integrable.of_bound ((hX n).mono (ℱ.le _)).aestronglyMeasurable C
          (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC n ω)
      have hX2i : ∀ n, Integrable (fun ω => X (n+1) ω ^ 2) P := by
        intro n
        apply Integrable.of_bound (((hX n).mono (ℱ.le _)).pow 2).aestronglyMeasurable (|C|^2)
        filter_upwards [] with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa only [Pi.pow_apply, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 ((hC n ω).trans (le_abs_self C))
      let B : ℝ := (1 + |C|)^2
      have hB : 1 ≤ B := by dsimp [B]; nlinarith [abs_nonneg C]
      have hzero : ∀ M : ℕ, N₀ ≤ M → P {ω | ∀ n : ℕ, |S (M+n) ω| ≤ 1} = 0 := by
        intro M hM
        let A : ℕ → Set Ω := fun n => {ω | ∀ k ≤ n, |S (M+k) ω| ≤ 1}
        let T : Set Ω := {ω | ∀ n : ℕ, |S (M+n) ω| ≤ 1}
        have hAm : ∀ n, MeasurableSet[ℱ (M+n)] (A n) := by
          intro n
          letI : MeasurableSpace Ω := ℱ (M+n)
          have he : A n = ⋂ k ∈ Set.Iic n, {ω | |S (M+k) ω| ≤ 1} := by
            ext ω; simp [A]
          rw [he]
          apply MeasurableSet.biInter (Set.to_countable _)
          intro k hk
          change k ≤ n at hk
          exact measurableSet_le (((hSm (M+k)).mono (ℱ.mono (by omega))).measurable.abs) measurable_const
        have hAm0 : ∀ n, MeasurableSet (A n) := fun n => ℱ.le _ _ (hAm n)
        have hAs : ∀ n, A (n+1) ⊆ A n := by
          intro n ω h k hk
          exact h k (by omega)
        have hAT : ∀ n, T ⊆ A n := by intro n ω h k hk; exact h k
        have hAb : ∀ n ω, ω ∈ A n → |S (M+n) ω| ≤ 1 := by
          intro n ω h; exact h n le_rfl
        let Z : ℕ → Ω → ℝ := fun n ω => if ω ∈ A n then S (M+n) ω ^ 2 else B
        have hZb : ∀ n ω, 0 ≤ Z n ω ∧ Z n ω ≤ B := by
          intro n ω
          dsimp [Z]
          split_ifs with h
          · constructor
            · positivity
            · have := hAb n ω h
              have hs := (sq_le_sq₀ (abs_nonneg (S (M+n) ω)) (by norm_num : (0:ℝ) ≤ 1)).2 this
              have hs' : S (M+n) ω ^ 2 ≤ 1 := by simpa only [sq_abs, one_pow] using hs
              exact hs'.trans hB
          · exact ⟨by linarith, le_rfl⟩
        have hZi : ∀ n, Integrable (Z n) P := by
          intro n
          apply Integrable.of_bound (C := B)
          · exact ((((hSm _).mono (ℱ.le _)).pow 2).piecewise (hAm0 n) stronglyMeasurable_const).aestronglyMeasurable
          · exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hZb n ω).1]; exact (hZb n ω).2
        have hstep : ∀ n, a₁ * γ (M+n+1)^2 * P.real T ≤
            (∫ ω, Z (n+1) ω ∂P) - ∫ ω, Z n ω ∂P := by
          intro n
          let U : Ω → ℝ := (A n).indicator (S (M+n))
          have hUm : StronglyMeasurable[ℱ (M+n)] U := (hSm _).indicator (hAm n)
          have hUb : ∀ ω, ‖U ω‖ ≤ 1 := by
            intro ω
            by_cases h : ω ∈ A n
            · simpa [U, Set.indicator_of_mem h, Real.norm_eq_abs] using hAb n ω h
            · simp [U, h]
          have hUi : Integrable (fun ω => U ω * X (M+n+1) ω) P :=
            (hXi _).bdd_mul (hUm.mono (ℱ.le _)).aestronglyMeasurable (ae_of_all _ hUb)
          have hUci : Integrable (fun ω => U ω * (P[X (M+n+1) | ℱ (M+n)]) ω) P :=
            integrable_condExp.bdd_mul (hUm.mono (ℱ.le _)).aestronglyMeasurable (ae_of_all _ hUb)
          let V : Ω → ℝ := (A n).indicator (fun ω => X (M+n+1) ω ^ 2)
          let W : Ω → ℝ := (A n).indicator (P[fun ω => X (M+n+1) ω ^ 2 | ℱ (M+n)])
          have hVi : Integrable V P := (hX2i _).indicator (hAm0 n)
          have hWi : Integrable W P := integrable_condExp.indicator (hAm0 n)
          have heU : (∫ ω, U ω * (P[X (M+n+1) | ℱ (M+n)]) ω ∂P) =
              ∫ ω, U ω * X (M+n+1) ω ∂P := by
            rw [← integral_condExp (ℱ.le (M+n)) (f := fun ω => U ω * X (M+n+1) ω)]
            exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hUm hUi (hXi _)).symm
          have heV : (∫ ω, W ω ∂P) = ∫ ω, V ω ∂P := by
            rw [← integral_condExp (ℱ.le (M+n)) (f := V)]
            exact integral_congr_ae (condExp_indicator (hX2i _) (hAm n)).symm
          have hlower : a₁ * γ (M+n+1)^2 * P.real (A n) ≤
              ∫ ω, 2 * (U ω * X (M+n+1) ω) + V ω ∂P := by
            have hl : (∫ ω, (A n).indicator (fun _ => a₁ * γ (M+n+1)^2) ω ∂P) ≤
                ∫ ω, 2 * (U ω * (P[X (M+n+1) | ℱ (M+n)]) ω) + W ω ∂P := by
              apply integral_mono_ae ((integrable_const _).indicator (hAm0 n)) ((hUci.const_mul 2).add hWi)
              filter_upwards [h_iii (M+n) (by omega)] with ω hω
              by_cases h : ω ∈ A n
              · simpa [U, W, h, mul_assoc] using hω
              · simp [U, W, h]
            rw [integral_add (hUci.const_mul 2) hWi, integral_const_mul, heU, heV] at hl
            rw [integral_add (hUi.const_mul 2) hVi, integral_const_mul]
            simpa only [integral_indicator (hAm0 n), setIntegral_const, smul_eq_mul, mul_comm] using hl
          have hupper : (∫ ω, 2 * (U ω * X (M+n+1) ω) + V ω ∂P) ≤
              (∫ ω, Z (n+1) ω ∂P) - ∫ ω, Z n ω ∂P := by
            rw [← integral_sub (hZi _) (hZi _)]
            apply integral_mono_ae ((hUi.const_mul 2).add hVi) ((hZi _).sub (hZi _))
            apply ae_of_all
            intro ω
            change 2 * (U ω * X (M+n+1) ω) + V ω ≤ Z (n+1) ω - Z n ω
            by_cases h : ω ∈ A n
            · have hs := hAb n ω h
              have hx := (hC (M+n) ω).trans (le_abs_self C)
              have hsx := hSX (M+n) ω
              have hb : S (M+n+1) ω ^ 2 ≤ B := by
                have hab : |S (M+n+1) ω| ≤ 1 + |C| := by
                  rw [hsx]
                  exact (abs_add_le _ _).trans (add_le_add hs hx)
                dsimp [B]
                nlinarith [sq_abs (S (M+n+1) ω), abs_nonneg (S (M+n+1) ω), abs_nonneg C]
              by_cases hh : ω ∈ A (n+1)
              · simp only [U, V, Set.indicator_of_mem h, Z, if_pos h, if_pos hh]
                have he : M+(n+1) = M+n+1 := by omega
                rw [he, hsx]
                nlinarith
              · simp only [U, V, Set.indicator_of_mem h, Z, if_pos h, if_neg hh]
                rw [hsx] at hb
                nlinarith
            · have hh : ω ∉ A (n+1) := fun hh => h (hAs n hh)
              simp [U, V, Z, h, hh]
          have hp : P.real T ≤ P.real (A n) := measureReal_mono (hAT n)
          exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (hlower.trans hupper)
        have hsum : ∀ n, ∑ i ∈ Finset.range n, a₁ * γ (M+i+1)^2 * P.real T ≤ B := by
          intro n
          have ht : (∑ i ∈ Finset.range n, a₁ * γ (M+i+1)^2 * P.real T) ≤
              (∫ ω, Z n ω ∂P) - ∫ ω, Z 0 ω ∂P := by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ]
              linarith [hstep n]
          have hu : (∫ ω, Z n ω ∂P) ≤ B := by
            calc
              _ ≤ ∫ ω, B ∂P := integral_mono (hZi n) (integrable_const _) (fun ω => (hZb n ω).2)
              _ = B := by simp
          have hl : 0 ≤ ∫ ω, Z 0 ω ∂P := integral_nonneg (fun ω => (hZb 0 ω).1)
          linarith
        have hsumm : Summable (fun i => (a₁ * P.real T) * γ (M+i+1)^2) := by
          apply summable_of_sum_range_le (c := B) (fun n => by positivity)
          intro n
          convert hsum n using 1 <;> congr 1 <;> ext i <;> ring
        have hpzero : P.real T = 0 := by
          by_contra hp
          have hs : Summable (fun i => γ (M+i+1)^2) :=
            (summable_mul_left_iff (mul_ne_zero ha₁.ne' hp)).1 hsumm
          apply hγ
          apply (summable_nat_add_iff M).1
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs
        exact (measureReal_eq_zero_iff).1 hpzero
      have hcover : {ω | Tendsto (fun n => S n ω) atTop (nhds 0)} ⊆
          ⋃ k : ℕ, {ω | ∀ n : ℕ, |S (N₀+k+n) ω| ≤ 1} := by
        intro ω hω
        have he : ∀ᶠ n in atTop, |S n ω| < 1 := by
          simpa [Real.dist_eq] using (Metric.tendsto_atTop.1 hω 1 (by norm_num))
        obtain ⟨K, hK⟩ := eventually_atTop.1 he
        exact Set.mem_iUnion.2 ⟨K, fun n => (hK (N₀+K+n) (by omega)).le⟩
      apply measure_mono_null hcover
      apply measure_iUnion_null
      intro k
      exact hzero (N₀+k) (by omega)
