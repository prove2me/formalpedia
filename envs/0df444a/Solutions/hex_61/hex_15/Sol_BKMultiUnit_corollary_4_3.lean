-- Prove2me | solution 1 for BKMultiUnit.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:56:29.014919+00:00
-- url     : https://prove2.me/submissions/fe73c673-6d9b-46c3-a4a0-ab78605bc827

import Theorems.hex_74.hex_41.Thm_BKMultiUnit_theorem_4_2

open BKMultiUnit MeasureTheory Filter Set
open scoped Topology ENNReal

private lemma cc_mono (m n : ℕ) (C : Set (Measure ℝ)) : Monotone (compComplexity m n C) := by
  intro x y hxy
  unfold compComplexity
  refine le_iInf fun k => le_iInf fun hk => ?_
  refine iInf₂_le k (fun μ hμ => ?_)
  exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hxy) _) (hk μ hμ)

private lemma at_full (m : ℕ → ℕ) (C : Set (Measure ℝ)) (L : ℝ → ℝ)
    (hc : Continuous L)
    (hh : ∀ γ ∈ Ioo (0:ℝ) 1, HasAsymptoticCC (fun n => compComplexity (m n) n C γ) (L γ))
    (c : ℝ) (hlt : c < L 1) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c*n) ≤ (compComplexity (m n) n C 1 : ℝ≥0∞) := by
  have hnear : ∀ᶠ γ in 𝓝[<] (1:ℝ), c < L γ :=
    (hc.continuousAt.continuousWithinAt.tendsto).eventually_const_lt hlt
  have hpos : ∀ᶠ γ in 𝓝[<] (1:ℝ), 0 < γ := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  obtain ⟨γ, h1, h0, hl⟩ := (hnear.and (hpos.and self_mem_nhdsWithin)).exists
  have hγ := hh γ ⟨h0,hl⟩
  filter_upwards [hγ.1,hγ.2.eventually_const_lt h1,eventually_gt_atTop (0:ℕ)] with n hn hc' hn'
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hnle := ENNReal.ofReal_le_ofReal ((lt_div_iff₀ hnpos).mp hc').le
  calc
    _ ≤ ((compComplexity (m n) n C γ).toNat : ℝ≥0∞) := by simpa using hnle
    _ = ((compComplexity (m n) n C γ : ℕ∞) : ℝ≥0∞) := by
      exact congrArg ENat.toENNReal (ENat.natCast_toNat hn)
    _ ≤ _ := ENat.toENNReal_mono (cc_mono _ _ _ hl.le)

theorem solution (α : ℝ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1, ∀ c : ℝ,
      c < max (α * (lam / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
          (if (1 - lam) ^ (1 / lam) ≤ α then 1 else 0) →
        ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * n) ≤ ((compComplexity ⌈α * n⌉₊ n (lambdaRegClass lam) 1 : ℕ∞) : ℝ≥0∞)) ∧
    (∀ c : ℝ,
      c < max (α * Real.exp (1 / (Real.exp 1 * α)) - 1) 0 *
          (if 1 / Real.exp 1 ≤ α then 1 else 0) →
        ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * n) ≤ ((compComplexity ⌈α * n⌉₊ n (lambdaRegClass 0) 1 : ℕ∞) : ℝ≥0∞)) := by
  constructor
  · intro lam hl c hc
    let L (γ : ℝ) := max (α * (lam * γ / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
        (if (1 - lam) ^ (1 / lam) ≤ α then (1:ℝ) else 0)
    apply at_full _ _ L _ _ c (by simpa [L] using hc)
    · dsimp [L]
      have hp : 0 ≤ 1 / lam := one_div_nonneg.mpr hl.1.le
      fun_prop (disch := positivity)
    · intro γ hγ
      exact (theorem_4_2 α γ hα hγ).1 lam hl
  · intro c hc
    let L (γ : ℝ) := max (α * Real.exp (γ / (Real.exp 1 * α)) - 1) 0 *
        (if 1 / Real.exp 1 ≤ α then (1:ℝ) else 0)
    apply at_full _ _ L _ _ c hc
    · dsimp [L]; fun_prop
    · intro γ hγ
      exact (theorem_4_2 α γ hα hγ).2.1
