-- Prove2me | solution 1 for Young.Hybrid.smoothGP_mono
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:38:05.112127+00:00
-- url     : https://prove2.me/submissions/9419d1c4-46f1-481a-89c5-8b10dfa07dfd

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The conductor split `S ≤ S_∞ − S_{≤Y}` (Young's Section 5.2)

Write `q = r_k q'` with `r_k ∣ k^∞` the `k`-smooth part of `q` and `(q', k) = 1`
(`kPart`, `kCompl`). For `ψ mod qk` Young measures the size `cond_{q'}(ψ) · r_k`, where
`cond_{q'}(ψ) = (cond ψ, q')` is the conductor of the `q'`-component of `ψ` (`charSize`).
For primitive `ψ` this is `q`. Since `w(q/Q) = 0` unless `q > Q/4`, for `Y ≤ Q/4` the
primitive characters all have size `> Y`, so

`S ≤ S_{>Y} = S_∞ − S_{≤Y}` (`smoothSum_le_sub`),

where `S_∞` sums over all `ψ mod qk` and `S_{≤Y}` over those of size `≤ Y`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

































end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

open scoped Classical in
/-- `S_P ≤ S_{P'}` when `P ⊆ P'` on the moduli `q > Q/4` that `w` sees. -/
theorem solution (w : YWeight) {k : ℕ}
    {P P' : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop} {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ q : ℕ, Q / 4 < q → ∀ ψ, P q ψ → P' q ψ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    smoothGP w P Q T N α t ≤ smoothGP w P' Q T N α t := by
  unfold smoothGP
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ ↦ ?_) (w.nonneg _)
  by_cases hq : Q / 4 < q
  · refine mul_le_mul_of_nonneg_left ?_ (w.nonneg _)
    refine sum_le_sum_of_subset_of_nonneg (fun ψ hψ ↦ ?_) fun ψ _ _ ↦
      mul_nonneg (by positivity) (sq_nonneg _)
    rw [mem_filter] at hψ ⊢
    exact ⟨hψ.1, h q hq ψ hψ.2⟩
  · have : w.w (q / Q) = 0 := by
      by_contra h0
      have := (w.supp _ h0).1
      rw [lt_div_iff₀ hQ] at this
      exact hq (by linarith)
    simp [this]
