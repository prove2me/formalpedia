-- Prove2me | solution 1 for Mata2024.Bridges.rightContinuousJointEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:40:12.497314+00:00
-- url     : https://prove2.me/submissions/5db12b54-3ba9-485e-9c24-f0efc9a7e78f

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hM : ∀ t, Measurable (X t))
    (hC : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2) := by
  let C (k : ℕ) (t : ℝ≥0) := Nat.ceil ((t : ℝ)*(2 : ℝ)^k)
  let u (k : ℕ) (j : ℕ) := (j : ℝ≥0)/(2 : ℝ≥0)^k
  let F (k : ℕ) (z : ℝ≥0 × Ω) := X (u k (C k z.1)) z.2
  have hm (k : ℕ) : Measurable (F k) := by
    have hc : Measurable (C k) := by
      exact Nat.measurable_ceil.comp (measurable_coe_nnreal_real.mul_const _)
    have hq : Measurable (fun p : ℕ × Ω => X (u k p.1) p.2) :=
      measurable_from_prod_countable_right (fun j => hM (u k j))
    exact hq.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  apply measurable_of_tendsto_metrizable hm
  rw [tendsto_pi_nhds]
  intro z
  have hs (k : ℕ) : z.1 ≤ u k (C k z.1) := by
    unfold u C
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_ceil ((z.1 : ℝ)*(2 : ℝ)^k)
  have ht : Tendsto (fun k => u k (C k z.1)) atTop (𝓝[Ici z.1] z.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto z.1,
      Eventually.of_forall hs⟩
  exact (hC z.2 z.1).tendsto.comp ht
