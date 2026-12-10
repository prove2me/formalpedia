-- Prove2me | solution 1 for Mata2024.Bridges.rawDyadicPathEvaluator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:43:45.48069+00:00
-- url     : https://prove2.me/submissions/31aae7a1-c8ba-4430-98a3-4c4a033fe2fe

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (f : ℕ → ℕ → U → ℝ)
    (hf : ∀ k j, Measurable (f k j)) :
    ∃ G : ℝ≥0×U → ℝ, Measurable G ∧
      ∀ (u : U) (Y : ℝ≥0 → ℝ),
        (∀ k j : ℕ, f k j u = Y ((j:ℝ≥0)/(2:ℝ≥0)^k)) →
        (∀ t, ContinuousWithinAt Y (Ici t) t) → ∀ t, G (t,u) = Y t := by
  let d (k j : ℕ) := (j:ℝ≥0)/(2:ℝ≥0)^k
  let C (k : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^k)
  let F (k : ℕ) (z : ℝ≥0×U) := f k (C k z.1) z.2
  have hmF (k : ℕ) : Measurable (F k) := by
    have hc : Measurable (C k) := Nat.measurable_ceil.comp (measurable_coe_nnreal_real.mul_const _)
    have hq : Measurable (fun z : ℕ×U => f k z.1 z.2) :=
      measurable_from_prod_countable_right (hf k)
    exact hq.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  let G (z : ℝ≥0×U) := limUnder atTop (fun k => F k z)
  have hmG : Measurable G := (StronglyMeasurable.limUnder (l := atTop)
    (fun k => (hmF k).stronglyMeasurable)).measurable
  refine ⟨G,hmG,?_⟩
  intro u Y hY hr t
  have hge (k : ℕ) : t ≤ d k (C k t) := by
    unfold d C
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_ceil ((t:ℝ)*(2:ℝ)^k)
  have hT : Tendsto (fun k => d k (C k t)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t,
      Eventually.of_forall hge⟩
  have H := ((hr t).tendsto.comp hT).limUnder_eq
  simpa only [G,F,← hY,Function.comp_def,d] using H
