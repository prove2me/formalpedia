-- Prove2me | solution 1 for Mata2024.Bridges.rawObservedLeftLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:37:10.031944+00:00
-- url     : https://prove2.me/submissions/66876d4e-1d53-41f2-9221-e7a6aea98809

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (g : ℝ≥0×U → ℝ) (hg : Measurable g) :
    ∃ ℓ : ℝ×U → ℝ, Measurable ℓ ∧
      ∀ (u : U) (B : StieltjesFunction ℝ),
        (∀ t : ℝ≥0, B t = g (t,u)) → (∀ t < 0, B t = 0) →
        ∀ t : ℝ, ℓ (t,u) = Function.leftLim B t := by
  let G (z : ℝ×U) := if 0 ≤ z.1 then g (z.1.toNNReal,z.2) else 0
  have hm : Measurable G :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (hg.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)) measurable_const
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let p (n : ℕ) (z : ℝ×U) := G (z.1-d n,z.2)
  have hp (n : ℕ) : Measurable (p n) :=
    hm.comp ((measurable_fst.sub_const _).prodMk measurable_snd)
  let ℓ (z : ℝ×U) := limUnder atTop (fun n => p n z)
  have hℓ : Measurable ℓ := (StronglyMeasurable.limUnder
    (l := atTop) (fun n => (hp n).stronglyMeasurable)).measurable
  refine ⟨ℓ,hℓ,?_⟩
  intro u B hB h0 t
  have hG (s : ℝ) : G (s,u) = B s := by
    by_cases hs : 0 ≤ s
    · simp only [G,if_pos hs]
      have h := hB s.toNNReal
      rwa [Real.coe_toNNReal _ hs,eq_comm] at h
    · rw [show G (s,u) = 0 by simp [G,hs],h0 s (lt_of_not_ge hs)]
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => t-d n) atTop (𝓝[Iio t] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => ?_)⟩
    · simpa only [sub_zero] using tendsto_const_nhds.sub hd
    · change t - d n < t
      exact sub_lt_self _ (by dsimp [d]; positivity)
  have H := ((B.mono.tendsto_leftLim t).comp ht).limUnder_eq
  simpa only [ℓ,p,hG,Function.comp_def] using H
