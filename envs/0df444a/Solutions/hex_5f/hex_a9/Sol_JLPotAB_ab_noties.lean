-- Prove2me | solution 1 for JLPotAB.ab_noties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:25.922778+00:00
-- url     : https://prove2.me/submissions/45eec21a-397a-4c1e-9f0b-3bac20268462

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB

open MeasureTheory Set

namespace ANAux

theorem pi_update {N : ℕ} {X : Type*} [MeasurableSpace X] (μ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (w : Fin N) (f : (Fin N → X) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ y, f y ∂(Measure.pi μ) = ∫⁻ q, ∫⁻ y, f (Function.update y w q) ∂(Measure.pi μ) ∂(μ w) := by
  have hupd : Measurable (fun p : (Fin N → X) × X => Function.update p.1 w p.2) :=
    measurable_update'
  have hg : Measurable (fun y => ∫⁻ q, f (Function.update y w q) ∂(μ w)) :=
    (hf.comp hupd).lintegral_prod_right'
  have key : ∫⁻ y, f y ∂(Measure.pi μ) =
      ∫⁻ y, (∫⁻ q, f (Function.update y w q) ∂(μ w)) ∂(Measure.pi μ) := by
    refine lintegral_eq_of_lmarginal_eq {w} hf hg ?_
    funext x
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [Function.update_idem]
    rw [lintegral_const, measure_univ, mul_one]
  rw [key, lintegral_lintegral_swap]
  exact (hf.comp hupd).aemeasurable

theorem pair_null {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : JLPot.Reg μ g V)
    (w k : Fin (n + 1)) (hwk : w ≠ k) :
    Measure.pi μ {y | g < (y w).2 ∧ (y w).2 = (y k).2} = 0 := by
  have := h.prob
  set S : Set (Fin (n + 1) → ℝ × ℝ) := {y | g < (y w).2 ∧ (y w).2 = (y k).2} with hS
  have hSm : MeasurableSet S := by
    have hw : Measurable (fun y : Fin (n + 1) → ℝ × ℝ => (y w).2) :=
      measurable_snd.comp (measurable_pi_apply w)
    have hk : Measurable (fun y : Fin (n + 1) → ℝ × ℝ => (y k).2) :=
      measurable_snd.comp (measurable_pi_apply k)
    exact (measurableSet_lt measurable_const hw).inter (measurableSet_eq_fun hw hk)
  have hf : Measurable (S.indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator hSm
  have e : Measure.pi μ S = ∫⁻ y, S.indicator (fun _ => (1 : ENNReal)) y ∂(Measure.pi μ) :=
    (lintegral_indicator_one hSm).symm
  have hU : Measurable (fun p : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) => Function.update p.2 k p.1) :=
    (measurable_update' (a := k)).comp measurable_swap
  have hF : Measurable (Function.uncurry fun (q : ℝ × ℝ) (y : Fin (n + 1) → ℝ × ℝ) =>
      S.indicator (fun _ => (1 : ENNReal)) (Function.update y k q)) := hf.comp hU
  rw [e, pi_update μ k _ hf, lintegral_lintegral_swap hF.aemeasurable]
  have hinner : ∀ y : Fin (n + 1) → ℝ × ℝ,
      ∫⁻ q, S.indicator (fun _ => (1 : ENNReal)) (Function.update y k q) ∂(μ k) = 0 := by
    intro y
    have hset : (fun q => S.indicator (fun _ => (1 : ENNReal)) (Function.update y k q)) =
        {q : ℝ × ℝ | g < (y w).2 ∧ (y w).2 = q.2}.indicator (fun _ => 1) := by
      funext q
      simp only [Set.indicator, hS, Set.mem_setOf_eq, Function.update_of_ne hwk,
        Function.update_self]
    rw [hset]
    have hTm : MeasurableSet {q : ℝ × ℝ | g < (y w).2 ∧ (y w).2 = q.2} := by
      by_cases hg : g < (y w).2
      · simp only [hg, true_and]
        exact measurableSet_eq_fun measurable_const measurable_snd
      · simp [hg]
    have e2 : ∫⁻ q, {q : ℝ × ℝ | g < (y w).2 ∧ (y w).2 = q.2}.indicator (fun _ => (1 : ENNReal)) q
        ∂(μ k) = μ k {q : ℝ × ℝ | g < (y w).2 ∧ (y w).2 = q.2} := lintegral_indicator_one hTm
    rw [e2]
    by_cases hg : g < (y w).2
    · have := h.noatom k (y w).2 hg
      refine measure_mono_null ?_ this
      intro q hq
      simp only [Set.mem_setOf_eq] at hq ⊢
      exact hq.2.symm
    · simp [hg]
  simp only [hinner, lintegral_zero]

end ANAux

theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : JLPot.Reg μ g V) :
    ∀ᵐ y ∂(Measure.pi μ), ∀ w k, g < (y w).2 → (y w).2 = (y k).2 → w = k := by
  rw [ae_all_iff]
  intro w
  rw [ae_all_iff]
  intro k
  by_cases hwk : w = k
  · exact Filter.Eventually.of_forall (fun _ _ _ => hwk)
  · rw [ae_iff]
    refine measure_mono_null ?_ (ANAux.pair_null μ g V h w k hwk)
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    exact ⟨by_contra fun h1 => hy (fun h1' => absurd h1' h1),
      by_contra fun h2 => hy (fun _ h2' => absurd h2' h2)⟩
