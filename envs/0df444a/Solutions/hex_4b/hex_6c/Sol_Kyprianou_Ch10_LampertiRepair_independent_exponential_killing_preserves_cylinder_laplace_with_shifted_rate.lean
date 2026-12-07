-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.independent_exponential_killing_preserves_cylinder_laplace_with_shifted_rate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:24:26.705921+00:00
-- url     : https://prove2.me/submissions/fb060722-5057-4609-9e81-137882dff31f

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem killed_past_cylinder_on_survival {Ω ξ β ι : Type}
    (H : ℝ≥0 → Ω → β) (k : ξ → ℝ≥0∞) (dead : β)
    (a : ℝ≥0) (t : ι → ℝ≥0) (ht : ∀ i, t i ≤ a)
    (B : Set (ι → β)) :
    let C := {p : Ω × ξ | (fun i => if (t i : ℝ≥0∞) < k p.2 then H (t i) p.1 else dead) ∈ B}
    ∀ s : ℝ≥0, a ≤ s →
      C ∩ {p : Ω × ξ | (s : ℝ≥0∞) < k p.2} =
        {w : Ω | (fun i => H (t i) w) ∈ B} ×ˢ {z : ξ | (s : ℝ≥0∞) < k z} := by
  dsimp only
  intro s hs
  ext p
  rcases p with ⟨w,z⟩
  change _ ∧ ((s : ℝ≥0∞) < k z) ↔ _ ∧ ((s : ℝ≥0∞) < k z)
  apply and_congr_left
  intro h
  have E : (fun i => if (t i : ℝ≥0∞) < k z then H (t i) w else dead) =
      fun i => H (t i) w := funext fun i =>
    if_pos ((ENNReal.coe_le_coe.mpr ((ht i).trans hs)).trans_lt h)
  simpa only [Set.mem_setOf_eq, E]

theorem solution {Ω ξ β ι : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (P : Measure Ω) (Q : Measure ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (H : ℝ≥0 → Ω → β) (k : ξ → ℝ≥0∞) (dead : β)
    (a b : ℝ≥0) (hab : a ≤ b) (t : ι → ℝ≥0) (ht : ∀ i, t i ≤ a)
    (B : Set (ι → β)) (f : ℝ≥0 → Ω → ℝ) (ψ κ : ℝ)
    (hk : Measurable k)
    (hC : MeasurableSet {p : Ω × ξ |
      (fun i => if (t i : ℝ≥0∞) < k p.2 then H (t i) p.1 else dead) ∈ B})
    (hKill : ∀ s : ℝ≥0, (Q {z | (s : ℝ≥0∞) < k z}).toReal = Real.exp (-(κ * (s : ℝ))))
    (hUnkilled : (∫ w in {w | (fun i => H (t i) w) ∈ B}, f b w ∂P) =
      Real.exp (ψ * ((b : ℝ) - a)) * ∫ w in {w | (fun i => H (t i) w) ∈ B}, f a w ∂P) :
    let C := {p : Ω × ξ | (fun i => if (t i : ℝ≥0∞) < k p.2 then H (t i) p.1 else dead) ∈ B}
    (∫ p in C, (if (b : ℝ≥0∞) < k p.2 then f b p.1 else 0) ∂(P.prod Q)) =
      Real.exp ((ψ - κ) * ((b : ℝ)-a)) *
        ∫ p in C, (if (a : ℝ≥0∞) < k p.2 then f a p.1 else 0) ∂(P.prod Q) := by
  let C := {p : Ω × ξ | (fun i => if (t i : ℝ≥0∞) < k p.2 then H (t i) p.1 else dead) ∈ B}
  let E := {w : Ω | (fun i => H (t i) w) ∈ B}
  let J (s : ℝ≥0) := {z : ξ | (s : ℝ≥0∞) < k z}
  have e (s : ℝ≥0) (hs : a ≤ s) :
      (∫ p in C, (if (s : ℝ≥0∞) < k p.2 then f s p.1 else 0) ∂(P.prod Q)) =
        (∫ w in E, f s w ∂P) * Real.exp (-(κ * (s : ℝ))) := by
    let V := {p : Ω × ξ | (s : ℝ≥0∞) < k p.2}
    have hV : MeasurableSet V := measurableSet_lt measurable_const (hk.comp measurable_snd)
    have hE : V ∩ C = E ×ˢ J s := by
      rw [inter_comm]
      exact killed_past_cylinder_on_survival H k dead a t ht B s hs
    have eqI : (fun p : Ω × ξ => if (s : ℝ≥0∞) < k p.2 then f s p.1 else 0) =
        V.indicator (fun p => f s p.1) := by
      funext p
      by_cases hp : p ∈ V
      · rw [if_pos (show (s : ℝ≥0∞) < k p.2 from hp),indicator_of_mem hp]
      · rw [if_neg (show ¬(s : ℝ≥0∞) < k p.2 from hp),indicator_of_notMem hp]
    rw [eqI]
    rw [integral_indicator hV,Measure.restrict_restrict hV,hE]
    simpa only [mul_one,integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ, J,hKill] using
      (setIntegral_prod_mul (μ := P) (ν := Q) (f s) (fun _ : ξ => (1:ℝ)) E (J s))
  change (∫ p in C, (if (b : ℝ≥0∞) < k p.2 then f b p.1 else 0) ∂(P.prod Q)) = _
  change (∫ w in E, f b w ∂P) =
    Real.exp (ψ * ((b : ℝ)-a)) * ∫ w in E, f a w ∂P at hUnkilled
  rw [e b hab,e a le_rfl,hUnkilled]
  have hψ : Real.exp (ψ * ((b : ℝ)-a)) * Real.exp (-(κ * (b : ℝ))) =
      Real.exp ((ψ - κ) * ((b : ℝ)-a)) * Real.exp (-(κ * (a : ℝ))) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  linear_combination (∫ w in E, f a w ∂P) * hψ
