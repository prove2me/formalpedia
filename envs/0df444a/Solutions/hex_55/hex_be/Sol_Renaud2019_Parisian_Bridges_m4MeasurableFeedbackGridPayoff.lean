-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4MeasurableFeedbackGridPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:55:13.058117+00:00
-- url     : https://prove2.me/submissions/9725e44f-7386-48f9-bca8-6052e45db97d

import Theorems.hex_4f.hex_64.Thm_Renaud2019_Parisian_Bridges_m4JointPolicyOccupationWeight
import Theorems.hex_e7.hex_55.Thm_Renaud2019_Parisian_Bridges_m4FeedbackGridActionMeasurable
import Theorems.hex_c5.hex_b8.Thm_Renaud2019_Parisian_Bridges_measurablePathEvaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import Mathlib.MeasureTheory.Group.Arithmetic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- A chosen finite-grid Borel feedback rule gives a measurable payout
functional of the coordinate increment path. Only here, for a
deliberately chosen lower-bound policy, is a path-only restart used. -/
theorem solution (h : ℝ≥0) (n : ℕ) (x p q : ℝ)
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, Measurable (a i))
    (hFund : ∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) :
    let g (i : ℕ) := (i:ℝ≥0)*h
    let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0
      (fun i b => b+a i (x+f (g i)-b))
    let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (x+f (g i)-B f i)
    let D (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        G f = ∑ i : Fin n, ENNReal.ofReal (d i f)*ENNReal.ofReal (Real.exp
          (-q*(g i:ℝ)-p*(negativeOccupation (fun t (_ : Unit) => x+f t-D t f) (g i) ()).toReal)) := by
  dsimp only
  let g (i : ℕ) := (i:ℝ≥0)*h
  let B (f : ℝ≥0 → ℝ) : ℕ → ℝ := Nat.rec 0 (fun i b => b+a i (x+f (g i)-b))
  let d (i : ℕ) (f : ℝ≥0 → ℝ) := a i (x+f (g i)-B f i)
  let D (t : ℝ≥0) (f : ℝ≥0 → ℝ) := ∑ i : Fin n, if g i < t then d i f else 0
  let Ω := ℝ≥0 → ℝ
  obtain ⟨e,he,hE⟩ := Bridges.measurablePathEvaluation
  have hd (i : ℕ) : Measurable (d i) := by
    have H := Bridges.m4FeedbackGridActionMeasurable (fun _ => (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      monotone_const (fun k (f : ℝ≥0 → ℝ) => x+f (g k))
      (fun k => measurable_const.add (measurable_pi_apply (g k))) a ha hFund
    let B' : ℕ → (ℝ≥0 → ℝ) → ℝ :=
      Nat.rec (fun _ => 0) (fun k b f => b f+a k (x+f (g k)-b f))
    have HB (n : ℕ) (f : ℝ≥0 → ℝ) : B f n = B' n f := by
      induction n with
      | zero => rfl
      | succ k ih =>
        change B f k + a k (x+f (g k)-B f k) =
          B' k f + a k (x+f (g k)-B' k f)
        rw [ih]
    rw [show d i = (fun f => a i (x+f (g i)-B' i f)) from
      funext (fun f => by change a i (x+f (g i)-B f i) = _; rw [HB i f])]
    exact (H.1 i).2
  have hD : Measurable (Function.uncurry D) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((hd i).comp measurable_snd) measurable_const
  let U (t : ℝ≥0) (f : Ω) := x+e (t,f)-D t f
  have hU : Measurable (Function.uncurry U) := (measurable_const.add he).sub hD
  let W (t : ℝ≥0) (f : Ω) := ENNReal.ofReal (Real.exp
    (-q*(t:ℝ)-p*(negativeOccupation U t f).toReal))
  have hW := Bridges.m4JointPolicyOccupationWeight U hU p q
  let G (f : Ω) := ∑ i : Fin n, ENNReal.ofReal (d i f)*W (g i) f
  refine ⟨G,?_,?_⟩
  · apply Finset.measurable_sum
    intro i _
    exact (hd i).ennreal_ofReal.mul (hW.comp (measurable_const.prodMk measurable_id))
  · intro f hf
    apply Finset.sum_congr rfl
    intro i _
    have hEq : negativeOccupation U (g i) f =
        negativeOccupation (fun t (_ : Unit) => x+f t-D t f) (g i) () := by
      unfold negativeOccupation
      congr 1
      ext t
      simp only [U,hE f hf,Set.mem_ofPred_eq]
    simp only [W,hEq,d,D,B,g]
