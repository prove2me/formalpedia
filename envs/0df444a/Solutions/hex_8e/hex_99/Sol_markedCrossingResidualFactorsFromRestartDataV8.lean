-- Prove2me | solution 1 for markedCrossingResidualFactorsFromRestartDataV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:33:26.400146+00:00
-- url     : https://prove2.me/submissions/d81b1e20-d962-45f8-a50c-8a24b96a4b1a

import Theorems.hex_2a.hex_2e.Thm_iidExponentialClockOvershootWithPathTestsV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Process.Basic
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω I E Y : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (M n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < M n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (S : Nat → Set ((Nat → NNReal) × (I → E))) (hS : ∀ n, MeasurableSet (S n))
    (s : NNReal) (residual : Ω → NNReal) (hRes : Measurable residual)
    (next : Ω → Y) (hNext : Measurable next)
    (decode : Nat → ((Nat → NNReal) × (I → E)) → Y) (hDecode : ∀ n, Measurable (decode n))
    (hR : ∀ n w, ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n →
      (∑ j ∈ Finset.range n, M j w) ≤ s → s < (∑ j ∈ Finset.range (n+1), M j w) →
      residual w = (∑ j ∈ Finset.range (n+1), M j w) - s)
    (hD : ∀ n w, ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n →
      (∑ j ∈ Finset.range n, M j w) ≤ s → s < (∑ j ∈ Finset.range (n+1), M j w) →
      next w = decode n ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w))) :
    let D (n : Nat) : Set Ω :=
      {w | ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n ∧
        (∑ j ∈ Finset.range n, M j w) ≤ s ∧ s < (∑ j ∈ Finset.range (n+1), M j w)}
    Measure.map (fun w => (residual w,next w)) (P.restrict (⋃ n, D n)) =
      ν.prod (Measure.map next (P.restrict (⋃ n, D n))) := by
  dsimp only
  let A := (Nat → NNReal) × (I → E)
  let past (n : Nat) (w : Ω) : A :=
    ((fun j => if j = n then (0 : NNReal) else M j w),(fun t => X t w))
  let D (n : Nat) : Set Ω :=
    {w | past n w ∈ S n ∧ (∑ j ∈ Finset.range n, M j w) ≤ s ∧
      s < (∑ j ∈ Finset.range (n+1), M j w)}
  let C := ⋃ n, D n
  let pair (w : Ω) := (residual w,next w)
  have hp : Measurable pair := hRes.prodMk hNext
  change Measure.map pair (P.restrict C) = ν.prod (Measure.map next (P.restrict C))
  apply Measure.ext_prod
  intro R B hR' hB
  let S' (n : Nat) : Set A := S n ∩ (decode n) ⁻¹' B
  have hS' (n : Nat) : MeasurableSet (S' n) := (hS n).inter (hDecode n hB)
  let D' (n : Nat) : Set Ω :=
    {w | past n w ∈ S' n ∧ (∑ j ∈ Finset.range n, M j w) ≤ s ∧
      s < (∑ j ∈ Finset.range (n+1), M j w)}
  have hUU : (⋃ n, D' n) = next ⁻¹' B ∩ C := by
    ext w
    constructor
    · intro hw
      obtain ⟨n,hs',hlo,hhi⟩ := Set.mem_iUnion.mp hw
      have hdec := hD n w hs'.1 hlo hhi
      refine ⟨?_,Set.mem_iUnion.mpr ⟨n,hs'.1,hlo,hhi⟩⟩
      change next w ∈ B
      rw [hdec]
      exact hs'.2
    · rintro ⟨hw,hC⟩
      obtain ⟨n,hs,hlo,hhi⟩ := Set.mem_iUnion.mp hC
      have hdec := hD n w hs hlo hhi
      change next w ∈ B at hw
      rw [hdec] at hw
      exact Set.mem_iUnion.mpr ⟨n,⟨hs,hw⟩,hlo,hhi⟩
  have h := iidExponentialClockOvershootWithPathTestsV8 P M X hM hX hIID hPath ν hν rate hExp
    S' hS' s residual hRes (fun n w hs' hlo hhi => hR n w hs'.1 hlo hhi)
  change Measure.map residual (P.restrict (⋃ n, D' n)) = (P (⋃ n, D' n)) • ν at h
  have hEval := congrArg (fun m : Measure NNReal => m R) h
  change (Measure.map residual (P.restrict (⋃ n, D' n))) R = _ at hEval
  rw [hUU,Measure.map_apply hRes hR',Measure.restrict_apply (hRes hR'),
    Measure.smul_apply,smul_eq_mul] at hEval
  rw [Measure.map_apply hp (hR'.prod hB),Measure.restrict_apply (hp (hR'.prod hB)),
    Measure.prod_prod,Measure.map_apply hNext hB,Measure.restrict_apply (hNext hB)]
  have he : pair ⁻¹' (R ×ˢ B) ∩ C = residual ⁻¹' R ∩ (next ⁻¹' B ∩ C) := by
    ext w
    exact and_assoc
  rw [he,hEval,mul_comm]

