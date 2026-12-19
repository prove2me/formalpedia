-- Prove2me | solution 1 for InterviewSched.lemma_25
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:20.691729+00:00
-- url     : https://prove2.me/submissions/d4580026-f9d4-4b9f-a558-56169648102d

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

open Classical MeasureTheory InterviewSched
open scoped ENNReal

variable {n m : ℕ} {I : Instance n m} {ω : ValueTable n m}

noncomputable section

private def law : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Set.Icc 0 1), ⟨by simp [Real.volume_Icc]⟩⟩

private theorem mean : (∫ x, x ∂(law : Measure ℝ)) = 1 / 2 := by
  change (∫ x in Set.Icc (0 : ℝ) 1, x) = 1 / 2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private theorem median :
    (law : Measure ℝ) {x | (∫ y, y ∂(law : Measure ℝ)) < x} = 1 / 2 := by
  rw [mean]
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioi (1 / 2)) = 1 / 2
  rw [Measure.restrict_apply measurableSet_Ioi,
    show Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 by
      ext x; simp; intros; linarith,
    Real.volume_Ioc]
  norm_num [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos]

private theorem atomless (x : ℝ) : (law : Measure ℝ) {x} = 0 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) {x} = 0
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private theorem supp : (law : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc 0 1)ᶜ = 0
  simp [Measure.restrict_apply]

private def market : Instance 2 2 where
  F := fun _ _ => law
  G := fun _ _ => law
  two_le_n := le_rfl
  two_le_m := le_rfl
  bound := 1
  F_support := fun _ _ => supp
  G_support := fun _ _ => supp
  F_noAtoms := fun _ _ => atomless
  G_noAtoms := fun _ _ => atomless
  F_median := fun _ _ => median
  G_median := fun _ _ => median

private theorem valV (i j : Fin 2) : market.V i j = 1 / 2 := mean
private theorem valU (i j : Fin 2) : market.U i j = 1 / 2 := mean

private def table : ValueTable 2 2 := (fun _ _ => 1 / 2, fun _ _ => 1 / 2)
private def s1 : State 2 2 := ⟨Matching.empty, {(0, 0)}, ∅⟩
private def s2 : State 2 2 := ⟨acceptInto Matching.empty 0 0, {(0, 0)}, ∅⟩
private def s3 : State 2 2 := ⟨s2.μ, {(1, 1), (0, 0)}, ∅⟩
private def s4 : State 2 2 := ⟨acceptInto s2.μ 1 1, s3.Z, ∅⟩

private theorem fin2 : List.finRange 2 = [0, 1] := by decide

private theorem event0 : step market table State.empty = some (⟨0, 0, Act.interview⟩, s1) := by
  simp [step, selectApplicant, IsActive, pickPosition, vZ, uZ, posVal, partner,
    fin2, valV, valU, State.empty, s1, Matching.empty]

private theorem event1 : step market table s1 = some (⟨0, 0, Act.proposalAccepted⟩, s2) := by
  simp [step, selectApplicant, IsActive, pickPosition, vZ, uZ, posVal, partner,
    fin2, valV, s2, s1, Matching.empty, table]

private theorem event2 : step market table s2 = some (⟨1, 1, Act.interview⟩, s3) := by
  simp [step, selectApplicant, IsActive, pickPosition, vZ, uZ, posVal, partner,
    fin2, valV, valU, s3, s2, acceptInto, Matching.empty, table]

private theorem event3 : step market table s3 = some (⟨1, 1, Act.proposalAccepted⟩, s4) := by
  simp [step, selectApplicant, IsActive, pickPosition, vZ, uZ, posVal, partner,
    fin2, valV, valU, s4, s3, s2, acceptInto, Matching.empty, table]

private theorem event4 : step market table s4 = none := by
  simp [step, selectApplicant, IsActive, fin2, s4, s3, s2, acceptInto, Matching.empty]

private theorem stop (t : ℕ) : alg1Trace market table (4 + t) = s4 := by
  unfold alg1Trace
  induction t with
  | zero => simp [stateAt, event0, event1, event2, event3]
  | succ t ih => rw [← Nat.add_assoc, stateAt, ih, event4]

private theorem happy : Alg1HappyApplicants market table 2 := by
  intro t i h
  have h' : appCount (alg1Trace market table t).Z i ≠ 2 := by
    by_cases ht : t < 4
    · interval_cases t <;> fin_cases i <;>
        simp only [alg1Trace, stateAt, event0, event1, event2] <;> decide
    · rw [show t = 4 + (t - 4) by omega, stop]
      fin_cases i <;> decide
  exact (h' h).elim

private theorem early : BeforeT0 (alg1T0 market table 2) 2 := by
  intro t ht
  unfold alg1T0 transition at ht
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp ht
  have he := List.find?_some hq
  by_contra h
  have hq' : q ≤ 1 := by omega
  interval_cases q <;> simp only [stateAt, event0] at he <;>
    simp [unmatchedPositions, State.empty, s1, partner, Matching.empty, fin2] at he

theorem solution : ¬ (∀ {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m + 1) (ω : ValueTable n m) (hD : Alg1HappyApplicants I ω k),
    ∀ t (e : StepInfo n m), alg1Info I ω t = some e → BeforeT0 (alg1T0 I ω k) t →
      e.IsProposal → LikesApp I ω (alg1Trace I ω (t - 1)).Z e.app e.pos) := by
  intro hall
  have he : alg1Info market table 2 = some ⟨0, 0, Act.proposalAccepted⟩ := by
    simp [alg1Info, iterInfo, stateAt, event0, event1]
  have hI : market.BilaterallyExAnteEquiv := ⟨⟨_, valV⟩, ⟨_, valU⟩⟩
  have hl := hall market hI le_rfl 2 (by decide) (by decide) table happy 2 _ he early (Or.inr rfl)
  have := hl.2
  simp [valV, table] at this
