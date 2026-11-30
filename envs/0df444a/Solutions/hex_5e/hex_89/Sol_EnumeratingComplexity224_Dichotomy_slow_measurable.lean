-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.slow_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:57:19.505893+00:00
-- url     : https://prove2.me/submissions/1f88b746-ef4c-41bf-8037-358b9a3c371c

import Theorems.hex_d7.hex_37.Thm_EnumeratingComplexity224_Dichotomy_stageOutput_congr
import Definitions.hex_fc.hex_8a.Def_EnumeratingComplexity224_Dichotomy_Process

open EnumeratingComplexity224.Dichotomy MeasureTheory

namespace EC224B

theorem meas_prefix (t : ℕ) (P : Word → Prop) : MeasurableSet {w : Tape | P (tapePrefix w t)} := by
  classical
  let g : Tape → (Fin t → Bool) := fun w i => w i
  have hg : Measurable g := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  let h : (Fin t → Bool) → Word := fun v =>
    (List.range t).map (fun i => if hi : i < t then v ⟨i, hi⟩ else false)
  have heq : ∀ w : Tape, tapePrefix w t = h (g w) := by
    intro w
    unfold tapePrefix
    apply List.map_congr_left
    intro i hi
    simp [List.mem_range.mp hi, g]
  have : {w : Tape | P (tapePrefix w t)} = g ⁻¹' {v | P (h v)} := by
    ext w; simp [heq w]
  rw [this]
  exact hg (Set.toFinite _).measurableSet

theorem meas_exact (A : ℕ → ℕ → Set Tape) (hA : ∀ n t, MeasurableSet (A n t)) (S : Set ℕ) :
    MeasurableSet {w : Tape | {n | ∃ t, w ∈ A n t} = S} := by
  classical
  have : {w : Tape | {n | ∃ t, w ∈ A n t} = S} =
      ⋂ n, (if n ∈ S then ⋃ t, A n t else (⋃ t, A n t)ᶜ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h n
      split_ifs with hn
      · rw [← h] at hn; exact Set.mem_iUnion.2 hn
      · intro hw; apply hn; rw [← h]; exact Set.mem_iUnion.1 hw
    · intro h
      ext n
      have hn := h n
      split_ifs at hn with hnS
      · simpa [hnS] using Set.mem_iUnion.1 hn
      · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hn
        simp [hnS, hn]
  rw [this]
  refine MeasurableSet.iInter (fun n => ?_)
  split_ifs
  · exact MeasurableSet.iUnion (fun t => hA n t)
  · exact (MeasurableSet.iUnion (fun t => hA n t)).compl

theorem extend_prefix' (w : Tape) (t i : ℕ) (hi : i < t) :
    EnumeratingComplexity224.Dichotomy.extend (tapePrefix w t) i = w i := by
  simp [EnumeratingComplexity224.Dichotomy.extend, tapePrefix, hi]

end EC224B

open EC224B

theorem solution (m p : Machine) :
    (∀ (k l : ℕ) (S : Set ℕ), MeasurableSet {w | slowOutput m p k l w = S}) ∧
    (∀ (y : Word) (S : Set ℕ), MeasurableSet {w | enumerated p [] y w = S}) := by
  constructor
  · intro k l S
    exact meas_exact (fun n t => {w | n ∈ position (lookup (tapePrefix w t) (history m p k l t))})
      (fun n t => meas_prefix t (fun u => n ∈ position (lookup u (history m p k l t)))) S
  · intro y S
    have hA : ∀ n t, MeasurableSet {w : Tape | n ∈ stageOutput p [] y w t} := by
      intro n t
      have : {w : Tape | n ∈ stageOutput p [] y w t} =
          {w : Tape | n ∈ stageOutput p [] y
            (EnumeratingComplexity224.Dichotomy.extend (tapePrefix w t)) t} := by
        ext w
        simp only [Set.mem_ofPred_eq]
        rw [stageOutput_congr p [] y _ w t (fun i hi => extend_prefix' w t i hi)]
      rw [this]
      exact meas_prefix t (fun u => n ∈ stageOutput p [] y
        (EnumeratingComplexity224.Dichotomy.extend u) t)
    exact meas_exact (fun n t => {w | n ∈ stageOutput p [] y w t}) hA S
