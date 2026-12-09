-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4RationalFeedbackSelection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:47:23.011224+00:00
-- url     : https://prove2.me/submissions/adfa5a9b-5f97-4b01-b466-458d8bd38b38

import Theorems.hex_3a.hex_89.Thm_Renaud2019_Parisian_Bridges_m4MeasurableBellmanEpsilonAction
import Theorems.hex_00.hex_e8.Thm_Renaud2019_Parisian_Bridges_m4RationalBellmanAction
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Each finite Bellman step can be ε-maximised with a single Borel
feedback rule, permitting a genuine transported lower-bound policy. -/
theorem solution (C : ℝ → ℝ≥0∞) (hC : Monotone C) (hCm : Measurable C)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤)
    (hFin : ∀ x, (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (x-d)) ≠ ⊤) :
    ∃ a : ℝ → ℝ, Measurable a ∧ ∀ x, (0 ≤ a x ∧ a x ≤ max 0 x) ∧
      (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (x-d)) ≤
        ENNReal.ofReal (a x)+C (x-a x)+ε := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat ℚ
  let F (i : ℕ) (x : ℝ) := ENNReal.ofReal (e i:ℝ) + C (x-(e i:ℝ))
  let K (i : ℕ) (x : ℝ) := 0 ≤ (e i:ℝ) ∧ (e i:ℝ) ≤ max 0 x
  have hF (i : ℕ) : Measurable (F i) :=
    measurable_const.add (hCm.comp (measurable_id.sub_const _))
  have hK (i : ℕ) : MeasurableSet {x | K i x} :=
    (show MeasurableSet {x : ℝ | 0 ≤ (e i:ℝ)} by by_cases h : 0 ≤ (e i:ℝ) <;> simp [h]).inter
      (measurableSet_le measurable_const (measurable_const.max measurable_id))
  have h0 (x : ℝ) : ∃ i, K i x := by
    obtain ⟨i,hi⟩ := he 0
    exact ⟨i,by simp [K,hi]⟩
  have hSup (x : ℝ) : (⨆ i : ℕ, if K i x then F i x else 0) =
      (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (x-d)) :=
    (he.iSup_comp (fun d : ℚ => if 0 ≤ (d:ℝ) ∧ (d:ℝ) ≤ max 0 x then
      ENNReal.ofReal (d:ℝ)+C (x-(d:ℝ)) else 0)).trans
        ((Renaud2019.Parisian.Bridges.m4RationalBellmanAction C hC hCm).2.2 x)
  have hSupC (x : ℝ) :
      (⨆ i : ℕ, @ite ℝ≥0∞ (K i x) (Classical.propDecidable (K i x)) (F i x) 0) =
      (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C (x-d)) := by
    calc
      _ = (⨆ i : ℕ, if K i x then F i x else 0) := by
        apply iSup_congr
        intro i
        by_cases hi : K i x
        · simp only [if_pos hi]
        · simp only [if_neg hi]
      _ = _ := hSup x
  obtain ⟨j,hj,hsel⟩ := Renaud2019.Parisian.Bridges.m4MeasurableBellmanEpsilonAction F K hF hK h0 ε hε hε'
    (fun x => by rw [hSupC x]; exact hFin x)
  let a (x : ℝ) := (e (j x):ℝ)
  have ha : Measurable a := (measurable_of_countable (fun i : ℕ => (e i:ℝ))).comp hj
  refine ⟨a,ha,fun x => ⟨(hsel x).1,?_⟩⟩
  rw [← hSupC x]
  exact (hsel x).2
