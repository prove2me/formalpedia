-- Prove2me | solution 1 for RobustTechReg.ae_event_rightCont
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:06:24.1325+00:00
-- url     : https://prove2.me/submissions/e01ec457-5500-4c0c-835e-0d492ab9e0ab

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace Aug

variable {L : TechSpace}

/-- **Right-continuity of the augmentation.** If `i` is approached from the right by levels, and
the event `A` agrees a.s. with an `F_j`-event for every level `j > i`, then `A` agrees a.s. with an
`F_i`-event (for a right-continuous filtration `F`). -/
theorem ae_event_rightCont {Ω : Type*} [m0 : MeasurableSpace Ω]
    (F : Filtration L.Lvl m0) (hF : IsRightContinuous F) (P : Measure Ω) (i : L.Lvl)
    (hacc : ∀ ε : ℝ, 0 < ε → ∃ j : L.Lvl, i < j ∧ (j : ℝ) < i + ε) (A : Set Ω)
    (hA : ∀ j : L.Lvl, i < j → ∃ B : Set Ω, MeasurableSet[F j] B ∧ A =ᵐ[P] B) :
    ∃ B : Set Ω, MeasurableSet[F i] B ∧ A =ᵐ[P] B := by
  classical
  have hj : ∀ n : ℕ, ∃ j : L.Lvl, i < j ∧ (j : ℝ) < i + 1 / ((n : ℝ) + 1) := fun n =>
    hacc _ (by positivity)
  choose j hji hjε using hj
  choose B hBm hBe using fun n => hA (j n) (hji n)
  set C : ℕ → Set Ω := fun k => ⋃ n ≥ k, B n with hC
  set Bl : Set Ω := ⋂ k, C k with hBl
  refine ⟨Bl, ?_, ?_⟩
  · refine hF i _ ?_
    refine MeasurableSpace.measurableSet_iInf.2 fun ε => MeasurableSpace.measurableSet_iInf.2
      fun hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hKε : 1 / ((K : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hK
      nlinarith
    have hBl : Bl = ⋂ k : ℕ, C (k + K) := by
      ext ω
      simp only [Bl, C, mem_iInter, mem_iUnion, exists_prop]
      constructor
      · intro h k; exact h (k + K)
      · intro h k
        obtain ⟨n, hn, hB⟩ := h k
        exact ⟨n, le_trans (Nat.le_add_right k K) hn, hB⟩
    rw [hBl]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => MeasurableSet.iUnion
      fun hn => ?_
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      have : (K : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left K k).trans hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine (le_iSup₂ (f := fun (l' : L.Lvl) (_ : i ≤ l' ∧ (l' : ℝ) < i + ε) => F l') (j n)
      ⟨(hji n).le, by linarith [hjε n]⟩) _ (hBm n)
  · have hall : ∀ᵐ ω ∂P, ∀ n, (ω ∈ A ↔ ω ∈ B n) :=
      ae_all_iff.2 fun n => (hBe n).mem_iff
    filter_upwards [hall] with ω hω
    show (ω ∈ A) = (ω ∈ Bl)
    apply propext
    simp only [Bl, C, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · intro h k; exact ⟨k, le_rfl, (hω k).1 h⟩
    · intro h
      obtain ⟨n, -, hn⟩ := h 0
      exact (hω n).2 hn

end Aug

end RobustTechReg

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (hF : IsRightContinuous F) (P : Measure Ω)
    (i : L.Lvl) (hacc : ∀ ε : ℝ, 0 < ε → ∃ j : L.Lvl, i < j ∧ (j : ℝ) < i + ε) (A : Set Ω)
    (hA : ∀ j : L.Lvl, i < j → ∃ B : Set Ω, MeasurableSet[F j] B ∧ A =ᵐ[P] B) :
    ∃ B : Set Ω, MeasurableSet[F i] B ∧ A =ᵐ[P] B :=
  Aug.ae_event_rightCont F hF P i hacc A hA
