-- Prove2me | solution 1 for Noba2021.Bridges.stoppedFirstMarkPathValueSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:18:05.104307+00:00
-- url     : https://prove2.me/submissions/fd829d29-2425-417c-8299-fc87403e8d2c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fb.hex_1e.Thm_Noba2021_Bridges_twoSidedExitSplitAtFirstMark
import Theorems.hex_0e.hex_65.Thm_Noba2021_Bridges_discountAtSumOfTimes
import Mathlib
open MeasureTheory Set Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (p : ℝ≥0 → ℝ) (q a : ℝ)
    (hR : ∀ t, ContinuousWithinAt p (Ici t) t)
    (τ : WithTop ℝ≥0) (upperExit : Bool) :
    let U (f : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => f t) a ()
    let D (f : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => f t) 0 ()
    let s := τ.untopD 0
    let p' (t : ℝ≥0) := p (s+t)
    let E (f : ℝ≥0 → ℝ) :=
      if upperExit then (if U f < D f then disc q (U f) else 0)
      else (if D f < U f then disc q (D f) else 0)
    E p = (if min (U p) (D p) < τ then E p else 0)+
      (if τ ≤ min (U p) (D p) then disc q τ else 0)*E p' := by
  let U (f : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => f t) a ()
  let D (f : ℝ≥0 → ℝ) := firstBelow (fun t (_ : Unit) => f t) 0 ()
  let s := τ.untopD 0
  let p' (t : ℝ≥0) := p (s+t)
  let E (f : ℝ≥0 → ℝ) :=
    if upperExit then (if U f < D f then disc q (U f) else 0)
    else (if D f < U f then disc q (D f) else 0)
  change E p = (if min (U p) (D p) < τ then E p else 0)+
    (if τ ≤ min (U p) (D p) then disc q τ else 0)*E p'
  by_cases h : min (U p) (D p) < τ
  · simp [h,not_le_of_gt h]
  · have h' := le_of_not_gt h
    rw [if_neg h,if_pos h',zero_add]
    by_cases hτ : τ = ⊤
    · have hp : min (U p) (D p)=⊤ := top_unique (hτ ▸ h')
      have hu : U p=⊤ := top_unique (hp ▸ min_le_left (U p) (D p))
      have hd : D p=⊤ := top_unique (hp ▸ min_le_right (U p) (D p))
      cases upperExit <;> simp [E,hτ,hu,hd,disc]
    · have hτ' : τ=(s:WithTop ℝ≥0) := by
        obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hτ
        simp only [s,← ht,WithTop.untopD_coe]
      have hB := Noba2021.Bridges.twoSidedExitSplitAtFirstMark p p q a s (fun _ _ => rfl) (hR s)
      have hCut : ¬min (U p) (D p) < (s:WithTop ℝ≥0) := hτ' ▸ h
      rw [hτ']
      dsimp only at hB
      rw [if_neg hCut] at hB
      cases upperExit
      · exact congrArg Prod.snd hB
      · exact congrArg Prod.fst hB
