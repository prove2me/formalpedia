-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedPositiveLastExit_split_atLowerPassageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:25:27.828063+00:00
-- url     : https://prove2.me/submissions/77f5e1c7-857f-4aee-8c7c-a279a8ddbae2

import Theorems.hex_9d.hex_0e.Thm_Kyprianou_Ch08_StageB_p2m810_no_downcrossing_last_exit_zero
import Theorems.hex_f4.hex_53.Thm_Kyprianou_Ch08_StageB_p2m810_last_exit_after_finite_downcrossing
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (q y : ℝ) (w : Ω)
    (hL : lastExitShifted X y w ≠ ⊤) :
    discountedPositiveLastExit X q y w =
      WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y+X (t+s) w) ()))
        (tauMinus (shifted X y) 0 w) := by
  cases hτ : tauMinus (shifted X y) 0 w with
  | top =>
    have hz := p2m810_no_downcrossing_last_exit_zero (fun s => X s w) y hτ
    change lastExitShifted X y w = 0 at hz
    simp [discountedPositiveLastExit, hz]
  | coe t =>
    obtain ⟨l,hl⟩ := WithTop.ne_top_iff_exists.mp hL
    have hLast : lastExitShifted X y w = (l : WithTop ℝ≥0) := hl.symm
    obtain ⟨htl,hSplit⟩ := p2m810_last_exit_after_finite_downcrossing Ω X w y t l hτ hLast
    let S : Set (WithTop ℝ≥0) := {v | ∃ s : ℝ≥0, 0 < s ∧
      (s : WithTop ℝ≥0) = v ∧ shifted X y s w < 0}
    have hs : S.Nonempty := by
      by_contra hne
      have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have ht : tauMinus (shifted X y) 0 w = ⊤ := by
        change sInf S = ⊤
        rw [he, sInf_empty]
      rw [hτ] at ht
      exact WithTop.coe_ne_top ht
    obtain ⟨_,s,hs,rfl,hn⟩ := hs
    have hsL : (s : WithTop ℝ≥0) ≤ lastExitShifted X y w :=
      le_sSup (show (s : WithTop ℝ≥0) ∈ S from ⟨s,hs,rfl,hn⟩)
    have hlp : (0 : WithTop ℝ≥0) < lastExitShifted X y w :=
      (WithTop.coe_lt_coe.mpr hs).trans_le hsL
    rw [discountedPositiveLastExit, if_pos hlp, hLast]
    dsimp only [WithTop.recTopCoe]
    rw [hSplit]
    simp only [discountedAt, NNReal.coe_sub htl, ← Real.exp_add]
    congr 1
    ring
