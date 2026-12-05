-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.firstZeroReturnClockAsRuinPlusFreshUpcrossing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:19:40.909975+00:00
-- url     : https://prove2.me/submissions/99735b6f-c4d0-4308-ba0b-24484d28ceed

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_07.hex_38.Thm_Kyprianou_Ch08_StageB_firstZeroReturnAsStrictPostRuinUpcrossing
import Mathlib.Data.ENNReal.Operations

open Filter MeasureTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- After a strict ruin jump, the actual first zero clock is the
    initial ruin time plus the strict upward passage clock of the
    actual future increments through the ruin deficit. -/
theorem solution (f ell : ℝ≥0 → ℝ) (r : ℝ≥0) (hr : f r < 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (hDeparture : ∀ t, f t = 0 → ∃ e : ℝ≥0, 0 < e ∧
      ∀ u : ℝ≥0, 0 < u → u < e → 0 < f (t + u))
    (hPrior : ∀ t : ℝ≥0, 0 < t → f t = 0 → r ≤ t) :
    hitNegative (fun t (_ : Unit) => f t) 0 () =
      (r : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => f (r+t) - f r) (-f r) () := by
  have hc := firstZeroReturnAsStrictPostRuinUpcrossing f ell r hr
    hRight hLeft hNoPos hDeparture hPrior
  rw [hitNegative,neg_zero,hc]
  let U : Set ℝ≥0∞ := {t | ∃ u : ℝ≥0, r < u ∧ (u : ℝ≥0∞) = t ∧ 0 < f u}
  let V : Set ℝ≥0∞ := {t | ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) = t ∧ 0 < f (r+u)}
  have hv : tauPlus (fun t (_ : Unit) => f (r+t) - f r) (-f r) () =
      (sInf V : WithTop ℝ≥0) := by
    unfold tauPlus
    congr 1
    ext t
    constructor
    · rintro ⟨u,hu,rfl,hpos⟩
      exact ⟨u,hu,rfl,by linarith⟩
    · rintro ⟨u,hu,rfl,hpos⟩
      exact ⟨u,hu,rfl,by linarith⟩
  rw [hv]
  change sInf U = (r : ℝ≥0∞) + sInf V
  apply le_antisymm
  · rw [ENNReal.add_sInf]
    apply le_iInf₂
    rintro _ ⟨t,ht,rfl,hft⟩
    rw [← ENNReal.coe_add]
    exact sInf_le ⟨r+t,lt_add_of_pos_right _ ht,rfl,hft⟩
  · apply le_sInf
    rintro _ ⟨t,hrt,rfl,hft⟩
    let u := t-r
    have hru : r+u = t := add_tsub_cancel_of_le hrt.le
    have huv : (u : ℝ≥0∞) ∈ V :=
      ⟨u,tsub_pos_iff_lt.mpr hrt,rfl,hru.symm ▸ hft⟩
    calc
      _ ≤ (r : ℝ≥0∞)+(u : ℝ≥0∞) := add_le_add le_rfl (sInf_le huv)
      _ = (t : ℝ≥0∞) := by rw [← ENNReal.coe_add,hru]
