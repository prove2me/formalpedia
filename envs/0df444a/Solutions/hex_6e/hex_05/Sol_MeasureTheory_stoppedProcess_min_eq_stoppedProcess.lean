-- Prove2me | solution 1 for MeasureTheory.stoppedProcess_min_eq_stoppedProcess
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:00:11.933053+00:00
-- url     : https://prove2.me/submissions/c772bc24-185c-49a9-ac96-70eaf86ae952

import Mathlib

open MeasureTheory

set_option autoImplicit false

theorem solution {ι Ω E : Type*} [Nonempty ι] [LinearOrder ι]
    (X : ι → Ω → E) (τ : Ω → WithTop ι) {i j : ι} (hij : i ≤ j) :
    stoppedProcess X (fun ω ↦ min j (τ ω)) i = stoppedProcess X τ i := by funext ω; simp only [MeasureTheory.stoppedProcess]; rw [← min_assoc, min_eq_left (WithTop.coe_le_coe.mpr hij)]

