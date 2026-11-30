-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.runningMaximumTranslationAtContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:18:48.213466+00:00
-- url     : https://prove2.me/submissions/876d538e-8ff7-4444-a189-4a19e3e4cee4

import Mathlib
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Kyprianou.Ch06
open scoped NNReal
set_option autoImplicit false

/-- At a maximum contact, the later running maximum is the old maximum plus
the running maximum of the restarted path. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (T : NNReal)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hT : X T w = runningMaximum X T w) (u : NNReal) :
    runningMaximum X (T+u) w =
      X T w + runningMaximum (fun r z => X (T+r) z-X T z) u w := by
  let A := (fun r : NNReal => X r w) '' Icc 0 (T+u)
  let B := (fun r : NNReal => X (T+r) w-X T w) '' Icc 0 u
  have hA : BddAbove A := hB _
  have hBb : BddAbove B := by
    obtain ⟨b,hb⟩ := hA
    refine ⟨b-X T w,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact sub_le_sub_right (hb ⟨T+r,⟨zero_le,add_le_add_right hr.2 T⟩,rfl⟩) _
  have hAn : A.Nonempty := ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
  have hBn : B.Nonempty := ⟨X (T+0) w-X T w,0,⟨le_rfl,zero_le⟩,rfl⟩
  have hzero : 0 ≤ sSup B := by
    have hh := le_csSup hBb (show X (T+0) w-X T w ∈ B from
      ⟨0,⟨le_rfl,zero_le⟩,rfl⟩)
    simpa using hh
  change sSup A = X T w+sSup B
  apply le_antisymm
  · apply csSup_le hAn
    rintro _ ⟨r,hr,rfl⟩
    by_cases h : r ≤ T
    · have hh := le_csSup (hB T) (show X r w ∈ (fun r => X r w) '' Icc 0 T from
        ⟨r,⟨zero_le,h⟩,rfl⟩)
      rw [← show runningMaximum X T w = sSup ((fun r => X r w) '' Icc 0 T) from rfl,← hT] at hh
      linarith
    · have htr : T ≤ r := (le_of_not_ge h)
      have hru : r-T ≤ u := tsub_le_iff_right.mpr (by simpa [add_comm] using hr.2)
      have hh := le_csSup hBb (show X (T+(r-T)) w-X T w ∈ B from
        ⟨r-T,⟨zero_le,hru⟩,rfl⟩)
      rw [add_comm T,tsub_add_cancel_of_le htr] at hh
      linarith
  · have hh : sSup B ≤ sSup A-X T w := by
      apply csSup_le hBn
      rintro _ ⟨r,hr,rfl⟩
      exact sub_le_sub_right (le_csSup hA ⟨T+r,⟨zero_le,add_le_add_right hr.2 T⟩,rfl⟩) _
    linarith
