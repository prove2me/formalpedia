-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumReflectionResetsAtNewMinimumV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:45:55.84383+00:00
-- url     : https://prove2.me/submissions/e0cb27d7-c368-4df1-b05d-8adf9299608c

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (x : ℝ) (r : ℝ≥0)
    (hB : ∀ t : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = f s})
    (hmin : ∀ s : ℝ≥0, s ≤ r → f r ≤ f s) (hrx : f r ≤ -x) :
    ∀ t : ℝ≥0, reflectAtInf (fun s (_ : Unit) => f s) x (r+t) () =
      reflectAtInf (fun s (_ : Unit) => f (r+s) - f r) 0 t () := by
  intro t
  let S : Set ℝ := {y | ∃ s : ℝ≥0, s ≤ r+t ∧ y = f s}
  let T : Set ℝ := {y | ∃ s : ℝ≥0, s ≤ t ∧ y = f (r+s) - f r}
  have hSB : BddBelow S := hB _
  have hST (s : ℝ≥0) (hs : s ≤ t) : f (r+s) ∈ S :=
    ⟨r+s, add_le_add le_rfl hs, rfl⟩
  have hrS : f r ∈ S := ⟨r, le_add_of_nonneg_right (zero_le : 0 ≤ t), rfl⟩
  have h0T : (0 : ℝ) ∈ T := by
    refine ⟨0, zero_le, ?_⟩
    simp
  have hTB : BddBelow T := by
    obtain ⟨b, hb⟩ := hSB
    refine ⟨b - f r, ?_⟩
    rintro z ⟨s, hs, rfl⟩
    exact sub_le_sub_right (hb (hST s hs)) _
  have hT0 : sInf T ≤ 0 := csInf_le hTB h0T
  have hSx : sInf S ≤ -x := (csInf_le hSB hrS).trans hrx
  have hInf : sInf S = f r + sInf T := by
    apply le_antisymm
    · have hAux : sInf S - f r ≤ sInf T := by
        apply le_csInf ⟨0, h0T⟩
        rintro z ⟨s, hs, rfl⟩
        exact sub_le_sub_right (csInf_le hSB (hST s hs)) _
      linarith
    · apply le_csInf ⟨f r, hrS⟩
      rintro z ⟨s, hs, rfl⟩
      by_cases hsr : s ≤ r
      · have hm := hmin s hsr
        linarith
      · have hrs : r ≤ s := (lt_of_not_ge hsr).le
        let u : ℝ≥0 := s-r
        have hu : u ≤ t := (tsub_le_iff_right).2 (by simpa only [add_comm] using hs)
        have hu' : r+u = s := add_tsub_cancel_of_le hrs
        have he : f s - f r ∈ T := ⟨u, hu, by rw [hu']⟩
        have hi := csInf_le hTB he
        linarith
  change f (r+t) - min (sInf S) (-x) =
      (f (r+t) - f r) - min (sInf T) (-0)
  rw [neg_zero, min_eq_left hSx, min_eq_left hT0, hInf]
  ring
