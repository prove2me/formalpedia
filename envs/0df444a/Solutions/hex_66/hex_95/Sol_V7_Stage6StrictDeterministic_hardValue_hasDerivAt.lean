-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardValue_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:19.456877+00:00
-- url     : https://prove2.me/submissions/a2e6867a-ba67-4575-b42e-6b68428ff79a

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_08.hex_14.Thm_V7_Stage6StrictDeterministic_hardValue_of_le
import Theorems.hex_2a.hex_5f.Thm_V7_Stage6StrictDeterministic_hardValue_of_middle
import Theorems.hex_70.hex_c9.Thm_V7_Stage6StrictDeterministic_hardValue_of_right
import Theorems.hex_75.hex_45.Thm_V7_Stage6StrictDeterministic_hardSlope_of_le
import Theorems.hex_c4.hex_b6.Thm_V7_Stage6StrictDeterministic_hardSlope_of_middle
import Theorems.hex_f6.hex_3b.Thm_V7_Stage6StrictDeterministic_hardSlope_of_right
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil


section
set_option autoImplicit true
namespace V7.Stage6StrictDeterministic
private theorem left_hasDerivAt (eps z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -(2 * eps) * y) (-(2 * eps)) z := by
  simpa using (hasDerivAt_id z).const_mul (-(2 * eps))
private theorem middle_hasDerivAt {eps H z : ℝ} (hH : H ≠ 0) :
    HasDerivAt
      (fun y : ℝ ↦ -(2 * eps) * y +
        ((2 * eps) / (2 * H)) * (y - H) ^ 2)
      ((2 * eps) * (z / H - 2)) z := by
  have hlin := left_hasDerivAt eps z
  have hsub : HasDerivAt (fun y : ℝ ↦ y - H) 1 z :=
    (hasDerivAt_id z).sub_const H
  have hsq := hsub.pow 2
  have hquad := hsq.const_mul ((2 * eps) / (2 * H))
  have hsum0 := hlin.add hquad
  have hsum1 : HasDerivAt
      (((fun u : ℝ ↦ -(2 * eps) * u) +
        (fun u : ℝ ↦ ((2 * eps) / (2 * H)) * (u - H) ^ 2)) : ℝ → ℝ)
      (-(2 * eps) +
        ((2 * eps) / (2 * H)) * ((2 : ℝ) * (z - H))) z := by
    apply hsum0.congr_deriv
    norm_num
  have heq : ∀ᶠ y in nhds z,
      (fun u : ℝ ↦ -(2 * eps) * u +
        ((2 * eps) / (2 * H)) * (u - H) ^ 2) y =
      (((fun u : ℝ ↦ -(2 * eps) * u) +
        (fun u : ℝ ↦ ((2 * eps) / (2 * H)) * (u - H) ^ 2)) : ℝ → ℝ) y := by
    filter_upwards [] with y
    rfl
  have hsum := hsum1.congr_of_eventuallyEq heq
  apply hsum.congr_deriv
  field_simp [hH]
  ring
private theorem right_hasDerivAt (eps H z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (2 * eps) * y - 4 * (2 * eps) * H)
      (2 * eps) z := by
  simpa using (((hasDerivAt_id z).const_mul (2 * eps)).sub_const
    (4 * (2 * eps) * H))
end V7.Stage6StrictDeterministic
end

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (hH : 0 < H) (z : ℝ) :
    HasDerivAt (hardValue eps H) (hardSlope eps H z) z := by
  have hH0 : H ≠ 0 := ne_of_gt hH
  rcases lt_trichotomy z H with hzH | hzEq | hHz
  · have heq : ∀ᶠ y in nhds z,
        hardValue eps H y = (fun u : ℝ ↦ -(2 * eps) * u) y := by
      filter_upwards [Iio_mem_nhds hzH] with y hy
      exact hardValue_of_le hy.le
    have hslope : hardSlope eps H z = -(2 * eps) := hardSlope_of_le hzH.le
    rw [hslope]
    exact (left_hasDerivAt eps z).congr_of_eventuallyEq heq
  · subst z
    have hleft : HasDerivWithinAt (hardValue eps H) (-(2 * eps))
        (Set.Iic H) H := by
      refine (left_hasDerivAt eps H).hasDerivWithinAt.congr_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
      intro y hy
      exact hardValue_of_le hy
    have hmiddle : HasDerivWithinAt (hardValue eps H) (-(2 * eps))
        (Set.Ici H ∩ Set.Iic (3 * H)) H := by
      have hpoly : HasDerivWithinAt
          (fun y : ℝ ↦ -(2 * eps) * y +
            ((2 * eps) / (2 * H)) * (y - H) ^ 2)
          ((2 * eps) * (H / H - 2))
          (Set.Ici H ∩ Set.Iic (3 * H)) H :=
        (middle_hasDerivAt (eps := eps) (z := H) hH0).hasDerivWithinAt
      have hderiv : (2 * eps) * (H / H - 2) = -(2 * eps) := by
        field_simp
        ring
      rw [hderiv] at hpoly
      refine hpoly.congr_of_mem ?_
        ⟨Set.mem_Ici.mpr le_rfl, Set.mem_Iic.mpr (by linarith)⟩
      intro y hy
      by_cases hyH : y = H
      · subst y
        simp [hardValue, hH.le]
      · exact hardValue_of_middle (lt_of_le_of_ne hy.1 (Ne.symm hyH)) hy.2
    have hu := hleft.union hmiddle
    have hset : Set.Iic H ∪ (Set.Ici H ∩ Set.Iic (3 * H)) = Set.Iic (3 * H) := by
      ext y
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Ici]
      constructor
      · rintro (hy | hy)
        · linarith
        · exact hy.2
      · intro hy
        by_cases hyH : y ≤ H
        · exact Or.inl hyH
        · exact Or.inr ⟨le_of_not_ge hyH, hy⟩
    rw [hset] at hu
    have hfull := hu.hasDerivAt (Iic_mem_nhds (by linarith : H < 3 * H))
    rw [hardSlope_of_le (eps := eps) (H := H) le_rfl]
    exact hfull
  · rcases lt_trichotomy z (3 * H) with hz3 | hz3eq | h3z
    · have heq : ∀ᶠ y in nhds z,
          hardValue eps H y = (fun u : ℝ ↦ -(2 * eps) * u +
            ((2 * eps) / (2 * H)) * (u - H) ^ 2) y := by
        filter_upwards [Ioi_mem_nhds hHz, Iio_mem_nhds hz3] with y hyH hy3
        exact hardValue_of_middle hyH hy3.le
      rw [hardSlope_of_middle hHz hz3.le]
      exact (middle_hasDerivAt (eps := eps) (z := z) hH0).congr_of_eventuallyEq heq
    · subst z
      have hmiddle : HasDerivWithinAt (hardValue eps H) (2 * eps)
          (Set.Ici H ∩ Set.Iic (3 * H)) (3 * H) := by
        have hpoly : HasDerivWithinAt
            (fun y : ℝ ↦ -(2 * eps) * y +
              ((2 * eps) / (2 * H)) * (y - H) ^ 2)
            ((2 * eps) * ((3 * H) / H - 2))
            (Set.Ici H ∩ Set.Iic (3 * H)) (3 * H) :=
          (middle_hasDerivAt (eps := eps) (z := 3 * H) hH0).hasDerivWithinAt
        have hderiv : (2 * eps) * ((3 * H) / H - 2) = 2 * eps := by
          field_simp
          ring
        rw [hderiv] at hpoly
        refine hpoly.congr_of_mem ?_
          ⟨Set.mem_Ici.mpr (by linarith), Set.mem_Iic.mpr le_rfl⟩
        intro y hy
        by_cases hyH : y = H
        · subst y
          simp [hardValue, hH.le]
        · exact hardValue_of_middle (lt_of_le_of_ne hy.1 (Ne.symm hyH)) hy.2
      have hright : HasDerivWithinAt (hardValue eps H) (2 * eps)
          (Set.Ici (3 * H)) (3 * H) := by
        refine (right_hasDerivAt eps H (3 * H)).hasDerivWithinAt.congr_of_mem ?_
          (Set.mem_Ici.mpr le_rfl)
        intro y hy
        by_cases hy3 : y = 3 * H
        · subst y
          rw [hardValue_of_middle (by linarith : H < 3 * H) le_rfl]
          field_simp [hH0]
          ring
        · exact hardValue_of_right hH.le (lt_of_le_of_ne hy (Ne.symm hy3))
      have hu := hmiddle.union hright
      have hset : (Set.Ici H ∩ Set.Iic (3 * H)) ∪ Set.Ici (3 * H) = Set.Ici H := by
        ext y
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic]
        constructor
        · rintro (hy | hy)
          · exact hy.1
          · linarith
        · intro hy
          by_cases hy3 : y ≤ 3 * H
          · exact Or.inl ⟨hy, hy3⟩
          · exact Or.inr (le_of_not_ge hy3)
      rw [hset] at hu
      have hfull := hu.hasDerivAt (Ici_mem_nhds (by linarith : H < 3 * H))
      have hslope : hardSlope eps H (3 * H) = 2 * eps := by
        rw [hardSlope_of_middle (by linarith : H < 3 * H) le_rfl]
        field_simp [hH0]
        ring
      rw [hslope]
      exact hfull
    · have heq : ∀ᶠ y in nhds z,
          hardValue eps H y =
            (fun u : ℝ ↦ (2 * eps) * u - 4 * (2 * eps) * H) y := by
        filter_upwards [Ioi_mem_nhds h3z] with y hy
        exact hardValue_of_right hH.le hy
      rw [hardSlope_of_right hH.le h3z]
      exact (right_hasDerivAt eps H z).congr_of_eventuallyEq heq
end V7.Stage6StrictDeterministic
