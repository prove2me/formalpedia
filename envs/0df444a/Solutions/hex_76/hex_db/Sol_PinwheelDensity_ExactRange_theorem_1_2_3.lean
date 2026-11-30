-- Prove2me | solution 3 for PinwheelDensity.ExactRange.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:42:57.609886+00:00
-- url     : https://prove2.me/submissions/ae431b71-0ce3-4b4c-a436-bb23d2788d05

import Theorems.hex_ec.hex_7b.Thm_PinwheelDensity_ExactRange_Cover_threshold_of_guarantee
import Theorems.hex_c1.hex_94.Thm_PinwheelDensity_ExactRange_Cover_guarantee_of_covers_F
import Theorems.hex_1f.hex_51.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D1
import Theorems.hex_50.hex_86.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D2
import Theorems.hex_21.hex_85.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D3
import Theorems.hex_8a.hex_ab.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D4
import Theorems.hex_93.hex_0f.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D5
import Theorems.hex_d6.hex_3b.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D6
import Theorems.hex_33.hex_29.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D7
import Theorems.hex_f7.hex_b9.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D8
import Theorems.hex_21.hex_71.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D9
import Theorems.hex_09.hex_7a.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I0
import Theorems.hex_7e.hex_64.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I1
import Theorems.hex_5f.hex_89.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I2
import Theorems.hex_01.hex_bc.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I3
import Theorems.hex_71.hex_73.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I4
import Theorems.hex_74.hex_95.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I5
import Theorems.hex_07.hex_df.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I6
import Theorems.hex_47.hex_34.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I7
import Theorems.hex_74.hex_75.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I8
import Theorems.hex_19.hex_a2.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I9
import Theorems.hex_a9.hex_71.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I10
import Theorems.hex_5e.hex_cf.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I11
import Theorems.hex_24.hex_6a.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I12

set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover.Fin4

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover

theorem inRegion_full' (n a b : ℕ) (d : List ℚ) (hl : d.length = n)
    (hd : ∀ x ∈ d, 0 < x ∧ x ≤ (a : ℚ) / b) : InRegion (fullR n a b) d := by
  unfold InRegion fullR
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hl], ?_⟩
  intro i h1 h2
  simp only [List.get_eq_getElem, List.getElem_replicate]
  have hx := hd d[i] (List.getElem_mem h2)
  refine ⟨?_, ?_⟩
  · unfold QB.Lo; simp only [if_true]; simpa using hx.1
  · unfold QB.Up; simp only [Bool.false_eq_true, if_false]; exact hx.2

theorem inRegion_slice (n a b : ℕ) (lo hi : QB) (L : List ℚ) (hl : L.length = n + 1)
    (hL : ∀ x ∈ L, 0 < x ∧ x ≤ (a : ℚ) / b) (h0 : QB.Lo lo (L.headD 0) ∧ QB.Up hi (L.headD 0)) :
    InRegion ((lo, hi) :: fullR n a b) L := by
  cases L with
  | nil => simp at hl
  | cons x L' =>
    simp only [List.headD_cons] at h0
    refine List.Forall₂.cons h0 (inRegion_full' n a b L' (by simpa using hl) ?_)
    intro y hy; exact hL y (by simp [hy])

theorem recip_recip (L : List ℚ) : ((L.map fun x => 1 / x).map fun x => 1 / x) = L := by
  simp [List.map_map]

theorem hF : ∀ L : List ℚ, L.length = 9 → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x ∧ x ≤ 1 / ((4 : ℕ) : ℚ)) →
      (L.take (9 - 1)).sum ≤ ((17 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) →
      L.sum ≤ ((17 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) + L.headD 0 / 2 →
      RatSchedulable (L.map fun x => 1 / x) := by
  intro L hl hs hL hp hh
  have hmem : Dom.Mem ⟨9, 17, 20, true⟩ L := ⟨hl, hs, fun x hx => (hL x hx).1, by simpa using hp⟩
  have hL' : ∀ x ∈ L, 0 < x ∧ x ≤ ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) := by simpa using hL
  have hx0 : 0 < L.headD 0 ∧ L.headD 0 ≤ 1 / ((4 : ℕ) : ℚ) := by
    cases L with
    | nil => simp at hl
    | cons x t => simpa using hL x (by simp)
  have key : ∀ (lo hi : QB), QB.Lo lo (L.headD 0) → QB.Up hi (L.headD 0) →
      Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((17 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) +
        (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r) ⟨9, 17, 20, true⟩ ((lo, hi) :: fullR 8 1 4) →
      RatSchedulable (L.map fun x => 1 / x) := by
    intro lo hi h1 h2 hc
    have := hc L hmem (inRegion_slice 8 1 4 lo hi L hl hL' ⟨h1, h2⟩)
    beta_reduce at this
    rw [recip_recip] at this
    exact this hh
  set x := L.headD 0 with hxdef
  rcases le_or_gt x ((1 : ℚ) / 10) with hc0 | hc0
  · exact key ⟨0, 1, true⟩ ⟨1, 10, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I0
  rcases le_or_gt x ((3 : ℚ) / 25) with hc1 | hc1
  · exact key ⟨1, 10, true⟩ ⟨3, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I1
  rcases le_or_gt x ((13 : ℚ) / 100) with hc2 | hc2
  · exact key ⟨3, 25, true⟩ ⟨13, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I2
  rcases le_or_gt x ((7 : ℚ) / 50) with hc3 | hc3
  · exact key ⟨13, 100, true⟩ ⟨7, 50, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I3
  rcases lt_or_ge x ((3 : ℚ) / 20) with hc4 | hc4
  · exact key ⟨7, 50, true⟩ ⟨3, 20, true⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I4
  rcases le_or_gt x ((4 : ℚ) / 25) with hc5 | hc5
  · exact key ⟨3, 20, false⟩ ⟨4, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I5
  rcases le_or_gt x ((17 : ℚ) / 100) with hc6 | hc6
  · exact key ⟨4, 25, true⟩ ⟨17, 100, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I6
  rcases le_or_gt x ((9 : ℚ) / 50) with hc7 | hc7
  · exact key ⟨17, 100, true⟩ ⟨9, 50, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I7
  rcases le_or_gt x ((1 : ℚ) / 5) with hc8 | hc8
  · exact key ⟨9, 50, true⟩ ⟨1, 5, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I8
  rcases le_or_gt x ((11 : ℚ) / 50) with hc9 | hc9
  · exact key ⟨1, 5, true⟩ ⟨11, 50, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I9
  rcases le_or_gt x ((6 : ℚ) / 25) with hc10 | hc10
  · exact key ⟨11, 50, true⟩ ⟨6, 25, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I10
  rcases lt_or_ge x ((1 : ℚ) / 4) with hc11 | hc11
  · exact key ⟨6, 25, true⟩ ⟨1, 4, true⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I11
  exact key ⟨1, 4, false⟩ ⟨1, 4, false⟩ (by unfold QB.Lo; norm_num; linarith) (by unfold QB.Up; norm_num; linarith) coverF_m4F9I12

theorem guarantee : Guarantee 4 (17 / 20) := by
  have h := guarantee_of_covers_F 4 17 20 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro n h1 h2
      interval_cases n
      · exact cover_m4D1
      · exact cover_m4D2
      · exact cover_m4D3
      · exact cover_m4D4
      · exact cover_m4D5
      · exact cover_m4D6
      · exact cover_m4D7
      · exact cover_m4D8
      · exact cover_m4D9
    ) hF
  have e : ((17 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) = 17 / 20 := by norm_num
  rw [e] at h
  exact h

end PinwheelDensity.ExactRange.Cover.Fin4

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Guarantee 4 (17 / 20) ∧ G 4 = 17 / 20 ∧ IsGreatest (ThresholdSet 4) (17 / 20) := by
  have hG := Fin4.guarantee
  have hc : c 4 = 17 / 20 := by unfold c; norm_num
  have hG' : Guarantee 4 (c 4) := by rw [hc]; exact hG
  obtain ⟨h1, h2⟩ := threshold_of_guarantee 4 (by norm_num) hG'
  rw [hc] at h1 h2
  refine ⟨hG, ?_, ?_⟩
  · rw [h1]; push_cast; ring
  · convert h2 using 1; push_cast; ring
