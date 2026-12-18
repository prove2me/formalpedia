-- Prove2me | solution 1 for ProRataUC.Sustain.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:28:58.063484+00:00
-- url     : https://prove2.me/submissions/d8f0bdff-7136-4da5-83d4-3512ab1db630

import Mathlib
import Definitions.hex_65.hex_1c.Def_ProRataUC_Sustain_Setting

open ProRataUC.Sustain

namespace A_PR

variable {M : Type*}

lemma rd_le (s : Setting M) (j : M) (r : ℝ) (ha : 0 ≤ s.lam1 * s.pi1 j)
    (hb : 0 ≤ s.lam2 * s.pi2 j) (hq1 : 0 < s.q1) (hq2 : 0 < s.q2) :
    r * demand s j r ≤ max (min (s.lam1 * s.pi1 j) (s.lam2 * s.pi2 j))
      (max (s.q1 * (s.lam1 * s.pi1 j)) (s.q2 * (s.lam2 * s.pi2 j))) := by
  unfold demand
  split_ifs with h1 h2 h3
  · rw [mul_zero]; exact le_max_of_le_left (le_min ha hb)
  · apply le_max_of_le_right; apply le_max_of_le_left
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2.1 hq1.le
  · apply le_max_of_le_right; apply le_max_of_le_right
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h3.2 hq2.le
  · apply le_max_of_le_left; rw [mul_one]
    apply le_min
    · by_contra h; push Not at h
      by_cases hb' : s.lam2 * s.pi2 j < r
      · exact h1 ⟨h, hb'⟩
      · exact h3 ⟨h, not_lt.1 hb'⟩
    · by_contra h; push Not at h
      by_cases ha' : s.lam1 * s.pi1 j < r
      · exact h1 ⟨ha', h⟩
      · exact h2 ⟨not_lt.1 ha', h⟩

lemma solo_eq (s : Setting M) (j : M) (ha : 0 ≤ s.lam1 * s.pi1 j)
    (hb : 0 ≤ s.lam2 * s.pi2 j) (hq1 : 0 < s.q1) (hq1' : s.q1 < 1) (hq2 : 0 < s.q2)
    (hq2' : s.q2 < 1) :
    soloRevenue s j = max (min (s.lam1 * s.pi1 j) (s.lam2 * s.pi2 j))
      (max (s.q1 * (s.lam1 * s.pi1 j)) (s.q2 * (s.lam2 * s.pi2 j))) := by
  set a := s.lam1 * s.pi1 j
  set b := s.lam2 * s.pi2 j
  have hbdd : BddAbove (Set.range fun r => r * demand s j r) :=
    ⟨_, by rintro _ ⟨r, rfl⟩; exact rd_le s j r ha hb hq1 hq2⟩
  apply le_antisymm
  · exact ciSup_le (fun r => rd_le s j r ha hb hq1 hq2)
  · have dmin : demand s j (min a b) = 1 := by
      unfold demand
      have h1 := min_le_left a b
      have h2 := min_le_right a b
      rw [if_neg (by intro h; linarith [h.1]), if_neg (by intro h; linarith [h.2]),
        if_neg (by intro h; linarith [h.1])]
    have lo1 : min a b ≤ soloRevenue s j := by
      have := le_ciSup hbdd (min a b); rw [dmin, mul_one] at this; exact this
    apply max_le lo1
    rcases lt_trichotomy a b with hab | hab | hab
    · have db : demand s j b = s.q2 := by
        unfold demand
        rw [if_neg (by intro h; linarith [h.2]), if_neg (by intro h; linarith [h.1]),
          if_pos ⟨hab, le_rfl⟩]
      have lo2 : s.q2 * b ≤ soloRevenue s j := by
        have := le_ciSup hbdd b; rw [db, mul_comm] at this; exact this
      have : s.q1 * a ≤ a := by nlinarith
      have : a ≤ min a b := le_min le_rfl hab.le
      exact max_le (by linarith) lo2
    · have : s.q1 * a ≤ min a b := by rw [← hab, min_self]; nlinarith
      have : s.q2 * b ≤ min a b := by rw [hab, min_self]; nlinarith
      exact max_le (by linarith) (by linarith)
    · have da : demand s j a = s.q1 := by
        unfold demand
        rw [if_neg (by intro h; linarith [h.1]), if_pos ⟨le_rfl, hab⟩]
      have lo2 : s.q1 * a ≤ soloRevenue s j := by
        have := le_ciSup hbdd a; rw [da, mul_comm] at this; exact this
      have : s.q2 * b ≤ b := by nlinarith
      have : b ≤ min a b := le_min hab.le le_rfl
      exact max_le lo2 (by linarith)

end A_PR

theorem solution {M : Type*} [Fintype M] (s : Setting M) (hs : s.Standing) (hA : Assumption1 s)
    (hpos : ∀ j, 0 < s.pi1 j) :
    SustainableUC s ↔
      (∀ j ∈ regionX s, s.pi2 j / s.pi1 j ≤ s.q1 / s.q2 * (s.lam1 / (s.lam2 - s.lam1))) ∧
      (∀ j ∈ regionY s, 1 ≤ s.pi2 j / s.pi1 j) ∧
      (∀ j ∈ regionZ s, s.pi2 j / s.pi1 j ≤ s.q1 / (s.lam2 / s.lam1 - s.q2)) := by
  obtain ⟨hl1, hl12, hq1, hq1', hq2, hq2', hq12, hp1n, hp2n, hs1, hs2⟩ := hs
  unfold Assumption1 at hA
  have hl2 : 0 < s.lam2 := by linarith
  -- the user-centric payment
  have hfee : fee s = s.lam1 := by
    unfold fee; rw [hs1, hs2, mul_one, mul_one]; exact min_eq_left hl12.le
  have hpay : ∀ β j, userCentricPay s β j = β * (s.lam1 * (s.q1 * s.pi1 j + s.q2 * s.pi2 j)) := by
    intro β j
    unfold userCentricPay
    rw [hfee, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2, mul_one, mul_one]
    field_simp
  set P : M → ℝ := fun j => s.lam1 * (s.q1 * s.pi1 j + s.q2 * s.pi2 j) with hP
  have hPnn : ∀ j, 0 ≤ P j := fun j => by
    have := hp1n j; have := hp2n j; simp only [hP]; positivity
  -- sustainability reduces to β = 1
  have hsus : SustainableUC s ↔ ∀ j, soloRevenue s j ≤ P j := by
    constructor
    · rintro ⟨β, hβ0, hβ1, h⟩ j
      have := h j; rw [hpay] at this
      have : β * P j ≤ P j := by nlinarith [hPnn j]
      simp only [hP] at this ⊢; linarith
    · intro h; exact ⟨1, zero_le_one, le_rfl, fun j => by rw [hpay, one_mul]; exact h j⟩
  -- per-artist condition
  have hsolo : ∀ j, soloRevenue s j ≤ P j ↔
      (min (s.lam1 * s.pi1 j) (s.lam2 * s.pi2 j) ≤ P j ∧ s.q2 * (s.lam2 * s.pi2 j) ≤ P j) := by
    intro j
    have ha : 0 ≤ s.lam1 * s.pi1 j := mul_nonneg hl1.le (hp1n j)
    have hb : 0 ≤ s.lam2 * s.pi2 j := mul_nonneg hl2.le (hp2n j)
    rw [A_PR.solo_eq s j ha hb hq1 hq1' hq2 hq2', max_le_iff, max_le_iff]
    have : s.q1 * (s.lam1 * s.pi1 j) ≤ P j := by
      have := mul_nonneg hq2.le (hp2n j)
      simp only [hP]; nlinarith
    tauto
  rw [hsus]
  have hden1 : 0 < s.lam2 - s.lam1 := by linarith
  have hden2 : 0 < s.lam2 - s.q2 * s.lam1 := by nlinarith
  have eX : s.q1 / s.q2 * (s.lam1 / (s.lam2 - s.lam1)) = s.q1 * s.lam1 / (s.q2 * (s.lam2 - s.lam1)) := by
    rw [div_mul_div_comm]
  have eZ : s.q1 / (s.lam2 / s.lam1 - s.q2) = s.q1 * s.lam1 / (s.lam2 - s.q2 * s.lam1) := by
    have : s.lam2 / s.lam1 - s.q2 = (s.lam2 - s.q2 * s.lam1) / s.lam1 := by field_simp
    rw [this, div_div_eq_mul_div]
  -- region memberships in multiplied-out form
  have memX : ∀ j, j ∈ regionX s ↔ s.lam1 * s.pi1 j ≤ s.lam2 * s.q2 * s.pi2 j := by
    intro j; simp only [regionX, Set.mem_setOf_eq, Set.mem_Ici]
    rw [div_le_div_iff₀ (by positivity) (hpos j)]; constructor <;> intro h <;> linarith
  have memY : ∀ j, j ∈ regionY s ↔ s.lam1 * s.pi1 j ≤ s.lam2 * s.pi2 j ∧
      s.lam2 * s.q2 * s.pi2 j < s.lam1 * s.pi1 j := by
    intro j; simp only [regionY, Set.mem_setOf_eq, Set.mem_Ico]
    rw [div_le_div_iff₀ hl2 (hpos j), div_lt_div_iff₀ (hpos j) (by positivity)]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have memZ : ∀ j, j ∈ regionZ s ↔ s.q1 * s.lam1 * s.pi1 j ≤ s.lam2 * s.pi2 j ∧
      s.lam2 * s.pi2 j < s.lam1 * s.pi1 j := by
    intro j; simp only [regionZ, Set.mem_setOf_eq, Set.mem_Ico]
    rw [div_le_div_iff₀ hl2 (hpos j), div_lt_div_iff₀ (hpos j) hl2]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have condX : ∀ j, s.pi2 j / s.pi1 j ≤ s.q1 / s.q2 * (s.lam1 / (s.lam2 - s.lam1)) ↔
      s.q2 * (s.lam2 * s.pi2 j) ≤ P j := by
    intro j; rw [eX, div_le_div_iff₀ (hpos j) (by positivity)]; simp only [hP]
    constructor <;> intro h <;> nlinarith
  have condY : ∀ j, 1 ≤ s.pi2 j / s.pi1 j ↔ s.lam1 * s.pi1 j ≤ P j := by
    intro j; rw [one_le_div (hpos j)]; simp only [hP]
    have e : s.lam1 * (s.q1 * s.pi1 j + s.q2 * s.pi2 j) - s.lam1 * s.pi1 j =
        s.lam1 * s.q2 * (s.pi2 j - s.pi1 j) := by
      rw [show s.q1 = 1 - s.q2 by linarith]; ring
    have hlq : 0 < s.lam1 * s.q2 := mul_pos hl1 hq2
    constructor <;> intro h
    · have := mul_nonneg hlq.le (sub_nonneg.2 h); linarith
    · have : 0 ≤ s.lam1 * s.q2 * (s.pi2 j - s.pi1 j) := by linarith
      have := (mul_nonneg_iff_of_pos_left hlq).1 this
      linarith
  have condZ : ∀ j, s.pi2 j / s.pi1 j ≤ s.q1 / (s.lam2 / s.lam1 - s.q2) ↔
      s.lam2 * s.pi2 j ≤ P j := by
    intro j; rw [eZ, div_le_div_iff₀ (hpos j) hden2]; simp only [hP]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [condX]; exact ((hsolo j).1 (h j)).2
    · rw [condY]
      have := ((hsolo j).1 (h j)).1
      rw [memY] at hj
      rwa [min_eq_left hj.1] at this
    · rw [condZ]
      have := ((hsolo j).1 (h j)).1
      rw [memZ] at hj
      rwa [min_eq_right hj.2.le] at this
  · rintro ⟨hX, hY, hZ⟩ j
    rw [hsolo]
    have hp1 := hpos j
    have hp2 := hp2n j
    have hq1P : s.q1 * (s.lam1 * s.pi1 j) ≤ P j := by
      have := mul_nonneg hq2.le hp2; simp only [hP]; nlinarith
    by_cases hx : s.lam1 * s.pi1 j ≤ s.lam2 * s.q2 * s.pi2 j
    · have hXj := (condX j).1 (hX j ((memX j).2 hx))
      have hab : s.lam1 * s.pi1 j ≤ s.lam2 * s.pi2 j := by nlinarith
      refine ⟨?_, hXj⟩
      rw [min_eq_left hab]
      have : s.pi1 j ≤ s.pi2 j := by
        have : s.lam1 * s.pi1 j ≤ s.lam1 * s.pi2 j := by nlinarith
        exact le_of_mul_le_mul_left this hl1
      simp only [hP]; nlinarith
    · push Not at hx
      by_cases hy : s.lam1 * s.pi1 j ≤ s.lam2 * s.pi2 j
      · have hYj := (condY j).1 (hY j ((memY j).2 ⟨hy, hx⟩))
        refine ⟨by rw [min_eq_left hy]; exact hYj, ?_⟩
        linarith
      · push Not at hy
        have hmin : min (s.lam1 * s.pi1 j) (s.lam2 * s.pi2 j) = s.lam2 * s.pi2 j :=
          min_eq_right hy.le
        rw [hmin]
        by_cases hz : s.q1 * s.lam1 * s.pi1 j ≤ s.lam2 * s.pi2 j
        · have hZj := (condZ j).1 (hZ j ((memZ j).2 ⟨hz, hy⟩))
          refine ⟨hZj, ?_⟩
          have : s.q2 * (s.lam2 * s.pi2 j) ≤ s.lam2 * s.pi2 j := by nlinarith
          linarith
        · push Not at hz
          have h1 : s.lam2 * s.pi2 j ≤ P j := by linarith
          refine ⟨h1, ?_⟩
          have : s.q2 * (s.lam2 * s.pi2 j) ≤ s.lam2 * s.pi2 j := by nlinarith
          linarith
