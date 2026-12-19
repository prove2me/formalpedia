-- Prove2me | solution 1 for AutobidInapprox.pos_two_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:34:50.296831+00:00
-- url     : https://prove2.me/submissions/4c3480ac-3c3f-468b-abd0-48003db61421

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

open AutobidInapprox

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (heq : (⟨![![1, ε], ![0, 1]], 2 / ε, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 2)).IsEquilibrium m x) :
    (⟨![![1, ε], ![0, 1]], 2 / ε, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 2)).welfare x = 1 + ε := by
  set I : Instance (Fin 2) (Fin 2) := ⟨![![1, ε], ![0, 1]], 2 / ε, fun _ => 0, fun _ _ => 0⟩ with hI
  obtain ⟨hm, hx, htop, hall, hros, hpace⟩ := heq
  have hM : I.M = 2 / ε := rfl
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by simp [Instance.effReserve, hI]
  have hprice : ∀ i j, I.price m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j; unfold Instance.price; rw [heff, hho]
    exact max_eq_right (le_max_right _ _)
  have ha := hm 0
  have hc := hm 1
  rw [hM] at ha hc
  have hb00 : I.bid m 0 0 = m 0 := by simp [Instance.bid, hI]
  have hb01 : I.bid m 0 1 = m 0 * ε := by simp [Instance.bid, hI]
  have hb10 : I.bid m 1 0 = 0 := by simp [Instance.bid, hI]
  have hb11 : I.bid m 1 1 = m 1 := by simp [Instance.bid, hI]
  have p00 : I.price m 0 0 = 0 := by
    rw [hprice, show (1 : Fin 2) - 0 = 1 from rfl, hb10]; simp
  have p01 : I.price m 0 1 = m 1 := by
    rw [hprice, show (1 : Fin 2) - 0 = 1 from rfl, hb11]; exact max_eq_left (by linarith)
  have p11 : I.price m 1 1 = m 0 * ε := by
    rw [hprice, show (1 : Fin 2) - 1 = 0 from rfl, hb01]; exact max_eq_left (by nlinarith)
  -- full allocation (no reserve, so nothing stays unsold)
  have hfull : ∀ j, x 0 j + x 1 j = 1 := by
    intro j
    obtain ⟨hle, hlt⟩ := hall j
    rw [Fin.sum_univ_two] at hle hlt
    by_contra hne
    have h := (hlt (lt_of_le_of_ne hle hne)) 0
    have : I.IsTopBid m 0 j ∨ I.IsTopBid m 1 j := by
      by_cases h0 : I.bid m 1 j ≤ I.bid m 0 j
      · left; intro i'; fin_cases i'
        · exact le_rfl
        · exact h0
      · right; intro i'; fin_cases i'
        · show I.bid m 0 j ≤ I.bid m 1 j; exact (not_le.mp h0).le
        · exact le_rfl
    rcases this with ht | ht
    · have := (h ht).1; rw [heff] at this; exact lt_irrefl _ this
    · have := ((hlt (lt_of_le_of_ne hle hne)) 1 ht).1; rw [heff] at this; exact lt_irrefl _ this
  -- Autobidder 1 never wins item 0
  have hx10 : x 1 0 = 0 := by
    by_contra h
    have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm h)
    have := (htop 1 0 hpos).1 0
    rw [hb00, hb10] at this; linarith
  have hx00 : x 0 0 = 1 := by linarith [hfull 0]
  -- Autobidder 1 never wins item 1
  have hx11 : x 1 1 = 0 := by
    by_contra h
    have hpos : 0 < x 1 1 := lt_of_le_of_ne (hx 1 1).1 (Ne.symm h)
    have hrosB := hros 1
    simp only [Fin.sum_univ_two, hx10, p11] at hrosB
    have hv : I.val 1 1 = 1 := by simp [hI]
    rw [hv] at hrosB
    -- x11 * (m0 ε) ≤ x11, so m0 ε ≤ 1
    have hme : m 0 * ε ≤ 1 := by nlinarith
    have hmM : m 0 ≠ 2 / ε := by
      intro hh; rw [hh] at hme; field_simp at hme; linarith
    have hbind := hpace 0 (by rw [hM]; exact hmM)
    simp only [Fin.sum_univ_two, hx00, p00, p01] at hbind
    have hv00 : I.val 0 0 = 1 := by simp [hI]
    have hv01 : I.val 0 1 = ε := by simp [hI]
    rw [hv00, hv01] at hbind
    -- 1 + x01 ε = x01 m1
    have htB := (htop 1 1 hpos).1 0
    rw [hb01, hb11] at htB
    by_cases hx01 : x 0 1 = 0
    · rw [hx01] at hbind; linarith
    · have hpos0 : 0 < x 0 1 := lt_of_le_of_ne (hx 0 1).1 (Ne.symm hx01)
      have htA := (htop 0 1 hpos0).1 1
      rw [hb01, hb11] at htA
      have hx01le : x 0 1 ≤ 1 := (hx 0 1).2
      nlinarith [mul_le_mul_of_nonneg_left htA hpos0.le]
  have hx01 : x 0 1 = 1 := by linarith [hfull 1]
  simp [Instance.welfare, Fin.sum_univ_two, hx00, hx01, hx10, hx11, hI]
