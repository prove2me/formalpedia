-- Prove2me | solution 1 for Sublemma.MO.mo_169218
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:40:23.035332+00:00
-- url     : https://prove2.me/submissions/5cd54d13-e615-4acf-b02e-ca12fc074b1f

import Mathlib
import Definitions.hex_35.hex_4c.Def_Sublemma_Rem_mo_169218

set_option autoImplicit false

open Problem

open Problem

private def listS3 : Finset (ℕ × ℕ × ℕ) :=
  {(2, 3, 6), (2, 4, 4), (3, 3, 3)}

private def listS4 : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
   (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6),
   (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)}

private lemma eq_S3_nat (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((1 : ℚ) / a + 1 / b + 1 / c = 1) ↔ b * c + a * c + a * b = a * b * c := by
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  constructor
  · intro h
    have hq : (b : ℚ) * c + a * c + a * b = a * b * c := by
      field_simp [haq, hbq, hcq] at h
      linarith
    exact_mod_cast hq
  · intro h
    have hq : (b : ℚ) * c + a * c + a * b = a * b * c := by exact_mod_cast h
    field_simp [haq, hbq, hcq]
    linarith

private lemma eq_S4_nat (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ((1 : ℚ) / a + 1 / b + 1 / c + 1 / d = 1) ↔
      b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  constructor
  · intro h
    have hq : (b : ℚ) * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
      field_simp [haq, hbq, hcq, hdq] at h
      linarith
    exact_mod_cast hq
  · intro h
    have hq : (b : ℚ) * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
      exact_mod_cast h
    field_simp [haq, hbq, hcq, hdq]
    linarith

private def checkS3List : List (ℕ × ℕ × ℕ) :=
  [(2, 3, 6), (2, 4, 4), (3, 3, 3)]

private def checkS4List : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
   (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6),
   (3, 3, 4, 12), (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)]

private lemma S3_bounded_check :
    ∀ a : Fin 4, ∀ b : Fin 5,
      0 < a.val → a.val ≤ b.val → a.val + b.val < a.val * b.val →
      (a.val * b.val) % (a.val * b.val - (a.val + b.val)) = 0 →
      b.val ≤ (a.val * b.val) / (a.val * b.val - (a.val + b.val)) →
      (a.val, b.val, (a.val * b.val) / (a.val * b.val - (a.val + b.val))) ∈ checkS3List := by
  decide +kernel

private lemma S4_bounded_check :
    ∀ a : Fin 5, ∀ b : Fin 7, ∀ c : Fin 49,
      0 < a.val → a.val ≤ b.val → b.val ≤ c.val →
      b.val * c.val + a.val * c.val + a.val * b.val < a.val * b.val * c.val →
      (a.val * b.val * c.val) % (a.val * b.val * c.val - (b.val * c.val + a.val * c.val + a.val * b.val)) = 0 →
      c.val ≤ (a.val * b.val * c.val) / (a.val * b.val * c.val - (b.val * c.val + a.val * c.val + a.val * b.val)) →
      (a.val, b.val, c.val,
        (a.val * b.val * c.val) / (a.val * b.val * c.val - (b.val * c.val + a.val * c.val + a.val * b.val)))
        ∈ checkS4List := by
  decide +kernel

private lemma S3_eq : S3 = (listS3 : Set (ℕ × ℕ × ℕ)) := by
  ext ⟨a, b, c⟩
  simp only [S3, Set.mem_ofPred_eq, Finset.mem_coe, listS3, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, hsum⟩
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have hnat := (eq_S3_nat a b c ha hb hc).mp hsum
    have ha3 : a ≤ 3 := by
      have hbc_pos : 0 < b * c := Nat.mul_pos hb hc
      have h1 : a * c ≤ b * c := Nat.mul_le_mul_right c hab
      have h2 : a * b ≤ b * c := by nlinarith
      nlinarith
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      subst ha1
      nlinarith
    have hb4 : b ≤ 4 := by
      have h2 : a * b ≤ a * c := Nat.mul_le_mul_left a hbc
      have h3 : (a - 1) * b * c ≤ 2 * a * c := by
        rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl <;> nlinarith
      have h4 : (a - 1) * b ≤ 2 * a := Nat.le_of_mul_le_mul_right h3 hc
      rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl <;> omega
    have hden_pos : a + b < a * b := by
      by_contra hle
      have h1 : a * b * c ≤ (a + b) * c := Nat.mul_le_mul_right c (not_lt.mp hle)
      nlinarith
    let den := a * b - (a + b)
    have hcden : c * den = a * b := by
      have hsub : den + (a + b) = a * b := Nat.sub_add_cancel hden_pos.le
      nlinarith
    have hd_pos : 0 < den := Nat.sub_pos_of_lt hden_pos
    have hmod : (a * b) % den = 0 := by rw [← hcden, Nat.mul_mod_left]
    have hc_eq : c = (a * b) / den := by
      rw [← hcden, Nat.mul_div_cancel c hd_pos]
    have hmem := S3_bounded_check ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab hden_pos hmod (hc_eq ▸ hbc)
    rw [← hc_eq] at hmem
    simpa [checkS3List] using hmem
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
    exact ⟨by decide, by decide, by decide,
      (eq_S3_nat _ _ _ (by decide) (by decide) (by decide)).mpr (by decide)⟩

private lemma S4_eq : S4 = (listS4 : Set (ℕ × ℕ × ℕ × ℕ)) := by
  ext ⟨a, b, c, d⟩
  simp only [S4, Set.mem_ofPred_eq, Finset.mem_coe, listS4, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, hcd, hsum⟩
    have hb : 0 < b := by omega
    have hc : 0 < c := by omega
    have hd : 0 < d := by omega
    have hnat := (eq_S4_nat a b c d ha hb hc hd).mp hsum
    have hcd_pos : 0 < c * d := Nat.mul_pos hc hd
    have hbcd_pos : 0 < b * (c * d) := Nat.mul_pos hb hcd_pos
    have ha4 : a ≤ 4 := by
      have h1 : a * (c * d) ≤ b * (c * d) := Nat.mul_le_mul_right _ hab
      have h2 : a * b * d ≤ b * (c * d) := by nlinarith
      have h3 : a * b * c ≤ b * (c * d) := by nlinarith
      nlinarith
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      subst ha1
      nlinarith
    have hb6 : b ≤ 6 := by
      have h1 : a * b * d ≤ a * (c * d) := by
        have : b * d ≤ c * d := Nat.mul_le_mul_right d hbc
        have := Nat.mul_le_mul_left a this
        linarith
      have h2 : a * b * c ≤ a * (c * d) := by
        have hbc' : b * c ≤ c * d := Nat.mul_le_mul hbc hcd
        have := Nat.mul_le_mul_left a hbc'
        linarith
      have h3 : (a - 1) * b * (c * d) ≤ 3 * a * (c * d) := by
        rcases (show a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl <;> nlinarith
      have h4 : (a - 1) * b ≤ 3 * a := Nat.le_of_mul_le_mul_right h3 hcd_pos
      rcases (show a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl <;> omega
    have hab_gt : a + b < a * b := by
      by_contra hle
      have hle' : a * b ≤ a + b := not_lt.mp hle
      have h1 : a * b * (c * d) ≤ (a + b) * (c * d) := Nat.mul_le_mul_right (c * d) hle'
      have h2 : (a + b) * (c * d) = b * c * d + a * c * d := by ring
      have h3 : a * b * (c * d) = a * b * c * d := by ring
      have h4 : 0 < a * b * d := Nat.mul_pos (Nat.mul_pos ha hb) hd
      omega
    have hden_pos : b * c + a * c + a * b < a * b * c := by
      by_contra hle
      have h1 : a * b * c * d ≤ (b * c + a * c + a * b) * d := Nat.mul_le_mul_right d (not_lt.mp hle)
      nlinarith
    let den := a * b * c - (b * c + a * c + a * b)
    have hdd : d * den = a * b * c := by
      have hsub : den + (b * c + a * c + a * b) = a * b * c := Nat.sub_add_cancel hden_pos.le
      nlinarith
    have hden_gt0 : 0 < den := Nat.sub_pos_of_lt hden_pos
    have hcd_le : c * den ≤ a * b * c := by
      calc c * den ≤ d * den := Nat.mul_le_mul_right den hcd
        _ = a * b * c := hdd
    have hden_le_ab : den ≤ a * b := by
      have h1 : den * c ≤ (a * b) * c := by nlinarith
      exact Nat.le_of_mul_le_mul_right h1 hc
    have hc48 : c ≤ 48 := by
      have hsub : den + (b * c + a * c + a * b) = a * b * c := Nat.sub_add_cancel hden_pos.le
      have h1 : (a * b - (a + b)) * c ≤ 2 * (a * b) := by
        have h2 : (a * b - (a + b)) + (a + b) = a * b := Nat.sub_add_cancel hab_gt.le
        nlinarith
      have h3 : 1 ≤ a * b - (a + b) := by omega
      have h4 : c ≤ 2 * (a * b) := by nlinarith
      nlinarith
    have hmod : (a * b * c) % den = 0 := by rw [← hdd, Nat.mul_mod_left]
    have hd_eq : d = (a * b * c) / den := by
      rw [← hdd, Nat.mul_div_cancel d hden_gt0]
    have hmem := S4_bounded_check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩
      ha hab hbc hden_pos hmod (hd_eq ▸ hcd)
    rw [← hd_eq] at hmem
    simpa [checkS4List] using hmem
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;>
    exact ⟨by decide, by decide, by decide, by decide,
      (eq_S4_nat _ _ _ _ (by decide) (by decide) (by decide) (by decide)).mpr (by decide)⟩

theorem solution : S3.ncard = 3 ∧ S4.ncard = 14 := by
  rw [S3_eq, S4_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  constructor <;> decide
