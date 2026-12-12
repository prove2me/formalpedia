-- Prove2me | solution 1 for Airr_994VCY.OV100.c31_weighted_sic_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:28:15.312804+00:00
-- url     : https://prove2.me/submissions/0d93b872-3dc9-42c0-b2bf-02158228cf09

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_4e.hex_fe.Thm_Airr_994VCY_OV100_sq_nonneg

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (d1 d2 d3 d4 : Int)
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h4 : 0 ≤ d4) :
    let e1 := d1 + d2 + d3 + d4
    let e2 := d1 * d2 + d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + d3 * d4
    let e3 := d1 * d2 * d3 + d1 * d2 * d4 + d1 * d3 * d4 + d2 * d3 * d4
    let e4 := d1 * d2 * d3 * d4
    let sos :=
      d3 * d4 * (d3 + d4) * ((d1 - d2) * (d1 - d2)) +
      d2 * d4 * (d2 + d4) * ((d1 - d3) * (d1 - d3)) +
      d2 * d3 * (d2 + d3) * ((d1 - d4) * (d1 - d4)) +
      d1 * d4 * (d1 + d4) * ((d2 - d3) * (d2 - d3)) +
      d1 * d3 * (d1 + d3) * ((d2 - d4) * (d2 - d4)) +
      d1 * d2 * (d1 + d2) * ((d3 - d4) * (d3 - d4))
    2 * (e2 * e3 - 6 * (e1 * e4)) = sos ∧
    0 ≤ e2 * e3 - 6 * (e1 * e4) ∧
    (e2 * e3 - 6 * (e1 * e4) = 0 ↔
      (d1 = d2 ∧ d2 = d3 ∧ d3 = d4) ∨
      (d1 = 0 ∧ d2 = 0) ∨ (d1 = 0 ∧ d3 = 0) ∨ (d1 = 0 ∧ d4 = 0) ∨
      (d2 = 0 ∧ d3 = 0) ∨ (d2 = 0 ∧ d4 = 0) ∨ (d3 = 0 ∧ d4 = 0)) := by
  dsimp only
  have t1 : 0 ≤ d3 * d4 * (d3 + d4) * ((d1 - d2) * (d1 - d2)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h3 h4) (by omega)) (sq_nonneg (d1 - d2))
  have t2 : 0 ≤ d2 * d4 * (d2 + d4) * ((d1 - d3) * (d1 - d3)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h2 h4) (by omega)) (sq_nonneg (d1 - d3))
  have t3 : 0 ≤ d2 * d3 * (d2 + d3) * ((d1 - d4) * (d1 - d4)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h2 h3) (by omega)) (sq_nonneg (d1 - d4))
  have t4 : 0 ≤ d1 * d4 * (d1 + d4) * ((d2 - d3) * (d2 - d3)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 h4) (by omega)) (sq_nonneg (d2 - d3))
  have t5 : 0 ≤ d1 * d3 * (d1 + d3) * ((d2 - d4) * (d2 - d4)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 h3) (by omega)) (sq_nonneg (d2 - d4))
  have t6 : 0 ≤ d1 * d2 * (d1 + d2) * ((d3 - d4) * (d3 - d4)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 h2) (by omega)) (sq_nonneg (d3 - d4))
  have hid :
      2 * ((d1 * d2 + d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + d3 * d4) *
           (d1 * d2 * d3 + d1 * d2 * d4 + d1 * d3 * d4 + d2 * d3 * d4) -
           6 * ((d1 + d2 + d3 + d4) * (d1 * d2 * d3 * d4))) =
      d3 * d4 * (d3 + d4) * ((d1 - d2) * (d1 - d2)) +
      d2 * d4 * (d2 + d4) * ((d1 - d3) * (d1 - d3)) +
      d2 * d3 * (d2 + d3) * ((d1 - d4) * (d1 - d4)) +
      d1 * d4 * (d1 + d4) * ((d2 - d3) * (d2 - d3)) +
      d1 * d3 * (d1 + d3) * ((d2 - d4) * (d2 - d4)) +
      d1 * d2 * (d1 + d2) * ((d3 - d4) * (d3 - d4)) := by
    have s1 : ∀ t, d2 * (d1 * t) = d1 * (d2 * t) := fun t => Int.mul_left_comm _ _ t
    have s2 : ∀ t, d3 * (d1 * t) = d1 * (d3 * t) := fun t => Int.mul_left_comm _ _ t
    have s3 : ∀ t, d4 * (d1 * t) = d1 * (d4 * t) := fun t => Int.mul_left_comm _ _ t
    have s4 : ∀ t, d3 * (d2 * t) = d2 * (d3 * t) := fun t => Int.mul_left_comm _ _ t
    have s5 : ∀ t, d4 * (d2 * t) = d2 * (d4 * t) := fun t => Int.mul_left_comm _ _ t
    have s6 : ∀ t, d4 * (d3 * t) = d3 * (d4 * t) := fun t => Int.mul_left_comm _ _ t
    have q1 : d2 * d1 = d1 * d2 := Int.mul_comm _ _
    have q2 : d3 * d1 = d1 * d3 := Int.mul_comm _ _
    have q3 : d4 * d1 = d1 * d4 := Int.mul_comm _ _
    have q4 : d3 * d2 = d2 * d3 := Int.mul_comm _ _
    have q5 : d4 * d2 = d2 * d4 := Int.mul_comm _ _
    have q6 : d4 * d3 = d3 * d4 := Int.mul_comm _ _
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
      s1, s2, s3, s4, s5, s6, q1, q2, q3, q4, q5, q6]
    omega
  have hterm_eq : ∀ p q x y : Int, 0 < p → 0 < q →
      p * q * (p + q) * ((x - y) * (x - y)) = 0 → x = y := by
    intro p q x y hp hq h0
    have hpq : 0 < p * q * (p + q) := Int.mul_pos (Int.mul_pos hp hq) (by omega)
    rcases Int.lt_or_eq_of_le (sq_nonneg (x - y)) with hpos | hsq0
    · have : 0 < p * q * (p + q) * ((x - y) * (x - y)) := Int.mul_pos hpq hpos
      omega
    · rcases Int.le_total x y with hxy | hyx
      · rcases Int.lt_or_eq_of_le hxy with hlt | heq
        · have : 0 < (y - x) * (y - x) := Int.mul_pos (by omega) (by omega)
          have hsym : (x - y) * (x - y) = (y - x) * (y - x) := by
            have : x - y = -(y - x) := by omega
            rw [this, Int.neg_mul_neg]
          omega
        · exact heq
      · rcases Int.lt_or_eq_of_le hyx with hlt | heq
        · have : 0 < (x - y) * (x - y) := Int.mul_pos (by omega) (by omega)
          omega
        · exact heq.symm
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro hz
    have h10 : d3 * d4 * (d3 + d4) * ((d1 - d2) * (d1 - d2)) = 0 := by omega
    have h20 : d2 * d4 * (d2 + d4) * ((d1 - d3) * (d1 - d3)) = 0 := by omega
    have h30 : d2 * d3 * (d2 + d3) * ((d1 - d4) * (d1 - d4)) = 0 := by omega
    have h40 : d1 * d4 * (d1 + d4) * ((d2 - d3) * (d2 - d3)) = 0 := by omega
    have h50 : d1 * d3 * (d1 + d3) * ((d2 - d4) * (d2 - d4)) = 0 := by omega
    have h60 : d1 * d2 * (d1 + d2) * ((d3 - d4) * (d3 - d4)) = 0 := by omega
    rcases Int.lt_or_eq_of_le h1 with p1 | z1
    · rcases Int.lt_or_eq_of_le h2 with p2 | z2
      · rcases Int.lt_or_eq_of_le h3 with p3 | z3
        · rcases Int.lt_or_eq_of_le h4 with p4 | z4
          · exact Or.inl ⟨hterm_eq d3 d4 d1 d2 p3 p4 h10,
                          hterm_eq d1 d4 d2 d3 p1 p4 h40,
                          hterm_eq d1 d2 d3 d4 p1 p2 h60⟩
          · have : d2 = d4 := hterm_eq d1 d3 d2 d4 p1 p3 h50
            omega
        · rcases Int.lt_or_eq_of_le h4 with p4 | z4
          · have : d2 = d3 := hterm_eq d1 d4 d2 d3 p1 p4 h40
            omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨z3.symm, z4.symm⟩)))))
      · rcases Int.lt_or_eq_of_le h3 with p3 | z3
        · rcases Int.lt_or_eq_of_le h4 with p4 | z4
          · have : d1 = d2 := hterm_eq d3 d4 d1 d2 p3 p4 h10
            omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z2.symm, z4.symm⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z2.symm, z3.symm⟩))))
    · rcases Int.lt_or_eq_of_le h2 with p2 | z2
      · rcases Int.lt_or_eq_of_le h3 with p3 | z3
        · rcases Int.lt_or_eq_of_le h4 with p4 | z4
          · have : d1 = d2 := hterm_eq d3 d4 d1 d2 p3 p4 h10
            omega
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨z1.symm, z4.symm⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨z1.symm, z3.symm⟩))
      · exact Or.inr (Or.inl ⟨z1.symm, z2.symm⟩)
  · intro hcases
    rcases hcases with ⟨e12, e23, e34⟩ | ⟨z1, z2⟩ | ⟨z1, z3⟩ | ⟨z1, z4⟩ | ⟨z2, z3⟩ | ⟨z2, z4⟩ | ⟨z3, z4⟩
    · have : d1 - d2 = 0 := by omega
      have : d1 - d3 = 0 := by omega
      have : d1 - d4 = 0 := by omega
      have : d2 - d3 = 0 := by omega
      have : d2 - d4 = 0 := by omega
      have : d3 - d4 = 0 := by omega
      simp only [‹d1 - d2 = 0›, ‹d1 - d3 = 0›, ‹d1 - d4 = 0›, ‹d2 - d3 = 0›, ‹d2 - d4 = 0›,
        ‹d3 - d4 = 0›, Int.mul_zero, Int.add_zero] at hid
      omega
    · subst z1 z2; simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hid; omega
    · subst z1 z3; simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hid; omega
    · subst z1 z4; simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hid; omega
    · subst z2 z3; simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hid; omega
    · subst z2 z4; simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hid; omega
    · subst z3 z4; simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hid; omega
