-- Prove2me | solution 1 for SteinbergFalse.Counterexample.G1_isPlanar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T07:38:23.904682+00:00
-- url     : https://prove2.me/submissions/709015d5-477b-45cc-859a-f0c3eec73068

import Mathlib
import Definitions.hex_ce.hex_91.Def_opg37357_obstacle_number
import Definitions.hex_39.hex_e4.Def_SteinbergFalse_Counterexample_G1

namespace SteinbergFalse.Counterexample

open OPG37357
open Sym2

def toR (p : ℤ × ℤ) : Point := ((p.1 : ℝ), (p.2 : ℝ))

def crossZ (a b p : ℤ × ℤ) : ℤ := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)
def dotZ (a b p : ℤ × ℤ) : ℤ := (p.1 - a.1) * (p.1 - b.1) + (p.2 - a.2) * (p.2 - b.2)

lemma not_on_segZ (a b p : ℤ × ℤ) (h : crossZ a b p ≠ 0 ∨ 0 < dotZ a b p) :
    toR p ∉ closedSegment (toR a) (toR b) := by
  rintro ⟨t, ht0, ht1, hx⟩
  have h1 : (p.1 : ℝ) = (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) := by
    simpa [toR, affine2] using congrArg Prod.fst hx
  have h2 : (p.2 : ℝ) = (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) := by
    simpa [toR, affine2] using congrArg Prod.snd hx
  have e1 : (p.1 : ℝ) - a.1 = t * ((b.1 : ℝ) - a.1) := by linarith [h1]
  have e2 : (p.2 : ℝ) - a.2 = t * ((b.2 : ℝ) - a.2) := by linarith [h2]
  have f1 : (p.1 : ℝ) - b.1 = (t - 1) * ((b.1 : ℝ) - a.1) := by linarith [e1]
  have f2 : (p.2 : ℝ) - b.2 = (t - 1) * ((b.2 : ℝ) - a.2) := by linarith [e2]
  have hcz : ((crossZ a b p : ℤ) : ℝ) = 0 := by
    simp only [crossZ, Int.cast_sub, Int.cast_mul]
    rw [e1, e2]
    ring
  have hdz : ((dotZ a b p : ℤ) : ℝ) ≤ 0 := by
    have hEq : ((dotZ a b p : ℤ) : ℝ)
        = t * (t - 1) * (((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2) := by
      simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]
      rw [e1, f1, e2, f2]
      ring
    have htn : t * (t - 1) ≤ 0 := by nlinarith [ht0, ht1]
    have hsq : (0 : ℝ) ≤ ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by positivity
    have hmul : t * (t - 1) * (((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg htn hsq
    rw [hEq]
    exact hmul
  rcases h with hc | hd
  · exact hc (by exact_mod_cast hcz)
  · have hpos : (0 : ℝ) < ((dotZ a b p : ℤ) : ℝ) := by exact_mod_cast hd
    linarith

lemma combo_ne_zero (Ca Cb u : ℝ) (hpos : 0 < Ca * Cb) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : (1 - u) * Ca + u * Cb = 0) : False := by
  rcases mul_pos_iff.mp hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases eq_or_lt_of_le hu0 with h0 | h0
    · subst h0; norm_num at h; linarith
    · rcases eq_or_lt_of_le hu1 with h1 | h1
      · subst h1; norm_num at h; linarith
      · have h1' : (0 : ℝ) < 1 - u := by linarith
        have hp1 : (0 : ℝ) < (1 - u) * Ca := mul_pos h1' ha
        have hp2 : (0 : ℝ) < u * Cb := mul_pos h0 hb
        linarith
  · rcases eq_or_lt_of_le hu0 with h0 | h0
    · subst h0; norm_num at h; linarith
    · rcases eq_or_lt_of_le hu1 with h1 | h1
      · subst h1; norm_num at h; linarith
      · have h1' : (0 : ℝ) < 1 - u := by linarith
        have hp1 : (1 - u) * Ca < 0 := mul_neg_of_pos_of_neg h1' ha
        have hp2 : u * Cb < 0 := mul_neg_of_pos_of_neg h0 hb
        linarith

lemma disjointZ (a b c d : ℤ × ℤ)
    (h : 0 < crossZ a b c * crossZ a b d ∨ 0 < crossZ c d a * crossZ c d b) :
    Disjoint (closedSegment (toR a) (toR b)) (closedSegment (toR c) (toR d)) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ht0, ht1, hx⟩ ⟨u, hu0, hu1, hy⟩
  have hx1 : x.1 = (1 - t) * (a.1 : ℝ) + t * (b.1 : ℝ) := by
    simpa [toR, affine2] using congrArg Prod.fst hx
  have hx2 : x.2 = (1 - t) * (a.2 : ℝ) + t * (b.2 : ℝ) := by
    simpa [toR, affine2] using congrArg Prod.snd hx
  have hy1 : x.1 = (1 - u) * (c.1 : ℝ) + u * (d.1 : ℝ) := by
    simpa [toR, affine2] using congrArg Prod.fst hy
  have hy2 : x.2 = (1 - u) * (c.2 : ℝ) + u * (d.2 : ℝ) := by
    simpa [toR, affine2] using congrArg Prod.snd hy
  have e1 : x.1 - (a.1 : ℝ) = t * ((b.1 : ℝ) - a.1) := by linarith [hx1]
  have e2 : x.2 - (a.2 : ℝ) = t * ((b.2 : ℝ) - a.2) := by linarith [hx2]
  have f1 : x.1 - (a.1 : ℝ) = ((c.1 : ℝ) - a.1) + u * ((d.1 : ℝ) - c.1) := by linarith [hy1]
  have f2 : x.2 - (a.2 : ℝ) = ((c.2 : ℝ) - a.2) + u * ((d.2 : ℝ) - c.2) := by linarith [hy2]
  have zero : ((b.1 : ℝ) - a.1) * (x.2 - a.2) - ((b.2 : ℝ) - a.2) * (x.1 - a.1) = 0 := by
    rw [e1, e2]; ring
  have hCa : ((crossZ a b c : ℤ) : ℝ)
      = ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1) := by
    simp only [crossZ, Int.cast_sub, Int.cast_mul]
  have hCb : ((crossZ a b d : ℤ) : ℝ)
      = ((b.1 : ℝ) - a.1) * ((d.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((d.1 : ℝ) - a.1) := by
    simp only [crossZ, Int.cast_sub, Int.cast_mul]
  rcases h with hpos | hpos
  · have expand : ((b.1 : ℝ) - a.1) * (x.2 - a.2) - ((b.2 : ℝ) - a.2) * (x.1 - a.1)
        = (1 - u) * (((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2)
            - ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1))
          + u * (((b.1 : ℝ) - a.1) * ((d.2 : ℝ) - a.2)
            - ((b.2 : ℝ) - a.2) * ((d.1 : ℝ) - a.1)) := by
      rw [f1, f2]; ring
    have hsum : (1 - u) * ((crossZ a b c : ℤ) : ℝ) + u * ((crossZ a b d : ℤ) : ℝ) = 0 := by
      rw [hCa, hCb]
      linarith [zero, expand]
    have hposR : (0 : ℝ) < ((crossZ a b c : ℤ) : ℝ) * ((crossZ a b d : ℤ) : ℝ) := by
      have h2 : ((crossZ a b c * crossZ a b d : ℤ) : ℝ) > 0 := by exact_mod_cast hpos
      simpa [Int.cast_mul] using h2
    exact combo_ne_zero _ _ _ hposR hu0 hu1 hsum
  · have g1 : x.1 - (c.1 : ℝ) = u * ((d.1 : ℝ) - c.1) := by linarith [hy1]
    have g2 : x.2 - (c.2 : ℝ) = u * ((d.2 : ℝ) - c.2) := by linarith [hy2]
    have zero2 : ((d.1 : ℝ) - c.1) * (x.2 - c.2) - ((d.2 : ℝ) - c.2) * (x.1 - c.1) = 0 := by
      rw [g1, g2]; ring
    have hCa2 : ((crossZ c d a : ℤ) : ℝ)
        = ((d.1 : ℝ) - c.1) * ((a.2 : ℝ) - c.2) - ((d.2 : ℝ) - c.2) * ((a.1 : ℝ) - c.1) := by
      simp only [crossZ, Int.cast_sub, Int.cast_mul]
    have hCb2 : ((crossZ c d b : ℤ) : ℝ)
        = ((d.1 : ℝ) - c.1) * ((b.2 : ℝ) - c.2) - ((d.2 : ℝ) - c.2) * ((b.1 : ℝ) - c.1) := by
      simp only [crossZ, Int.cast_sub, Int.cast_mul]
    have k1 : x.1 - (c.1 : ℝ) = ((a.1 : ℝ) - c.1) + t * ((b.1 : ℝ) - a.1) := by linarith [hx1]
    have k2 : x.2 - (c.2 : ℝ) = ((a.2 : ℝ) - c.2) + t * ((b.2 : ℝ) - a.2) := by linarith [hx2]
    have expand2 : ((d.1 : ℝ) - c.1) * (x.2 - c.2) - ((d.2 : ℝ) - c.2) * (x.1 - c.1)
        = (1 - t) * (((d.1 : ℝ) - c.1) * ((a.2 : ℝ) - c.2)
            - ((d.2 : ℝ) - c.2) * ((a.1 : ℝ) - c.1))
          + t * (((d.1 : ℝ) - c.1) * ((b.2 : ℝ) - c.2)
            - ((d.2 : ℝ) - c.2) * ((b.1 : ℝ) - c.1)) := by
      rw [k1, k2]; ring
    have hsum : (1 - t) * ((crossZ c d a : ℤ) : ℝ) + t * ((crossZ c d b : ℤ) : ℝ) = 0 := by
      rw [hCa2, hCb2]
      linarith [zero2, expand2]
    have hposR : (0 : ℝ) < ((crossZ c d a : ℤ) : ℝ) * ((crossZ c d b : ℤ) : ℝ) := by
      have h2 : ((crossZ c d a * crossZ c d b : ℤ) : ℝ) > 0 := by exact_mod_cast hpos
      simpa [Int.cast_mul] using h2
    exact combo_ne_zero _ _ _ hposR ht0 ht1 hsum

def coords : Fin 15 → ℤ × ℤ :=
  ![
    ((12:ℤ),(17:ℤ)), ((25:ℤ),(10:ℤ)), ((6:ℤ),(0:ℤ)), ((13:ℤ),(0:ℤ)), ((24:ℤ),(25:ℤ)),
    ((7:ℤ),(21:ℤ)), ((2:ℤ),(11:ℤ)), ((6:ℤ),(4:ℤ)), ((13:ℤ),(10:ℤ)), ((17:ℤ),(11:ℤ)),
    ((22:ℤ),(24:ℤ)), ((13:ℤ),(11:ℤ)), ((19:ℤ),(18:ℤ)), ((16:ℤ),(19:ℤ)), ((16:ℤ),(17:ℤ))]

def edgePairs : List (Fin 15 × Fin 15) := [(0, 5), (5, 0), (0, 6), (6, 0), (5, 6), (6, 5), (1, 4), (4, 1), (1, 3), (3, 1), (3, 4), (4, 3), (2, 7), (7, 2), (2, 8), (8, 2), (7, 8), (8, 7), (4, 5), (5, 4), (4, 10), (10, 4), (5, 10), (10, 5), (6, 7), (7, 6), (6, 11), (11, 6), (7, 11), (11, 7), (3, 9), (9, 3), (8, 9), (9, 8), (9, 12), (12, 9), (10, 13), (13, 10), (11, 14), (14, 11), (12, 13), (13, 12), (13, 14), (14, 13), (12, 14), (14, 12)]

set_option maxRecDepth 10000 in
theorem set_mem_iff (a b : Fin 15) :
    ((s(a, b) : Sym2 (Fin 15)) ∈ ({s(0, 5), s(0, 6), s(5, 6), s(1, 4), s(1, 3), s(3, 4), s(2, 7), s(2, 8), s(7, 8), s(4, 5), s(4, 10), s(5, 10), s(6, 7), s(6, 11), s(7, 11), s(3, 9), s(8, 9), s(9, 12), s(10, 13), s(11, 14), s(12, 13), s(13, 14), s(12, 14)} : Set (Sym2 (Fin 15)))) ↔
      ((a, b) ∈ edgePairs) := by
  revert a b
  decide

set_option maxRecDepth 10000 in
theorem pairs_ne : ∀ p ∈ edgePairs, p.1 ≠ p.2 := by decide

theorem adj_iff (a b : Fin 15) : G1.Adj a b ↔ (a, b) ∈ edgePairs := by
  rw [G1, SimpleGraph.fromEdgeSet_adj]
  constructor
  · intro h; exact (set_mem_iff a b).mp h.1
  · intro h; exact ⟨(set_mem_iff a b).mpr h, pairs_ne (a, b) h⟩

set_option maxRecDepth 10000 in
theorem num_vf : ∀ p ∈ edgePairs, ∀ v : Fin 15, v ≠ p.1 → v ≠ p.2 →
    crossZ (coords p.1) (coords p.2) (coords v) ≠ 0 ∨
      0 < dotZ (coords p.1) (coords p.2) (coords v) := by
  decide

set_option maxRecDepth 10000 in
theorem num_ed : ∀ p ∈ edgePairs, ∀ q ∈ edgePairs,
    p.1 ≠ q.1 → p.1 ≠ q.2 → p.2 ≠ q.1 → p.2 ≠ q.2 →
    0 < crossZ (coords p.1) (coords p.2) (coords q.1) *
        crossZ (coords p.1) (coords p.2) (coords q.2) ∨
    0 < crossZ (coords q.1) (coords q.2) (coords p.1) *
        crossZ (coords q.1) (coords q.2) (coords p.2) := by
  decide

def plan : Fin 15 → Point := fun i => toR (coords i)

theorem coords_inj : ∀ i j : Fin 15, coords i = coords j → i = j := by decide

theorem plan_inj : Function.Injective plan := by
  intro i j h
  apply coords_inj i j
  have h1 : (coords i).1 = (coords j).1 := by simpa [plan, toR] using congrArg Prod.fst h
  have h2 : (coords i).2 = (coords j).2 := by simpa [plan, toR] using congrArg Prod.snd h
  exact Prod.ext h1 h2

theorem plan_vf (a b v : Fin 15) (hab : G1.Adj a b) (hva : v ≠ a) (hvb : v ≠ b) :
    plan v ∉ closedSegment (plan a) (plan b) :=
  not_on_segZ _ _ _ (num_vf (a, b) ((adj_iff a b).mp hab) v hva hvb)

theorem plan_ed (a b c d : Fin 15) (hab : G1.Adj a b) (hcd : G1.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (closedSegment (plan a) (plan b)) (closedSegment (plan c) (plan d)) :=
  disjointZ _ _ _ _ (num_ed (a, b) ((adj_iff a b).mp hab) (c, d) ((adj_iff c d).mp hcd)
    hac had hbc hbd)

theorem planarity : IsPlanar G1 :=
  ⟨plan, plan_inj, plan_vf, plan_ed⟩

end SteinbergFalse.Counterexample

theorem solution : OPG37357.IsPlanar SteinbergFalse.Counterexample.G1 :=
  SteinbergFalse.Counterexample.planarity
