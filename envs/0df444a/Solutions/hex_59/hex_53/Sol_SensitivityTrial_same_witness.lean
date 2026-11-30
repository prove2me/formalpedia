-- Prove2me | solution 1 for SensitivityTrial.same_witness
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:29:20.107641+00:00
-- url     : https://prove2.me/submissions/1223e9b7-829e-4388-8d66-a003c34ce2f2

import Definitions.hex_6f.hex_70.Def_SensitivityProfileCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open SensitivityProfileCycle
open scoped BigOperators Classical



namespace SensitivityTrial
open SensitivityProfileCycle
open scoped BigOperators Classical
set_option autoImplicit false

private theorem vertex_count (C : Certificate) : C.vertices = 2*C.degree+1 := by
  classical
  let e (i j : Fin C.vertices) : ℕ := if C.adj i j then 1 else 0
  have row (i : Fin C.vertices) : ∑ j, e i j = C.degree :=
    (Finset.card_filter (C.adj i) Finset.univ).symm.trans (C.outdegree i)
  have pair (i j : Fin C.vertices) : e i j+e j i = if i ≠ j then 1 else 0 := by
    by_cases h : i=j
    · subst j
      simp [e, C.loopless i]
    · by_cases a : C.adj i j
      · simp [e,h,a,(C.complement h).mp a]
      · have b : C.adj j i := (C.complement (Ne.symm h)).mpr a
        simp [e,h,a,b]
  have pairs (i : Fin C.vertices) : ∑ j, (e i j+e j i) = C.vertices-1 := by
    simp_rw [pair]
    rw [← Finset.card_filter]
    have hf : Finset.univ.filter (fun j : Fin C.vertices => i ≠ j) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have both : ∑ i, ∑ j, (e i j+e j i) = C.vertices*C.degree+C.vertices*C.degree := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => e j i)]
    simp [row]
  have vpos : 0 < C.vertices := by have := C.vertices_gt_one; omega
  have fact : C.vertices*(C.vertices-1) = C.vertices*(C.degree+C.degree) := by
    simpa [pairs, Nat.mul_add] using both
  have := Nat.eq_of_mul_eq_mul_left vpos fact
  omega

private def qualifies (C : Certificate) (k : ℕ) : Prop :=
  1 < C.radius ∧ C.radius^(43*k+42) ≤ (C.vertices^C.period)^(20*(k+1))

private theorem power_doubling (y : ℕ) (hy : 0 < y) :
    2*y^y ≤ (y+1)^y := by
  have grow (k : ℕ) : y^k*(y+k) ≤ y*(y+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = y^k*(y*(y+k+1)) := by rw [pow_succ]; ring
        _ ≤ y^k*((y+k)*(y+1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (y^k*(y+k))*(y+1) := by ring
        _ ≤ (y*(y+1)^k)*(y+1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ,Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ hy
  calc
    y*(2*y^y) = y^y*(y+y) := by ring
    _ ≤ y*(y+1)^y := grow y

private theorem integer_gap (x y R m u : ℕ) (hy : 0 < y)
    (h : x^m ≤ R*y^m) (hu : u*y ≤ m) (hR : R < 2^u) : x ≤ y := by
  by_contra! H
  have unit : 2*y^y ≤ x^y := (power_doubling y hy).trans (Nat.pow_le_pow_left H _)
  have block : 2^u*y^(u*y) ≤ x^(u*y) := by
    rw [Nat.mul_comm u y]
    simpa only [mul_pow, ← pow_mul] using Nat.pow_le_pow_left unit u
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hu
  have reaches : 2^u*y^m ≤ x^m := by
    rw [hj,pow_add,pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul block (Nat.pow_le_pow_left (Nat.le_of_lt H) _)
  have bound := Nat.le_of_mul_le_mul_right (reaches.trans h) (Nat.pow_pos hy)
  omega

private theorem single_precision (C : Certificate) (k u : ℕ)
    (hc : qualifies C k)
    (hu : u * (C.vertices^C.period)^20 ≤ k+1) (hr : C.radius < 2^u) :
    C.radius^43 ≤ (C.vertices^C.period)^20 := by
  let G := C.vertices^C.period
  apply integer_gap _ (G^20) C.radius (k+1) u
    (Nat.pow_pos (Nat.pow_pos (by have := C.vertices_gt_one; omega))) _ hu hr
  calc
    (C.radius^43)^(k+1) = C.radius^(43*(k+1)) := (pow_mul ..).symm
    _ = C.radius^(43*k+42+1) := by rw [show 43*(k+1) = 43*k+42+1 by omega]
    _ = C.radius * C.radius^(43*k+42) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ C.radius * G^(20*(k+1)) := Nat.mul_le_mul_left _ hc.2
    _ = C.radius * (G^20)^(k+1) := by rw [pow_mul]

theorem strict_of_precision (C : Certificate) (k u : ℕ) (hr : 1 < C.radius)
    (hc : C.radius^(43*k+42) ≤ (C.vertices^C.period)^(20*(k+1)))
    (hu : u * (C.vertices^C.period)^20 ≤ k+1) (hR : C.radius < 2^u) (he : Even C.radius) :
    C.radius^43 < (C.vertices^C.period)^20 := by
  have bound := single_precision C k u ⟨hr,hc⟩ hu hR
  have hv : Odd C.vertices := ⟨C.degree, vertex_count C⟩
  have oddR : Odd ((C.vertices^C.period)^20) := hv.pow.pow
  have evenL : Even (C.radius^43) := he.pow_of_ne_zero (by decide)
  exact lt_of_le_of_ne bound (fun eq => Nat.not_odd_iff_even.mpr evenL (eq ▸ oddR))

theorem every_precision (C : Certificate) (hR : 1 < C.radius)
    (h : C.radius^43 < (C.vertices^C.period)^20) (j : ℕ) :
    C.radius^(43*j+42) ≤ (C.vertices^C.period)^(20*(j+1)) := by
  calc
    _ ≤ C.radius^(43*(j+1)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (C.radius^43)^(j+1) := pow_mul ..
    _ ≤ ((C.vertices^C.period)^20)^(j+1) := Nat.pow_le_pow_left h.le _
    _ = _ := (pow_mul ..).symm

theorem checked_same_witness (C : Certificate) (k u : ℕ) (hr : 1 < C.radius)
    (hc : C.radius^(43*k+42) ≤ (C.vertices^C.period)^(20*(k+1)))
    (hu : u * (C.vertices^C.period)^20 ≤ k+1) (hR : C.radius < 2^u) (he : Even C.radius) :
    (∃ c : Certificate, 1 < c.radius ∧ c.radius^43 < (c.vertices^c.period)^20) ∧
      ∀ j : ℕ, C.radius^(43*j+42) ≤ (C.vertices^C.period)^(20*(j+1)) := by
  have hs := strict_of_precision C k u hr hc hu hR he
  exact ⟨⟨C,hr,hs⟩, every_precision C hr hs⟩

end SensitivityTrial


theorem solution (C : Certificate) (k u : ℕ) (hr : 1 < C.radius)
    (hc : C.radius^(43*k+42) ≤ (C.vertices^C.period)^(20*(k+1)))
    (hu : u * (C.vertices^C.period)^20 ≤ k+1) (hR : C.radius < 2^u) (he : Even C.radius) :
    (∃ c : Certificate, 1 < c.radius ∧ c.radius^43 < (c.vertices^c.period)^20) ∧
      ∀ j : ℕ, C.radius^(43*j+42) ≤ (C.vertices^C.period)^(20*(j+1)) := by
  exact SensitivityTrial.checked_same_witness C k u hr hc hu hR he
