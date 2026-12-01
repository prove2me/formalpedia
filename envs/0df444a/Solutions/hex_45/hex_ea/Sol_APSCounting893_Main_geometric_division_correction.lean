-- Prove2me | solution 1 for APSCounting893.Main.geometric_division_correction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T19:22:11.393052+00:00
-- url     : https://prove2.me/submissions/65bbd918-6a52-4c87-8f54-ed339ca5ff58

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma geometric_integer_reciprocal_identity (D B M : ℕ) (hDB : D≤B) :
    D*(∑ i∈Finset.range M,(B-D)^i*B^(M-1-i))+(B-D)^M=B^M := by
  have h := geom_sum₂_mul_add D (B-D) M
  rw [Nat.add_sub_of_le hDB] at h
  rw [geom_sum₂_comm B (B-D) M] at h
  simpa only [mul_comm] using h
lemma geometric_integer_reciprocal_error (N D B M : ℕ)
    (hD : 0<D) (hDB : D≤B) (hBD : B≤2*D) (hN : N<2^M) :
    N*(B-D)^M<B^M := by
  have hB : 0<B := hD.trans_le hDB
  have hR : 2*(B-D)≤B := by omega
  by_cases hZero : (B-D)^M=0
  · rw [hZero,mul_zero]
    exact pow_pos hB M
  · calc
      N*(B-D)^M < 2^M*(B-D)^M := Nat.mul_lt_mul_of_pos_right hN (Nat.pos_of_ne_zero hZero)
      _ = (2*(B-D))^M := (mul_pow _ _ _).symm
      _ ≤ B^M := Nat.pow_le_pow_left hR M
lemma reciprocal_floor_correction (N D V S R : ℕ) (hD : 0<D) (hV : 0<V)
    (hIdentity : D*S+R=V) (hError : N*R<V) :
    let q := N*S/V
    (if (q+1)*D≤N then q+1 else q)=N/D := by
  classical
  dsimp only
  let q := N*S/V
  have hLow : q*V≤N*S := Nat.div_mul_le_self _ _
  have hHigh : N*S<(q+1)*V := by
    simpa only [q,mul_comm] using Nat.lt_mul_div_succ (N*S) hV
  have hq : q≤N/D := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    have hh : (q*D)*V≤N*V := by nlinarith
    exact le_of_mul_le_mul_right hh hV
  have hqUpper : N/D≤q+1 := by
    have hDiv : (N/D)*D≤N := Nat.div_mul_le_self _ _
    have hBound : N≤(q+1)*D := by
      by_contra hh
      have hNat : (q+1)*D+1≤N := by omega
      nlinarith
    exact (Nat.div_le_of_le_mul (by simpa only [mul_comm] using hBound))
  change (if (q+1)*D≤N then q+1 else q)=N/D
  split_ifs with h
  · have hq' : q+1≤N/D := (Nat.le_div_iff_mul_le hD).mpr h
    omega
  · have hq' : N/D<q+1 := (Nat.div_lt_iff_lt_mul hD).mpr (by omega)
    omega
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma geometric_division_correction_proof (N D B M : ℕ)
    (hD : 0<D) (hDB : D≤B) (hBD : B≤2*D) (hN : N<2^M) :
    let S := ∑ i∈Finset.range M,(B-D)^i*B^(M-1-i)
    let q := N*S/B^M
    (if (q+1)*D≤N then q+1 else q)=N/D := by
  have hB : 0<B := hD.trans_le hDB
  exact reciprocal_floor_correction N D (B^M) _ ((B-D)^M) hD (pow_pos hB M)
    (geometric_integer_reciprocal_identity D B M hDB)
    (geometric_integer_reciprocal_error N D B M hD hDB hBD hN)
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution (N D B M : ℕ)
    (hD : 0<D) (hDB : D≤B) (hBD : B≤2*D) (hN : N<2^M) :
    let S := ∑ i∈Finset.range M,(B-D)^i*B^(M-1-i)
    let q := N*S/B^M
    (if (q+1)*D≤N then q+1 else q)=N/D := by
  exact geometric_division_correction_proof N D B M hD hDB hBD hN
