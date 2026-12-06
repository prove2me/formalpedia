-- Prove2me | solution 1 for ssc_d1_geometric_remainder
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.31786+00:00
-- url     : https://prove2.me/submissions/82b51253-f6d8-4360-bcf8-3bb9bdab0637

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring


theorem solution {R : Type} [CommRing R] (p : ℕ) (a b : R)
    (zero : (2:R)^(p+1) = 0) (ha : (2:R) ∣ a) (hb : (2:R) ∣ b) :
    (1-b)*((Finset.range p).sum (fun j => a*b^j)) = a := by
  have vanish : a*b^p = 0 := by
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    rw [mul_pow]
    calc
      _ = (2:R)^(p+1) * (u*v^p) := by rw [pow_succ]; ring
      _ = 0 := by rw [zero,zero_mul]
  rw [← Finset.mul_sum]
  calc
    _ = a*((1-b)*(Finset.range p).sum (fun j => b^j)) := by ring
    _ = a*(1-b^p) := by rw [mul_neg_geom_sum]
    _ = _ := by rw [mul_sub, mul_one, vanish, sub_zero]
