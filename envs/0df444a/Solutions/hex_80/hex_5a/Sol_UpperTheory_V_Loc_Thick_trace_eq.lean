-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:34:34.657022+00:00
-- url     : https://prove2.me/submissions/7efcc6af-f18a-4471-9cc1-acbe3118f71c

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution {R R' n : Type} [CommRing R] [CommRing R'] [Fintype n] [DecidableEq n] (p : R →+* R')
    (hp : ∀ a, p a = 0 → IsNilpotent a) (N : ℕ) (hN : IsUnit (N : R)) (M M' : Matrix n n R)
    (hM : M ^ N = 1) (hM' : M' ^ N = 1) (h : p.mapMatrix M = p.mapMatrix M') : M.trace = M'.trace := by
  rcases N with _ | k
  · haveI : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using isUnit_zero_iff.1 (by simpa using hN))
    exact Subsingleton.elim _ _
  let U : Matrix n n R := ∑ i ∈ Finset.range (k + 1), M ^ i * M' ^ (k + 1 - i)
  have h1 : M * U = U * M' := by
    have e1 : M * U = ∑ i ∈ Finset.range (k + 1), M ^ (i + 1) * M' ^ (k + 1 + 1 - (i + 1)) := by
      simp only [U, Finset.mul_sum, ← mul_assoc, ← pow_succ', Nat.add_sub_add_right]
    have e2 : U * M' = ∑ i ∈ Finset.range (k + 1), M ^ i * M' ^ (k + 1 + 1 - i) := by
      simp only [U, Finset.sum_mul, mul_assoc, ← pow_succ]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      congr 2
      omega
    have e3 := (Finset.sum_range_succ' (fun i => M ^ i * M' ^ (k + 1 + 1 - i)) (k + 1)).symm.trans
      (Finset.sum_range_succ (fun i => M ^ i * M' ^ (k + 1 + 1 - i)) (k + 1))
    simp only [hM, pow_zero, one_mul, Nat.sub_zero, pow_succ M' (k + 1), hM', Nat.add_sub_cancel_left,
      pow_one] at e3
    rw [e1, e2]
    exact add_right_cancel e3
  have h2 : p.mapMatrix U = p.mapMatrix (((k + 1 : ℕ) : R) • (1 : Matrix n n R)) := by
    have : ∀ i ∈ Finset.range (k + 1), p.mapMatrix (M ^ i * M' ^ (k + 1 - i)) = 1 := by
      intro i hi
      have := Finset.mem_range.1 hi
      rw [map_mul, map_pow, h, ← map_pow, ← map_mul, ← pow_add, show i + (k + 1 - i) = k + 1 by omega, hM', map_one]
    rw [map_sum, Finset.sum_congr rfl this, Nat.cast_smul_eq_nsmul, map_nsmul, map_one]
    simp
  have h3 : IsUnit U.det := by
    have e : p (U.det - ((k + 1 : ℕ) : R) ^ Fintype.card n) = 0 := by
      rw [map_sub, RingHom.map_det, h2, ← RingHom.map_det, Matrix.det_smul, Matrix.det_one, mul_one, sub_self]
    have := (hp _ e).isUnit_add_right_of_commute (hN.pow (Fintype.card n)) (Commute.all _ _)
    simpa using this
  have h4 : M = U * M' * U⁻¹ := by
    rw [← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h3, Matrix.mul_one]
  rw [h4, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h3, Matrix.one_mul]
end UpperTheory.V.Loc.Thick
