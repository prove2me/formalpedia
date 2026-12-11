-- Prove2me | solution 1 for HodgeComputer.divergenceNumerator_scale
-- status  : ACCEPTED   (prove)
-- author  : @karlmpac
-- created : 2026-12-11T12:09:48.937185+00:00
-- url     : https://prove2.me/submissions/817916c8-0705-420c-afa8-8d28e339d7cb

import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

open HodgeComputer MvPolynomial
open scoped BigOperators

theorem solution {n : ℕ} (c D : AmbientPoly n) (N : Fin (n + 1) → AmbientPoly n) :
    divergenceNumerator (c * D) (fun i => c * N i) = c ^ 2 * divergenceNumerator D N := by
  simp only [divergenceNumerator, divergence, directional, pderiv_mul]
  conv_lhs =>
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  conv_rhs =>
    rw [mul_sub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
