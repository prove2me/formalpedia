-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.coeffIn_pow
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:45:39.510084+00:00
-- url     : https://prove2.me/submissions/cf2ff063-7bf2-4576-b7b3-e931ea999a0c

import Definitions.hex_57.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_CoeffEvWMem
import Definitions.hex_f5.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SumLeSqrtCardMul
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_one {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B) :
    CoeffIn (D := D) (N := N) W 0 (1 : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B) := by
  intro β
  rw [MvPolynomial.coeff_one, pow_zero]
  split_ifs
  · exact Submodule.one_le.mp le_rfl
  · exact zero_mem _

open ReciprocityTheory.ChartRestriction.G.T0 MvPolynomial in
theorem aux_coeffIn_mul {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ} (W : Submodule R B)
    {m n : ℕ} {p q : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B}
    (hp : CoeffIn W m p) (hq : CoeffIn W n q) : CoeffIn W (m + n) (p * q) := by
  intro β
  rw [MvPolynomial.coeff_mul]
  refine Submodule.sum_mem _ (fun x hx => ?_)
  rw [pow_add]
  exact Submodule.mul_mem_mul (hp _) (hq _)
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open MvPolynomial
variable {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {D N : ℕ}
variable (W : Submodule R B)
theorem _root_.solution {m : ℕ} {p : MvPolynomial (Fin (D + 2) × Fin (N + 1)) B}
    (hp : CoeffIn W m p) (k : ℕ) : CoeffIn W (m * k) (p ^ k)  := by
  induction k with
  | zero => simpa using aux_coeffIn_one (D := D) (N := N) W
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact aux_coeffIn_mul W ih hp

