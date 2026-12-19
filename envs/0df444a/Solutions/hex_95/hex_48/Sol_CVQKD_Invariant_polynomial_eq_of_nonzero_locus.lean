-- Prove2me | solution 1 for CVQKD.Invariant.polynomial_eq_of_nonzero_locus
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:10.241815+00:00
-- url     : https://prove2.me/submissions/56ebfa43-7500-403c-b9ee-737bf4119df2

import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem solution {ι : Type*} (p q f : MvPolynomial ι ℂ)
    (hf : f ≠ 0) (h : ∀ x : ι → ℂ, eval x f ≠ 0 → eval x p = eval x q) : p = q := by
  have hzero : (p - q) * f = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hx : eval x f = 0
    · simp [hx]
    · simp [h x hx]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hf)
