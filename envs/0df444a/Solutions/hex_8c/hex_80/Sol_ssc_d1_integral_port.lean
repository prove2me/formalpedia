-- Prove2me | solution 1 for ssc_d1_integral_port
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:32.067117+00:00
-- url     : https://prove2.me/submissions/71b7dbd3-59ca-47e9-bff4-da4d866ac1f4

import Definitions.hex_86.hex_3d.Def_SscSampleValue
import Theorems.hex_34.hex_5e.Thm_ssc_d1_centered_kernel
import Mathlib.Tactic.Ring


theorem solution {a : ℕ} (b t r : Ssc.D1.Grid a) :
    (Ssc.D1.integralPortShift b t (some r)).map Ssc.D1.dyadicIntegers.subtype =
      Ssc.D1.shiftedWeight b (b+t) r := by
  classical
  have lift : ∃ P : Polynomial Ssc.D1.dyadicIntegers, P.map Ssc.D1.dyadicIntegers.subtype=
      Ssc.D1.scalarPortShift b t (some r) := (ssc_d1_centered_kernel b r t).2.2.2
  rw [Ssc.D1.integralPortShift,dif_pos lift,lift.choose_spec]
  symm
  unfold Ssc.D1.scalarPortShift Ssc.D1.shiftAt Ssc.D1.shiftedWeight Ssc.D1.shiftedNumerator Ssc.D1.kernelPolynomial
  simp only [Polynomial.map_prod,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.prod_comp,Polynomial.add_comp,Polynomial.X_comp]
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  simp only [Int.coe_castRingHom,Ssc.D1.centeredGridRep,Int.cast_sub,Int.cast_natCast,
    Nat.cast_pow,Nat.cast_ofNat,Polynomial.C_sub]
  push_cast
  ring
