-- Prove2me | solution 1 for QseriesFormalization.Ch10.lambdaOf_epsInvMul_of_norm_eq_neg_split_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:57:57.328729+00:00
-- url     : https://prove2.me/submissions/fe603276-4196-4ee0-9087-aa5651201247

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Theorems.hex_98.hex_f2.Thm_QseriesFormalization_Ch10_epsMul_epsInvMul
import Theorems.hex_e6.hex_10.Thm_QseriesFormalization_Ch10_epsMul_eq_mul
import Theorems.hex_ec.hex_42.Thm_QseriesFormalization_Ch10_lambdaOf_eps
import Theorems.hex_6a.hex_76.Thm_QseriesFormalization_Ch10_norm_epsInvMul


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int)) :
    lambdaOf (epsInvMul x) = lambdaOf x - 1 := by
  have hinvnorm : PhiInt.norm (epsInvMul x) = -(p : Int) := by
    rw [norm_epsInvMul, hnorm]
  have hinv2 : toF4 (epsInvMul x) ≠ (0, 0) :=
    split_prime_mod2_nonzero hp hp10 (Or.inr hinvnorm)
  have hshift := lambdaOf_eps (epsInvMul x) hinv2
  rw [← epsMul_eq_mul, epsMul_epsInvMul] at hshift
  linear_combination -hshift
end QseriesFormalization.Ch10
