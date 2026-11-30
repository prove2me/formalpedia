-- Prove2me | solution 1 for QseriesFormalization.Ch10.contributes_iff_oriented_mem_L
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:46.192992+00:00
-- url     : https://prove2.me/submissions/0f8a5e4e-b879-4193-8cd0-681ccea69eac

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Theorems.hex_a4.hex_97.Thm_QseriesFormalization_Ch10_mem_L_iff_lambdaOf_ne_one_of_windowComp_zmod5
import Theorems.hex_54.hex_08.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_norm_eq_neg_prime
import Theorems.hex_f3.hex_cf.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_lambda_eq_neg_iota

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c) :
    Contributes x c.toSectorCert ↔ InL o.oriented := by
  have horient_norm := o.norm_eq_neg_prime hnorm
  have horient2 : toF4 o.oriented ≠ (0, 0) :=
    split_prime_mod2_nonzero hp hp10 (Or.inr horient_norm)
  rw [mem_L_iff_lambdaOf_ne_one_of_windowComp_zmod5
    o.oriented horient2 o.window_mod5]
  rw [o.lambda_eq_neg_iota hp hp10 hnorm]
  unfold Contributes
  have hfinite : ∀ z : ZMod 3, z ≠ 2 ↔ -z ≠ 1 := by decide
  exact hfinite (iotaCert x c.toSectorCert)
end QseriesFormalization.Ch10
