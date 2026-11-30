-- Prove2me | solution 1 for HsVirial.integral_hardSphereOmega_eq_sign_mul_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:14.540769+00:00
-- url     : https://prove2.me/submissions/3d41a571-f6c1-4731-a29e-a924d9023560

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_27.hex_9c.Thm_HsVirial_hardSphereOmega_eq_sign_mul_abs

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k d : Nat} [NeZero k] :
    (∫ r : HardSphereConfiguration k d, hardSphereOmega r) =
      (-1 : ℝ) ^ (k - 1) *
        ∫ r : HardSphereConfiguration k d, |hardSphereOmega r| := by
  calc
    (∫ r : HardSphereConfiguration k d, hardSphereOmega r) =
        ∫ r : HardSphereConfiguration k d,
          (-1 : ℝ) ^ (k - 1) * |hardSphereOmega r| := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun r => hardSphereOmega_eq_sign_mul_abs r)
    _ = (-1 : ℝ) ^ (k - 1) *
        ∫ r : HardSphereConfiguration k d, |hardSphereOmega r| := by
      rw [integral_const_mul]
end HsVirial
