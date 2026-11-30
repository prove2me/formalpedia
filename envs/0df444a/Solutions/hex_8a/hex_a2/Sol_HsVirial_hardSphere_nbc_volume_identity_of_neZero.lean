-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_volume_identity_of_neZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:41.224431+00:00
-- url     : https://prove2.me/submissions/e7d66498-f2e1-454d-bc81-4ad546c915ef

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_9b.hex_4f.Thm_HsVirial_integral_abs_hardSphereOmega_eq_sum_volume
import Theorems.hex_c2.hex_de.Thm_HsVirial_abs_integral_hardSphereOmega_eq_integral_abs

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
    {k d : Nat} [NeZero k] (_hk : 2 ≤ k) :
    (k.factorial : ℝ) *
        |hardSphereBk (k := k) (d := d)| =
      ∑ T ∈ treeUniverse (V := Fin k),
        hardSphereNBCVolume (k := k) (d := d) T := by
  have hfacpos : 0 < (k.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfacne : (k.factorial : ℝ) ≠ 0 := ne_of_gt hfacpos
  calc
    (k.factorial : ℝ) *
        |hardSphereBk (k := k) (d := d)| =
        (k.factorial : ℝ) *
          |(k.factorial : ℝ)⁻¹ *
            ∫ r : HardSphereConfiguration k d, hardSphereOmega r| := by
      rfl
    _ = ∫ r : HardSphereConfiguration k d, |hardSphereOmega r| := by
      rw [abs_mul, abs_inv, abs_of_pos hfacpos]
      rw [← mul_assoc, mul_inv_cancel₀ hfacne, one_mul]
      exact abs_integral_hardSphereOmega_eq_integral_abs
    _ = ∑ T ∈ treeUniverse (V := Fin k),
        hardSphereNBCVolume (k := k) (d := d) T := by
      exact integral_abs_hardSphereOmega_eq_sum_volume
end HsVirial
