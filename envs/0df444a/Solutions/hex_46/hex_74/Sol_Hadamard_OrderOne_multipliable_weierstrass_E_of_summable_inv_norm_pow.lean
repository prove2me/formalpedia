-- Prove2me | solution 1 for Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:13:02.264657+00:00
-- url     : https://prove2.me/submissions/0f4cc7ba-4b68-40ab-ab88-4684b9feba87

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Theorems.hex_91.hex_c4.Thm_Hadamard_OrderOne_summable_norm_weierstrass_E_sub_one_of_summable_inv_norm_pow
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    Multipliable (fun i : ι => weierstrass_E p (s / z i)) := by
  have hsumm :
      Summable (fun i : ι => ‖weierstrass_E p (s / z i) - 1‖) :=
    summable_norm_weierstrass_E_sub_one_of_summable_inv_norm_pow (z := z) (p := p) hz0 h s
  have hmul : Multipliable (fun i : ι => 1 + (weierstrass_E p (s / z i) - 1)) :=
    multipliable_one_add_of_summable hsumm
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmul
end Hadamard.OrderOne
