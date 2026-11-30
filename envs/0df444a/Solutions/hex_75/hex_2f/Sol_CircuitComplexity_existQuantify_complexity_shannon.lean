-- Prove2me | solution 1 for CircuitComplexity.existQuantify_complexity_shannon
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T10:15:44.116174+00:00
-- url     : https://prove2.me/submissions/cf51cca5-41fd-4528-b6d1-125b9c5dcddd

module
public import Definitions.hex_2b.hex_d5.Def_LeanPool_CircuitComplexity_Nondeterminism_Defs
public import Definitions.hex_cc.hex_28.Def_LeanPool_CircuitComplexity_AON_Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Definitions.hex_68.hex_b8.Def_LeanPool_CircuitComplexity_Internal_Nondeterminism
public import Definitions.hex_76.hex_98.Def_LeanPool_CircuitComplexity_Internal_ShannonUpper
public import Definitions.hex_f0.hex_46.Def_LeanPool_CircuitComplexity_Shannon
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_ac.hex_0e.Def_LeanPool_CircuitComplexity_Nondeterminism
public import Theorems.hex_2f.hex_44.Thm_CircuitComplexity_shannon_upper_bound


set_option autoImplicit true
@[expose] public section
public section
open CircuitComplexity
variable {k m : Nat}
namespace CircuitComplexity
theorem _root_.solution
    (f : BitString (k + m) → Bool) [NeZero m] (hm : 16 ≤ m) :
    Circuit.sizeComplexity Basis.andOr2 (existQuantify f) ≤ 18 * 2 ^ m / m :=
  shannon_upper_bound m hm (existQuantify f)
end CircuitComplexity
