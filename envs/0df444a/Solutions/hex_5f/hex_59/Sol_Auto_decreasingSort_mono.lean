-- Prove2me | solution 1 for Auto.decreasingSort_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:57:54.301456+00:00
-- url     : https://prove2.me/submissions/ff425aae-bc21-4c67-886d-6f2f1cd6138b

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {J : ℕ} (d : Fin J → ℝ) {i j : Fin J} (hij : i ≤ j) :
    d (decreasingSort d j) ≤ d (decreasingSort d i) := by
  unfold decreasingSort
  let X := Indexed J
  let key : X → Lex (OrderDual ℝ × Fin J) := fun j ↦
    toLex (OrderDual.toDual (d j.val), j.val)
  have hkey : Function.Injective key := by
    intro x y hxy
    have hsecond : x.val = y.val := by
      have := congrArg (fun z : Lex (OrderDual ℝ × Fin J) ↦ (ofLex z).2) hxy
      exact this
    exact Indexed.ext hsecond
  let inst : LinearOrder X := LinearOrder.lift' key hkey
  let e := @Fintype.orderIsoFinOfCardEq X inst _ J (by
    simpa [X] using Fintype.card_congr (indexedEquiv J))
  have he : e i ≤ e j := e.monotone hij
  change d (e j).val ≤ d (e i).val
  change key (e i) ≤ key (e j) at he
  rw [Prod.Lex.le_iff] at he
  rcases he with he | he
  · change d (e j).val < d (e i).val at he
    exact he.le
  · exact le_of_eq (congrArg OrderDual.ofDual he.1).symm
end Auto
