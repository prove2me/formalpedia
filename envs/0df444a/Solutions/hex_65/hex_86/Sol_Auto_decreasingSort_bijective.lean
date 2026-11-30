-- Prove2me | solution 1 for Auto.decreasingSort_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:37:58.689131+00:00
-- url     : https://prove2.me/submissions/60b43e6b-23cc-4048-b336-adbd5c69cedb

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
theorem _root_.solution {J : ℕ} (d : Fin J → ℝ) :
    Function.Bijective (decreasingSort d) := by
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
  change Function.Bijective (fun i ↦ (e i).val)
  constructor
  · intro i j hij
    apply e.injective
    exact Indexed.ext hij
  · intro x
    obtain ⟨i, hi⟩ := e.surjective ⟨x⟩
    exact ⟨i, congrArg Indexed.val hi⟩
end Auto
