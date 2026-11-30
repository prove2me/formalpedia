-- Prove2me | solution 1 for Auto.aux_rv_complexComponentSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:16:39.564635+00:00
-- url     : https://prove2.me/submissions/371b5be1-7504-4781-8843-06438f319b2e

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

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (ε : Fin n → Fin 2) (f : Fin n → SchwartzMap (rteRealVector n) ℂ)
    (i : Fin n) (x : rteRealVector n) :
    aux_rv_complexComponentSchwartz ε f i x =
      complexComponent ε (fun i x ↦ f i x) i x := by
  unfold aux_rv_complexComponentSchwartz complexComponent
  split_ifs <;> rfl
end Auto
