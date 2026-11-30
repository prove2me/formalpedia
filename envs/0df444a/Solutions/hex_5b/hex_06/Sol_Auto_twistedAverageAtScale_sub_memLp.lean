-- Prove2me | solution 1 for Auto.twistedAverageAtScale_sub_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:13:19.53729+00:00
-- url     : https://prove2.me/submissions/c4e51dcc-ee2d-4ed7-897e-db690a06beb3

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
public import Theorems.hex_ad.hex_96.Thm_Auto_twistedAverageAtScale_memLp

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    MemLp (fun x ↦ Auto.rteTwistedAverageAtScale s unitIntervalKernel
        (fun i y ↦ f i y) x -
      Auto.rteTwistedAverageAtScale t unitIntervalKernel
        (fun i y ↦ f i y) x) 2 volume :=
  (twistedAverageAtScale_memLp hn f hs).sub (twistedAverageAtScale_memLp hn f ht)
end Auto
