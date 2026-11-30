-- Prove2me | solution 1 for Auto.twistedAverageAtScale_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:11:16.151248+00:00
-- url     : https://prove2.me/submissions/7ba66915-c185-42d4-84a4-66408629e736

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
public import Theorems.hex_cd.hex_8a.Thm_Auto_unitIntervalKernel_memLp
public import Theorems.hex_41.hex_a5.Thm_Auto_scaleKernel_memLp
public import Theorems.hex_03.hex_3c.Thm_Auto_aux_twistedAverage_memLp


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
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) {t : ℝ} (ht : 0 < t) :
    MemLp (fun x ↦ Auto.rteTwistedAverageAtScale t unitIntervalKernel
      (fun i y ↦ f i y) x) 2 volume := by
  change MemLp (Auto.twistedAverage
    (scaleKernel t unitIntervalKernel) (fun i x ↦ f i x)) 2 volume
  exact Auto.aux_twistedAverage_memLp hn f
    (scaleKernel t unitIntervalKernel) (scaleKernel_memLp unitIntervalKernel_memLp ht)
end Auto
