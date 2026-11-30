-- Prove2me | solution 1 for Auto.aux_complexComponent_memLp_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:21:22.827534+00:00
-- url     : https://prove2.me/submissions/181a4a75-4d3a-445d-bccd-df94b80fbd03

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
theorem _root_.solution {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (ε : Fin n → Fin 2) (f : Fin n → X → ℂ)
    (p : Fin n → ℝ≥0∞) (hf : ∀ i, MemLp (f i) (p i) μ) (i : Fin n) :
    MemLp (complexComponent ε f i) (p i) μ := by
  change MemLp (fun x ↦ if ε i = 0 then (f i x).re else (f i x).im) (p i) μ
  by_cases hε : ε i = 0
  · simpa [hε] using (hf i).re
  · simpa [hε] using (hf i).im
end Auto
