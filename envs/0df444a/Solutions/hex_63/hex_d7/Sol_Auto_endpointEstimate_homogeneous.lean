-- Prove2me | solution 1 for Auto.endpointEstimate_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:21:20.096321+00:00
-- url     : https://prove2.me/submissions/a45a82a8-c804-4fb2-b6b8-59cc78a5b881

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
public import Theorems.hex_d0.hex_ff.Thm_Auto_aux_main_twisted_theorem
public import Theorems.hex_15.hex_3a.Thm_Auto_endpointEnergy_homogeneous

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
    (J : ℕ) (hJ : 0 < J) (t : Fin (J + 1) → ℝ)
    (ht : StrictMono t) (htpos : ∀ j, 0 < t j)
    (f : Fin n → SchwartzMap (rteRealVector n) ℝ) :
    endpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 666) *
        ENNReal.ofReal ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n i) volume ^ 2 := by
  apply endpointEnergy_homogeneous (mainEndpointExponent n) (fun i ↦ by
    unfold mainEndpointExponent
    positivity) J t unitIntervalKernel
    (ENNReal.ofReal ((2 : ℝ) ^ 666) *
      ENNReal.ofReal ((J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℝ) + 2))))
  intro g hg
  exact Auto.aux_main_twisted_theorem hn J hJ t ht htpos g hg
end Auto
