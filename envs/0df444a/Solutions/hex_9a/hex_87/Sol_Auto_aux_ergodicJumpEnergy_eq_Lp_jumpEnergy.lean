-- Prove2me | solution 1 for Auto.aux_ergodicJumpEnergy_eq_Lp_jumpEnergy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:57:48.545324+00:00
-- url     : https://prove2.me/submissions/9523484a-7a1e-4d4b-846b-b3fb998a802a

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
public import Theorems.hex_37.hex_12.Thm_Auto_aux_ergodicAverageLp_enorm_sub

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {n J : ℕ} (hn : 0 < n)
    (S : aux_ErgodicSystem X μ n) (N : Fin (J + 1) → ℕ)
    (f : Fin n → X → ℂ) (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    aux_ergodicJumpEnergy S N f =
      ∑ j : Fin J, ‖aux_ergodicAverageLp hn S f hf (N j.succ) -
        aux_ergodicAverageLp hn S f hf (N j.castSucc)‖ₑ ^ 2 := by
  unfold aux_ergodicJumpEnergy
  apply Finset.sum_congr rfl
  intro j _
  rw [← aux_ergodicAverageLp_enorm_sub hn S f hf]
end Auto
