-- Prove2me | solution 1 for Auto.aux_realErgodicJump_memLp_of_energy_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:23:29.850705+00:00
-- url     : https://prove2.me/submissions/0a51470b-9b01-4551-a86a-b6fe64963823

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
public import Theorems.hex_b4.hex_68.Thm_Auto_aux_realErgodicAverage_sub_aestronglyMeasurable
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
theorem _root_.solution {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {n J : ℕ}
    (S : aux_ErgodicSystem X μ n) (N : Fin (J + 1) → ℕ)
    (f : Fin n → X → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (j : Fin J) (B : ℝ≥0∞) (hBtop : B ≠ ∞)
    (henergy : aux_realErgodicJumpEnergy S N f ≤ B) :
    MemLp (fun x ↦ aux_realErgodicAverage S (N j.succ) f x -
      aux_realErgodicAverage S (N j.castSucc) f x) 2 μ := by
  let d : X → ℝ := fun x ↦ aux_realErgodicAverage S (N j.succ) f x -
    aux_realErgodicAverage S (N j.castSucc) f x
  let q : Fin J → ℝ≥0∞ := fun k ↦ eLpNorm
    (fun x ↦ aux_realErgodicAverage S (N k.succ) f x -
      aux_realErgodicAverage S (N k.castSucc) f x) 2 μ
  change MemLp d 2 μ
  refine ⟨?_, ?_⟩
  · simpa only [d] using aux_realErgodicAverage_sub_aestronglyMeasurable S
      (N j.succ) (N j.castSucc) f hf
  · have hsingle : eLpNorm d 2 μ ^ 2 ≤ aux_realErgodicJumpEnergy S N f := by
      unfold aux_realErgodicJumpEnergy
      change eLpNorm d 2 μ ^ 2 ≤ ∑ k, q k ^ 2
      have hdq : q j = eLpNorm d 2 μ := by rfl
      rw [← hdq]
      exact Finset.single_le_sum (s := Finset.univ) (f := fun k ↦ q k ^ 2)
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)
    have hpowtop : eLpNorm d 2 μ ^ 2 < ∞ :=
      lt_of_le_of_lt (hsingle.trans henergy) (lt_top_iff_ne_top.mpr hBtop)
    exact (ENNReal.pow_lt_top_iff.mp hpowtop).resolve_right (by norm_num)
end Auto
