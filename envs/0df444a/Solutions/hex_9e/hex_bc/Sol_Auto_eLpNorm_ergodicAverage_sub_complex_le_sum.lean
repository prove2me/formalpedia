-- Prove2me | solution 1 for Auto.eLpNorm_ergodicAverage_sub_complex_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:17:32.610681+00:00
-- url     : https://prove2.me/submissions/9c068361-a7d8-4fdf-a212-d3fec0d85178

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
public import Theorems.hex_b8.hex_6f.Thm_Auto_aux_norm_complexComponentPhase
public import Theorems.hex_df.hex_f0.Thm_Auto_aux_ergodicAverage_sub_complex_expand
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
    {μ : Measure X} {n : ℕ} (S : aux_ErgodicSystem X μ n)
    (N M : ℕ) (f : Fin n → X → ℂ)
    (hmem : ∀ ε : Fin n → Fin 2,
      MemLp (fun x ↦ aux_realErgodicAverage S N (complexComponent ε f) x -
        aux_realErgodicAverage S M (complexComponent ε f) x) 2 μ) :
    eLpNorm (fun x ↦ ergodicAverage S N f x - ergodicAverage S M f x) 2 μ ≤
      ∑ ε : Fin n → Fin 2, eLpNorm
        (fun x ↦ aux_realErgodicAverage S N (complexComponent ε f) x -
          aux_realErgodicAverage S M (complexComponent ε f) x) 2 μ := by
  let g : (Fin n → Fin 2) → X → ℂ := fun ε ↦ aux_complexComponentPhase ε • fun x ↦
    ((aux_realErgodicAverage S N (complexComponent ε f) x -
      aux_realErgodicAverage S M (complexComponent ε f) x : ℝ) : ℂ)
  have hsum : eLpNorm (∑ ε, g ε) 2 μ ≤ ∑ ε, eLpNorm (g ε) 2 μ := by
    refine eLpNorm_sum_le ?_ (by norm_num)
    intro ε _
    have hcast : MemLp (fun x ↦
        ((aux_realErgodicAverage S N (complexComponent ε f) x -
          aux_realErgodicAverage S M (complexComponent ε f) x : ℝ) : ℂ)) 2 μ := by
      simpa using (hmem ε).continuousLinearMap_comp Complex.ofRealCLM
    dsimp [g]
    exact (hcast.const_smul (aux_complexComponentPhase ε)).aestronglyMeasurable
  calc
    eLpNorm (fun x ↦ ergodicAverage S N f x - ergodicAverage S M f x) 2 μ =
        eLpNorm (∑ ε, g ε) 2 μ := by
      apply eLpNorm_congr_ae
      filter_upwards [] with x
      simpa [g, smul_eq_mul] using aux_ergodicAverage_sub_complex_expand S N M f x
    _ ≤ ∑ ε, eLpNorm (g ε) 2 μ := hsum
    _ = ∑ ε : Fin n → Fin 2, eLpNorm
        (fun x ↦ aux_realErgodicAverage S N (complexComponent ε f) x -
          aux_realErgodicAverage S M (complexComponent ε f) x) 2 μ := by
      apply Finset.sum_congr rfl
      intro ε _
      dsimp [g]
      rw [eLpNorm_const_smul]
      have hphase : ‖aux_complexComponentPhase ε‖ₑ = 1 := by
        have hnn : ‖aux_complexComponentPhase ε‖₊ = 1 :=
          NNReal.eq (aux_norm_complexComponentPhase ε)
        simpa [enorm_eq_nnnorm] using
          congrArg (fun r : NNReal ↦ (r : ENNReal)) hnn
      rw [hphase, one_mul]
      apply eLpNorm_congr_norm_ae
      filter_upwards [] with x
      exact Complex.norm_real _
end Auto
