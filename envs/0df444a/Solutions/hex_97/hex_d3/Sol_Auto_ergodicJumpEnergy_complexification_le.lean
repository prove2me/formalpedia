-- Prove2me | solution 1 for Auto.ergodicJumpEnergy_complexification_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:19:26.773429+00:00
-- url     : https://prove2.me/submissions/dac25023-03a7-4de4-baa5-b958d8afdfd1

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
public import Theorems.hex_33.hex_2c.Thm_Auto_aux_ergodicJumpEnergy_complexification_le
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
    {μ : Measure X} {n J : ℕ} (S : aux_ErgodicSystem X μ n)
    (N : Fin (J + 1) → ℕ) (f : Fin n → X → ℂ) (B : ℝ≥0∞)
    (hmem : ∀ ε : Fin n → Fin 2, ∀ j : Fin J,
      MemLp (fun x ↦ aux_realErgodicAverage S (N j.succ) (complexComponent ε f) x -
        aux_realErgodicAverage S (N j.castSucc) (complexComponent ε f) x) 2 μ)
    (hreal : ∀ ε : Fin n → Fin 2,
      aux_realErgodicJumpEnergy S N (complexComponent ε f) ≤ B) :
    aux_ergodicJumpEnergy S N f ≤ (2 : ℝ≥0∞) ^ (2 * n) * B := by
  let K : ℝ≥0∞ := Fintype.card (Fin n → Fin 2)
  calc
    aux_ergodicJumpEnergy S N f ≤ K *
        ∑ ε : Fin n → Fin 2, aux_realErgodicJumpEnergy S N (complexComponent ε f) := by
      exact aux_ergodicJumpEnergy_complexification_le S N f hmem
    _ ≤ K * ∑ _ε : Fin n → Fin 2, B := by
      gcongr with ε
      exact hreal ε
    _ = K * (K * B) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    _ = (2 : ℝ≥0∞) ^ (2 * n) * B := by
      have hK : K = (2 : ℝ≥0∞) ^ n := by
        simp [K]
      rw [hK, ← mul_assoc, ← pow_add]
      congr 2
      omega
end Auto
