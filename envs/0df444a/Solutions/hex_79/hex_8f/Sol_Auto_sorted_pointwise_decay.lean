-- Prove2me | solution 1 for Auto.sorted_pointwise_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:04:28.135494+00:00
-- url     : https://prove2.me/submissions/44ede10e-cd30-4f2f-aa02-751c0b02b70e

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
public import Theorems.hex_c9.hex_6b.Thm_Auto_sorted_prefix_energy_bound
public import Theorems.hex_00.hex_1d.Thm_Auto_sorted_prefix_lower
public import Theorems.hex_b9.hex_46.Thm_Auto_decay_constant_square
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
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (hNpos : ∀ j, 0 < N j)
    {r0 D : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0))
    (m : Fin J) :
    ‖a (N (decreasingSort (fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖) m).succ) -
      a (N (decreasingSort (fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖) m).castSucc)‖ ≤
      2 ^ (1 - 1 / r0) * √D * ((m.val + 1 : ℕ) : ℝ) ^ (-1 / r0) := by
  let d : Fin J → ℝ := fun j ↦ ‖a (N j.succ) - a (N j.castSucc)‖
  let x : ℝ := ((m.val + 1 : ℕ) : ℝ)
  have hx : 0 < x := by
    dsimp [x]
    positivity
  have hr0pos : 0 < r0 := by linarith
  have hupper := sorted_prefix_energy_bound a N hN hNpos hr0 hD hjump m
  have hlower := sorted_prefix_lower d (fun j ↦ norm_nonneg _) m
  have hbound : x * (d (decreasingSort d m)) ^ (2 : ℕ) ≤
      2 * D * (2 * x) ^ (1 - 2 / r0) := by
    calc
      x * (d (decreasingSort d m)) ^ (2 : ℕ) ≤
          ∑ j ∈ sortedPrefix d m, d j ^ (2 : ℕ) := hlower
      _ ≤ 2 * D * ((2 * (m.val + 1) : ℕ) : ℝ) ^ (1 - 2 / r0) := by
        simpa [d] using hupper
      _ = 2 * D * (2 * x) ^ (1 - 2 / r0) := by
        congr 3
        dsimp [x]
        norm_num
  let R : ℝ := 2 ^ (1 - 1 / r0) * √D * x ^ (-1 / r0)
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have hRmul : x * R ^ (2 : ℕ) = 2 * D * (2 * x) ^ (1 - 2 / r0) := by
    exact decay_constant_square hr0pos hD hx
  have hsq : (d (decreasingSort d m)) ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by
    refine le_of_mul_le_mul_left ?_ hx
    rw [hRmul]
    exact hbound
  change d (decreasingSort d m) ≤ _
  change d (decreasingSort d m) ≤ R
  exact le_of_sq_le_sq hsq hR
end Auto
