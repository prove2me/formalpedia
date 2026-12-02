-- Prove2me | solution 1 for UnitaryProducts.Paper.truncation_bits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:37.40598+00:00
-- url     : https://prove2.me/submissions/11a21aba-da2f-4c04-b8d8-f61c3b90eb88

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Theorems.hex_2d.hex_90.Thm_UnitaryProducts_Paper_truncation_error
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_52.hex_25.Thm_UnitaryProducts_abs_sub_truncBits_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_d6.hex_42.Thm_UnitaryProducts_maxEntryNorm_le_of_entry_components
public import Theorems.hex_0e.hex_05.Thm_UnitaryProducts_switchTime_succ
public import Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero
public import Theorems.hex_7d.hex_d0.Thm_UnitaryProducts_truncBits_neg
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution (k : ℕ) :
    (∀ x, (truncation (d := d) k).1 (-x) = -(truncation (d := d) k).1 x) ∧
    (∀ (H : ℝ → 𝕄) (T : ℝ), ∀ t ∈ Icc 0 T, ∀ i j,
      |UnitaryProducts.truncBits k (H t i j).re-(H t i j).re| ≤ ((2:ℝ)^k)⁻¹ ∧
      |UnitaryProducts.truncBits k (H t i j).im-(H t i j).im| ≤ ((2:ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄), A.IsHermitian →
      ((truncation k).2.2.1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (truncation k).2.2.1 A i j = 0) ∧
      (sparsity 1 (A-(truncation k).2.2.1 A)).2 ≤
        Real.sqrt 2 * ((2 : ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄) (s : ℕ), A.IsHermitian → (sparsity s A).1 →
      ‖A-(truncation k).2.2.1 A‖ ≤ Real.sqrt 2*s*((2:ℝ)^k)⁻¹) ∧
    (∀ (H U : ℝ → 𝕄) (τ : ℕ → ℝ) (G : ℕ → 𝕄) (n s : ℕ), 0 < n →
      (∀ j, 0 < τ j) →
      IsRegulated H 0 (UnitaryProducts.switchTime τ n) →
      (∀ t ∈ Icc 0 (UnitaryProducts.switchTime τ n), (H t).IsHermitian) →
      (∀ t ∈ Icc 0 (UnitaryProducts.switchTime τ n), (sparsity s (H t)).1) →
      IsEvolution H U 0 (UnitaryProducts.switchTime τ n) →
      (∀ j < n, ∀ t ∈ Ioo (UnitaryProducts.switchTime τ j) (UnitaryProducts.switchTime τ (j+1)),
        (truncation k).2.2.1 (H t) = G j) →
      ‖(piecewiseData ((truncation k).2.2.2 H) 0 (UnitaryProducts.switchTime τ n)).2
        (UnitaryProducts.switchTime τ) G n-U (UnitaryProducts.switchTime τ n)‖ ≤
        Real.sqrt 2*s*((2 : ℝ)^k)⁻¹*UnitaryProducts.switchTime τ n) := by
  -- (i), oddness.
  have hodd : ∀ x, (truncation (d := d) k).1 (-x) = -(truncation (d := d) k).1 x :=
    UnitaryProducts.truncBits_neg k
  -- (ii), max norm: Hermitian and zero-preserving by `truncation_error` (2); an entry error with
  -- real and imaginary parts at most `2^{-k}` has modulus at most `√2·2^{-k}`.
  have hpoint : ∀ A : 𝕄, A.IsHermitian →
      ((truncation k).2.2.1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (truncation k).2.2.1 A i j = 0) ∧
      (sparsity 1 (A-(truncation k).2.2.1 A)).2 ≤ Real.sqrt 2*((2:ℝ)^k)⁻¹ := by
    intro A hA
    have hp := truncation_error.2.1 _ hodd A hA
    exact ⟨hp.1, hp.2.1, UnitaryProducts.maxEntryNorm_le_of_entry_components (by positivity)
      fun i j ↦ ⟨UnitaryProducts.abs_sub_truncBits_le k (A i j).re,
        UnitaryProducts.abs_sub_truncBits_le k (A i j).im⟩⟩
  -- (iii): the Schur test of `truncation_error` (2) and the max-norm bound.
  have hnorm : ∀ (A : 𝕄) (s : ℕ), A.IsHermitian → (sparsity s A).1 →
      ‖A-(truncation k).2.2.1 A‖ ≤ Real.sqrt 2*s*((2:ℝ)^k)⁻¹ := by
    intro A s hA hs
    exact ((truncation_error.2.1 _ hodd A hA).2.2 s hs).trans
      ((mul_le_mul_of_nonneg_left (hpoint A hA).2.2 (Nat.cast_nonneg s)).trans_eq (by ring))
  -- (ii), entrywise: `|[x]_k - x| ≤ 2^{-k}` for the real and imaginary parts.
  refine ⟨hodd, fun H T t ht i j ↦
    ⟨by simpa only [abs_sub_comm] using UnitaryProducts.abs_sub_truncBits_le k (H t i j).re,
      by simpa only [abs_sub_comm] using UnitaryProducts.abs_sub_truncBits_le k (H t i j).im⟩,
    hpoint, hnorm, ?_⟩
  -- The product bound: `truncation_error` (3), then (iii) integrated over `[0,T]`.
  intro H U τ G n s hn hτ hr hH hs hU hc
  have hFr : IsRegulated (fun t ↦ (truncation k).2.2.1 (H t))
      0 (UnitaryProducts.switchTime τ n) := by
    simpa only [UnitaryProducts.switchTime_zero] using
      piecewise_regulated (fun t ↦ (truncation k).2.2.1 (H t)) (UnitaryProducts.switchTime τ) G n hc
  have hT : 0 ≤ UnitaryProducts.switchTime τ n := Finset.sum_nonneg fun j _ ↦ (hτ j).le
  have hb := truncation_error.2.2 H U τ G n _ hodd hn hτ hr hH hU hc
  have hi := ((hr.intervalIntegrable_on hT).sub (hFr.intervalIntegrable_on hT)).norm
  have he := intervalIntegral.integral_mono_on hT hi intervalIntegrable_const
    (fun t ht ↦ hnorm (H t) s (hH t ht) (hs t ht))
  have hcst : (∫ _t in (0:ℝ)..UnitaryProducts.switchTime τ n, Real.sqrt 2*s*((2:ℝ)^k)⁻¹) =
      Real.sqrt 2*s*((2:ℝ)^k)⁻¹*UnitaryProducts.switchTime τ n := by
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  simpa only [piecewiseData, UnitaryProducts.switchTime_succ, add_sub_cancel_left] using
    hb.trans (he.trans_eq hcst)
end UnitaryProducts.Paper
