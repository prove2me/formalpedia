-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_clock_piecewise_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:19.680159+00:00
-- url     : https://prove2.me/submissions/5e5d79c3-2a43-4197-8237-1887281ac298

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Theorems.hex_47.hex_fa.Thm_UnitaryProducts_Paper_rounded_clock_partition
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated
public import Theorems.hex_06.hex_80.Thm_UnitaryProducts_Paper_regulated_evolution
public import Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 1 ≤ N)
    (V : ℝ → 𝕄) (hV : IsEvolution (fun t ↦ H ((⌊(N : ℝ) * t / T + 1 / 2⌋ : ℝ) / N)) V 0 T) :
    V T = UnitaryProducts.pieceProduct (roundedClockDuration T N)
      (fun j : ℕ ↦ H (j/N)) (N+1) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let τ := roundedClockDuration T N
  obtain ⟨hτ, hswT, hp⟩ := rounded_clock_partition H T N hT hN
  have hHerm : ∀ t ∈ Icc 0 T,
      ((fun t ↦ H ((⌊(N : ℝ) * t / T + 1 / 2⌋ : ℝ) / N)) t).IsHermitian := by
    intro t ht
    apply hH
    have hr0 : 0 ≤ (N:ℝ) * t / T := div_nonneg (mul_nonneg hN0.le ht.1) hT.le
    have hr1 : (N:ℝ) * t / T ≤ N := by
      rw [div_le_iff₀ hT]; exact mul_le_mul_of_nonneg_left ht.2 hN0.le
    have hq0 : (0:ℤ) ≤ ⌊(N:ℝ) * t / T + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
    have hq1 : ⌊(N:ℝ) * t / T + 1 / 2⌋ ≤ (N:ℤ) := by rw [Int.floor_le_iff]; push_cast; linarith
    exact ⟨div_nonneg (Int.cast_nonneg hq0) hN0.le, (div_le_one hN0).mpr (by exact_mod_cast hq1)⟩
  have hreg := piecewise_regulated (fun t ↦ H ((⌊(N : ℝ) * t / T + 1 / 2⌋ : ℝ) / N))
    (UnitaryProducts.switchTime τ) (fun j : ℕ ↦ H (j/N)) (N+1) hp
  rw [UnitaryProducts.switchTime_zero, hswT] at hreg
  obtain ⟨U, -, huniq, -, hpiece⟩ := regulated_evolution hT hHerm hreg
  exact (huniq V hV ⟨hT.le, le_rfl⟩).trans
    (hpiece τ (fun j : ℕ ↦ H (j/N)) (N+1) hτ hswT hp)
end UnitaryProducts.Paper
