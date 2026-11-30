-- Prove2me | solution 1 for GlobalTheory.LLower.tsum_one_div_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T18:37:34.684631+00:00
-- url     : https://prove2.me/submissions/13b74c2d-cbc4-47e7-b082-53af829464a4

import Mathlib
import Definitions.hex_b9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TsumOneDivRpowLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.LLower
namespace GlobalTheory.LLower
theorem _root_.solution {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ ≤ σ / (σ - 1) := by
  have hσ0 : 0 < σ := by linarith
  have anti : AntitoneOn (fun t : ℝ => t ^ (-σ)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici, Nat.cast_one] at hx hy
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)
  have integ : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Set.Ioi ((1 : ℕ) : ℝ)) := by
    simpa using integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one
  have nonneg : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ (fun t : ℝ => t ^ (-σ)) t := by
    intro t ht
    simp only [Set.mem_Ioi, Nat.cast_one] at ht
    exact Real.rpow_nonneg (by linarith) _
  have key := anti.tsum_comp_add_le_integral 1 integ nonneg
  have hI : ∫ t in Set.Ioi ((1 : ℕ) : ℝ), t ^ (-σ) = 1 / (σ - 1) := by
    rw [Nat.cast_one, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    have : σ - 1 ≠ 0 := by linarith
    have : -σ + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hI] at key
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ σ) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hσ)
    simpa [Nat.cast_add, Nat.cast_one] using this
  rw [hs.tsum_eq_zero_add]
  have heq : ∀ n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ σ = ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro n
    rw [Real.rpow_neg (by positivity), one_div]
    push_cast
    ring_nf
  simp only [heq] at *
  have h0 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ σ = 1 := by simp
  rw [h0]
  have : σ / (σ - 1) = 1 + 1 / (σ - 1) := by
    have : σ - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [this]
  linarith
end GlobalTheory.LLower
