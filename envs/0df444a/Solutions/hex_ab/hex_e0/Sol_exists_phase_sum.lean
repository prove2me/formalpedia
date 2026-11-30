-- Prove2me | solution 1 for exists_phase_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:20.206473+00:00
-- url     : https://prove2.me/submissions/77b88717-62e0-4203-b2fc-4b8629ea98d5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {n : ℕ} (z : Fin n → ℂ) :
    ∃ ω : Fin n → ℂ, (∀ i, ‖ω i‖ ≤ 1) ∧ ∑ i, ω i * z i = ((∑ i, ‖z i‖ : ℝ) : ℂ) := by
  classical
  refine ⟨fun i => if z i = 0 then 0 else (starRingEnd ℂ (z i)) / (‖z i‖ : ℂ), fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 h)]
  · push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp [h]
    · have hn : (‖z i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp
