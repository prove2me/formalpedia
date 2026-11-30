-- Prove2me | solution 1 for GlobalTheory.taylorPoly_iteratedFDeriv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:14.712559+00:00
-- url     : https://prove2.me/submissions/b14afa66-e003-4803-bdee-12a785eb3324

import Mathlib
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBound
import Theorems.hex_ea.hex_a0.Thm_GlobalTheory_norm_iteratedFDeriv_diag_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ (m a : ℕ) (x : V), ‖iteratedFDeriv ℝ a (fun y => ∑ j ∈ Finset.range (m + 1),
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => y)) x‖ ≤ |A| * |ρ| ^ a * Real.exp (|ρ| * ‖x‖) := by
  intro V _ _ _ ψ A ρ hψ m a x
  have hcd : ∀ j ∈ Finset.range (m + 1), ContDiff ℝ (a : ℕ) (fun y : V =>
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => y)) := by
    intro j _
    have h1 : ContDiff ℝ (a : ℕ) (fun y : V => iteratedFDeriv ℝ j ψ 0 (fun _ => y)) :=
      (iteratedFDeriv ℝ j ψ 0).contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
    exact h1.const_smul _
  rw [iteratedFDeriv_sum hcd, Finset.sum_apply]
  set t := |ρ| * ‖x‖ with ht
  have ht0 : 0 ≤ t := by positivity

  set h : ℕ → ℝ := fun j => if a ≤ j then |A| * |ρ| ^ a * (t ^ (j - a) / ((j - a) ! : ℝ)) else 0 with hh
  have hterm : ∀ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ a (fun y : V =>
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => y)) x‖ ≤ h j := by
    intro j _
    have hsm : (fun y : V => ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => y))
        = ((j ! : ℝ))⁻¹ • (fun y : V => iteratedFDeriv ℝ j ψ 0 (fun _ => y)) := rfl
    rw [hsm, iteratedFDeriv_const_smul_apply (f := fun y : V => iteratedFDeriv ℝ j ψ 0 (fun _ => y))
      ((((iteratedFDeriv ℝ j ψ 0).contDiff (n := ⊤)).comp (contDiff_pi.2 fun _ => contDiff_id)).contDiffAt.of_le
        (by exact_mod_cast le_top)), norm_smul]
    have hb := norm_iteratedFDeriv_diag_le (iteratedFDeriv ℝ j ψ 0) a x
    have hM : ‖iteratedFDeriv ℝ j ψ 0‖ ≤ |A| * |ρ| ^ j := by
      calc _ ≤ A * ρ ^ j := hψ j 0
        _ ≤ |A * ρ ^ j| := le_abs_self _
        _ = |A| * |ρ| ^ j := by rw [abs_mul, abs_pow]
    have hinv : ‖((j ! : ℝ))⁻¹‖ = ((j ! : ℝ))⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hinv]
    by_cases haj : a ≤ j
    · simp only [hh, if_pos haj]
      have hfac : ((j ! : ℝ))⁻¹ * (j.descFactorial a : ℝ) = (((j - a) ! : ℝ))⁻¹ := by
        have := Nat.factorial_mul_descFactorial haj
        have hpos : (0 : ℝ) < ((j - a) ! : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < (j ! : ℝ) := by positivity
        field_simp
        norm_cast
        rw [mul_comm]
        exact this
      calc ((j ! : ℝ))⁻¹ * ‖iteratedFDeriv ℝ a (fun y : V => iteratedFDeriv ℝ j ψ 0 (fun _ => y)) x‖
          ≤ ((j ! : ℝ))⁻¹ * ((j.descFactorial a : ℝ) * ‖iteratedFDeriv ℝ j ψ 0‖ * ‖x‖ ^ (j - a)) := by
            gcongr
        _ = (((j - a) ! : ℝ))⁻¹ * ‖iteratedFDeriv ℝ j ψ 0‖ * ‖x‖ ^ (j - a) := by
            rw [← hfac]; ring
        _ ≤ (((j - a) ! : ℝ))⁻¹ * (|A| * |ρ| ^ j) * ‖x‖ ^ (j - a) := by gcongr
        _ = |A| * |ρ| ^ a * (t ^ (j - a) / ((j - a) ! : ℝ)) := by
            have : j = a + (j - a) := by omega
            rw [ht, mul_pow]
            conv_lhs => rw [this, pow_add]
            rw [show a + (j - a) - a = j - a by omega]
            ring
    · simp only [hh, if_neg haj]
      have hz : j.descFactorial a = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      rw [hz, Nat.cast_zero, zero_mul, zero_mul] at hb
      have : ‖iteratedFDeriv ℝ a (fun y : V => iteratedFDeriv ℝ j ψ 0 (fun _ => y)) x‖ = 0 :=
        le_antisymm hb (norm_nonneg _)
      rw [this, mul_zero]
  have hh0 : ∀ j, 0 ≤ h j := by
    intro j; simp only [hh]; split_ifs <;> positivity
  calc _ ≤ ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ a (fun y : V =>
        ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => y)) x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (m + 1), h j := Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range (a + (m + 1)), h j :=
        Finset.sum_le_sum_of_subset_of_nonneg (by intro y hy; simp only [Finset.mem_range] at hy ⊢; omega) (fun j _ _ => hh0 j)
    _ = ∑ i ∈ Finset.range (m + 1), h (a + i) := by
        rw [Finset.sum_range_add]
        have : ∑ j ∈ Finset.range a, h j = 0 :=
          Finset.sum_eq_zero (fun j hj => by
            have hja := Finset.mem_range.1 hj
            simp only [hh]
            rw [if_neg (by omega)])
        rw [this, zero_add]
    _ = |A| * |ρ| ^ a * ∑ i ∈ Finset.range (m + 1), t ^ i / (i ! : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hh, if_pos (Nat.le_add_right a i), Nat.add_sub_cancel_left]
    _ ≤ |A| * |ρ| ^ a * Real.exp t := by
        gcongr
        exact Real.sum_le_exp_of_nonneg ht0 _
end GlobalTheory
