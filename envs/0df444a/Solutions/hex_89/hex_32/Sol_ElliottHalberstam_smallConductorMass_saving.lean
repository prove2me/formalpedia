-- Prove2me | solution 1 for ElliottHalberstam.smallConductorMass_saving
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:26:26.229523+00:00
-- url     : https://prove2.me/submissions/d9e7e056-fbc6-495d-b511-8940875e596a

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor
import Theorems.hex_88.hex_c0.Thm_ElliottHalberstam_sum_inv_totient_le_sq
import Theorems.hex_ec.hex_64.Thm_ElliottHalberstam_siegelWalfisz
import Theorems.hex_8e.hex_07.Thm_ElliottHalberstam_sum_smallConductorMass_le

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem EPsi_nonneg (x : ℝ) (q : ℕ) : 0 ≤ EPsi x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ D Q : ℕ, (D : ℝ) ≤ Real.log x ^ B → (Q : ℝ) ≤ x →
      ∑ q ∈ Icc 1 Q, smallConductorMass x D q ≤ K * x / Real.log x ^ A := by
  obtain ⟨C, hC, hsw⟩ := siegelWalfisz (A + B + B + 2) (by linarith)
  refine ⟨8 * C, by positivity, fun x hx D Q hD hQ ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  let w := C * x / Real.log x ^ (A + B + B + 2)
  have hw : 0 ≤ w := by unfold w; positivity
  have hs : ∑ d ∈ Icc 2 D, (d : ℝ) * EPsi x d ≤ Real.log x ^ B * (Real.log x ^ B * w) := by
    calc
      _ ≤ ∑ _d ∈ Icc 2 D, Real.log x ^ B * w := by
        refine sum_le_sum fun d hd ↦ ?_
        obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
        exact mul_le_mul ((Nat.cast_le.mpr hd₂).trans hD) (hsw x hx d (by omega))
          (EPsi_nonneg x d) (by positivity)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr (by omega : D + 1 - 2 ≤ D)).trans hD) (by positivity)
  refine (sum_smallConductorMass_le x D Q).trans ?_
  calc
    _ ≤ 8 * Real.log x ^ 2 * (Real.log x ^ B * (Real.log x ^ B * w)) :=
      mul_le_mul (sum_inv_totient_le_sq hx hQ) hs
        (sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg d) (EPsi_nonneg x d)) (by positivity)
    _ = _ := by
      unfold w
      rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_two]
      field_simp
