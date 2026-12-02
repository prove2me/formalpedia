-- Prove2me | solution 1 for UpperTheory.V.B5.higherStickelberger_det_exists_int_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:01.959405+00:00
-- url     : https://prove2.me/submissions/4c0ecbff-0b7d-4a6c-b5d1-1fa4d9dce0cc

import Definitions.hex_73.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_ExistsIntHigherStickelbergerDenomSmul
import Definitions.hex_ce.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Detprod
import Definitions.hex_2c.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Chcard
import Definitions.hex_16.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_NormCharEvalHigherStickelbergerLe
import Definitions.hex_62.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_GroupRingCharEvalStickelbergerYNeZeroOfParity
import Definitions.hex_c3.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Detint
import Theorems.hex_1d.hex_d3.Thm_P2M_UpperTheory_V_B5_card_Qc__9a0471384f06
import Theorems.hex_7d.hex_1f.Thm_UpperTheory_V_B5_card_signedInvolutionChar_eq_card_involutionQuotient
import Theorems.hex_2e.hex_0f.Thm_UpperTheory_V_B5_denY_pos
import Theorems.hex_80.hex_a3.Thm_UpperTheory_V_B5_detR_coefMap
import Theorems.hex_01.hex_29.Thm_UpperTheory_V_B5_detR_smul
import Theorems.hex_c3.hex_19.Thm_UpperTheory_V_B5_det_mul_quotientByOrderTwo_eq_prod_charEval
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_ee.hex_cc.Thm_UpperTheory_V_B5_exists_int_higherStickelbergerDenom_smul
import Theorems.hex_10.hex_1b.Thm_UpperTheory_V_B5_groupRingCharEval_stickelbergerY_ne_zero_of_parity
import Theorems.hex_0f.hex_c2.Thm_UpperTheory_V_B5_norm_charEval_higherStickelberger_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single



set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
namespace UpperTheory.V.B5
theorem _root_.solution :
    ∀ {N : ℕ} [NeZero N] {Γ : Type} [CommGroup Γ] [Finite Γ] (π : (ZMod N)ˣ →* Γ) (a : ℕ) (ha : a.Coprime N) (k : ℕ), 2 ≤ a → 2 ≤ k → π (-1) ≠ 1 → ∃ X : ℤ, X ≠ 0 ∧ X.natAbs ≤ bdX N a k ^ (Nat.card Γ / 2) ∧ (X : ℚ) = (denY N k : ℚ) ^ (Nat.card Γ / 2) * detR (π (-1)) ((-1) ^ k) (yEl k a ha π) := by
  intro N _ Γ _ _ π a ha k h2a hk hc
  have hN : 2 ≤ N := by
    by_contra h
    have h0 := NeZero.ne N
    obtain rfl : N = 1 := by omega
    exact hc (by rw [Subsingleton.elim (-1 : (ZMod 1)ˣ) 1, map_one])
  have hcc : π (-1) * π (-1) = 1 := by rw [← map_mul]; simp
  have hε : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  haveI : NeZero (Monoid.exponent Γ : ℂ) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨z, hz⟩ := exists_int_higherStickelbergerDenom_smul π a ha k (by omega)
  have hX : ((detR (π (-1)) ((-1) ^ k) z : ℤ) : ℚ) =
      (denY N k : ℚ) ^ (Nat.card Γ / 2) * detR (π (-1)) ((-1) ^ k) (yEl k a ha π) := by
    rw [← detR_coefMap, hz, detR_smul, card_Qc' hcc hc]
  have hp := det_mul_quotientByOrderTwo_eq_prod_charEval (A := ℚ) (Ω := ℂ) (π (-1)) ((-1) ^ k) hcc hc hε (yEl k a ha π)
  have hD : (0 : ℚ) < denY N k := by exact_mod_cast denY_pos (by omega) (by omega)
  refine ⟨_, ?_, ?_, hX⟩
  · have : algebraMap ℚ ℂ (detR (π (-1)) ((-1) ^ k) (yEl k a ha π)) ≠ 0 := by
      rw [hp]
      exact Finset.prod_ne_zero_iff.2 fun χ _ => groupRingCharEval_stickelbergerY_ne_zero_of_parity π χ.1 a ha k hN h2a hk (by simpa using χ.2)
    intro h
    rw [h, Int.cast_zero, eq_comm, mul_eq_zero] at hX
    rcases hX with h | h
    · exact (pow_pos hD _).ne' h
    · exact this (by rw [h, map_zero])
  · have h1 : ‖algebraMap ℚ ℂ (detR (π (-1)) ((-1) ^ k) (yEl k a ha π))‖ ≤ (sizeY N a k : ℝ) ^ (Nat.card Γ / 2) := by
      rw [hp, norm_prod, ← card_Qc' hcc hc, ← card_signedInvolutionChar_eq_card_involutionQuotient (Ω := ℂ) _ _ hcc hc hε, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun χ _ => norm_charEval_higherStickelberger_le π χ.1 a ha k hN (by omega)
    have h2 : (((detR (π (-1)) ((-1) ^ k) z).natAbs : ℕ) : ℝ) = ‖algebraMap ℚ ℂ ((detR (π (-1)) ((-1) ^ k) z : ℤ) : ℚ)‖ := by
      rw [map_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    have h3 : (((detR (π (-1)) ((-1) ^ k) z).natAbs : ℕ) : ℝ) ≤ ((bdX N a k ^ (Nat.card Γ / 2) : ℕ) : ℝ) := by
      rw [h2, hX, map_mul, norm_mul, map_pow, norm_pow, map_natCast, Complex.norm_natCast, bdX]
      push_cast
      rw [mul_pow]
      gcongr
    exact_mod_cast h3
end UpperTheory.V.B5
