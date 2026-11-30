-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_stdHyp_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:30:48.701569+00:00
-- url     : https://prove2.me/submissions/f2646cdb-3ae1-43cc-8b39-0aef0b16ddad

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_b8.hex_1e.Thm_Formalism_MainNotions_S_Inh_amp_lam_allGaps
import Theorems.hex_f8.hex_a9.Thm_Formalism_MainNotions_S_Inh_amp_lam_hc
import Theorems.hex_07.hex_68.Thm_Formalism_MainNotions_S_Inh_amp_interlace
import Theorems.hex_7a.hex_70.Thm_Formalism_MainNotions_S_Inh_amp_shape
import Theorems.hex_b8.hex_2b.Thm_Formalism_MainNotions_S_Inh_amp_lam_abs
import Theorems.hex_87.hex_3a.Thm_Formalism_MainNotions_S_Inh_amp_u_abs
import Theorems.hex_e4.hex_48.Thm_Formalism_MainNotions_S_Inh_amp_position
import Theorems.hex_8a.hex_bd.Thm_Formalism_MainNotions_S_Inh_amp_cut
import Theorems.hex_24.hex_78.Thm_Formalism_MainNotions_S_Inh_amp_u_hc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (Ch Cg : ℝ) (hCh : 0 ≤ Ch) (k r : ℕ) (hk : 4 ≤ k) (ε : Fin (2 * r + k + 1) → Bool) :
    ∃ (lam : Fin (2 * r + k + 1) → ℝ) (u u' : Fin k → ℝ) (b : ℝ),
      IsHCParam u ∧ IsHCParam u' ∧
      StdHyp Ch Cg k r ε lam u u 1 1 1 b ∧ u ≠ u' ∧ StdHyp Ch Cg k r ε lam u u' 1 1 1 b := by
  obtain ⟨N, hNX⟩ := exists_nat_ge (|Cg * ((2 * r + 2 : ℕ) : ℝ) ^ 3| +
    |Cg * ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)| +
    |Cg * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7| + 2 * |Cg * ((r : ℝ) + 1) ^ 2| + 7)
  have a1 := abs_nonneg (Cg * ((2 * r + 2 : ℕ) : ℝ) ^ 3)
  have a2 := abs_nonneg (Cg * ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3))
  have a3 := abs_nonneg (Cg * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7)
  have a4 := abs_nonneg (Cg * ((r : ℝ) + 1) ^ 2)
  have b1 := le_abs_self (Cg * ((2 * r + 2 : ℕ) : ℝ) ^ 3)
  have b2 := le_abs_self (Cg * ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3))
  have b3 := le_abs_self (Cg * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7)
  have b4 := le_abs_self (Cg * ((r : ℝ) + 1) ^ 2)
  have hN7 : (7 : ℝ) ≤ N := by linarith
  have hN : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 9 * (2 * r + k + 1) + 9 * N * (2 * r + k + 1) := ⟨_, rfl⟩
  have hMr : (M : ℝ) = 9 * ((2 * r + k + 1 : ℕ) : ℝ) + 9 * (N : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) := by
    rw [hM]; push_cast; ring
  have hn1 : (1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 * r + k + 1 := by omega
    exact_mod_cast this
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have p4 : (N : ℝ) ≤ (N : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) := le_mul_of_one_le_right hN0 hn1
  have hb1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by rw [hMr]; linarith
  have hp : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ (2 * (M : ℝ)) ^ x := fun x hx => Real.one_le_rpow hb1 hx
  have hδ : (0 : ℝ) < (N : ℝ) - 1 / 2 ∧ (N : ℝ) - 1 / 2 < N := ⟨by linarith, by linarith⟩
  have hh : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < N := ⟨by norm_num, by linarith⟩
  have hbv : Cg * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7 ≤ (M : ℝ) - (((2 * r + k + 1 : ℕ) : ℝ) - 1) / 2 := by
    rw [hMr]; linarith
  have hgap : GapAtLeast ε (amp_lam k r N M) (Cg * ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
      (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)) := by
    intro a b hab
    exact amp_lam_allGaps k r N M _ (by linarith) a b (fun h => hab (by rw [h]))
  have hm0 : (0 : ℝ) ≤ Ch * ((2 * r + 2 : ℕ) : ℝ) := mul_nonneg hCh (Nat.cast_nonneg _)
  obtain ⟨hne, hcut⟩ := amp_cut k r N hk |Cg * ((r : ℝ) + 1) ^ 2| a4 (by linarith)
  refine ⟨amp_lam k r N M, amp_u k r N (1 / 2), amp_u k r N ((N : ℝ) - 1 / 2), 2 * (M : ℝ),
    amp_u_hc k r N _ 0 le_rfl (by linarith) (by norm_num),
    amp_u_hc k r N _ ((N : ℤ) - 1) (by linarith) le_rfl (by push_cast; ring), ?_, hne, ?_⟩
  · exact ⟨amp_lam_hc k r N M hN, amp_interlace k r N M _ hh.1 hh.2 hN, amp_interlace k r N M _ hh.1 hh.2 hN,
      one_pos, hp _ hCh, by rw [inv_one]; exact hp _ hCh, le_rfl, le_rfl, hp _ hm0, hp _ hm0,
      amp_lam_abs k r N M hN hM, amp_u_abs k r N M _ hh.1 hh.2 hN hM, amp_u_abs k r N M _ hh.1 hh.2 hN hM,
      amp_lam_allGaps k r N M _ (by linarith), hgap, ⟨_, hbv, amp_shape k r N M _ hh.1 hh.2 hN hM⟩,
      Or.inl ⟨rfl, amp_position k r N M hk hN _ (by linarith)⟩⟩
  · obtain ⟨a, b, hc, hl⟩ := hcut
    exact ⟨amp_lam_hc k r N M hN, amp_interlace k r N M _ hh.1 hh.2 hN, amp_interlace k r N M _ hδ.1 hδ.2 hN,
      one_pos, hp _ hCh, by rw [inv_one]; exact hp _ hCh, le_rfl, le_rfl, hp _ hm0, hp _ hm0,
      amp_lam_abs k r N M hN hM, amp_u_abs k r N M _ hh.1 hh.2 hN hM, amp_u_abs k r N M _ hδ.1 hδ.2 hN hM,
      amp_lam_allGaps k r N M _ (by linarith), hgap, ⟨_, hbv, amp_shape k r N M _ hh.1 hh.2 hN hM⟩,
      Or.inr ⟨hne, a, b, hc, le_trans b4 hl⟩⟩
end Formalism.MainNotions.S.Inh
