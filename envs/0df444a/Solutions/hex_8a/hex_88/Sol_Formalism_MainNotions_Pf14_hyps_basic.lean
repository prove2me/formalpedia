-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.hyps_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:15:34.865537+00:00
-- url     : https://prove2.me/submissions/1b02cb3b-a13b-4b74-97b0-53e075d8d415

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Theorems.hex_6b.hex_e5.Thm_Formalism_MainNotions_Pf14_one_le_orbitWindowCount
import Theorems.hex_c3.hex_a2.Thm_Formalism_MainNotions_Pf14_rank_le_orbitWindowCount
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {C : ℝ} (hC : 1 ≤ C) {p n' m r : ℕ} {TT : Finset (Fin n')} {L₁ L₂ : ℕ} {de h x : ℝ}
    {lam0 : Fin n' → Fin (m + 1) → ℤ} {aT bT : Fin n' → ℤ} {a Y : ℝ} {cpp c0 Dp cStar : ℕ}
    (H : Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar) :
    Basic p n' m r TT L₁ de h x a Y := by
  obtain ⟨hp, hr, hOrb, hNsq, _, hrY, _, hNm, hL1, _, hcS, ha⟩ := H
  obtain ⟨_, h2L, hL2U, _⟩ := hOrb
  have hN1 : 1 ≤ orbitWindowCount r de h x := one_le_orbitWindowCount r de h x
  have hU0 : 0 < ⌈1 / de⌉₊ := by
    have : 0 < goodU de := by omega
    exact this
  have hde : 0 < de := one_div_pos.mp (Nat.ceil_pos.mp hU0)
  have hrN1 : r ≤ orbitWindowCount r de h x := rank_le_orbitWindowCount r de h x hde
  have hcard : 1 ≤ TT.card := by
    rcases Nat.eq_zero_or_pos TT.card with h0 | h0
    · rw [h0, mul_zero] at hNsq
      have : 1 ≤ orbitWindowCount r de h x ^ 2 := Nat.one_le_pow _ _ hN1
      omega
    · exact h0
  have hrN : r ≤ TT.card := by
    have h1 : r * r ≤ r * TT.card := le_trans (by rw [← sq]; exact Nat.pow_le_pow_left hrN1 2) hNsq
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hUG : goodU de ≤ goodG' r de h x := by
    show goodU de ≤ (orbitSmallMultiplicity r h x + 5) * ((6 * r + 1) * goodU de)
    calc goodU de = 1 * (1 * goodU de) := by rw [one_mul, one_mul]
      _ ≤ (orbitSmallMultiplicity r h x + 5) * ((6 * r + 1) * goodU de) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hY : (2 : ℝ) ≤ Y := le_trans (by exact_mod_cast hr) hrY
  have hmk : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
  have hc1 : (1 : ℝ) ≤ (TT.card : ℝ) := by exact_mod_cast hcard
  have hk2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    rw [sq]
    exact one_le_mul_of_one_le_of_one_le hmk hmk
  have hL1pos : 1 ≤ L₁ := by
    by_contra hcon
    have hL0 : L₁ = 0 := by omega
    rw [hL0] at hL1
    have hz : (p : ℝ) ^ (((0 : ℕ) : ℤ) - 1) = (p : ℝ)⁻¹ := by norm_num
    rw [hz] at hL1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hinv : (p : ℝ)⁻¹ * p = 1 := inv_mul_cancel₀ hp0.ne'
    have hinv0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
    have hp13 : (13 : ℝ) ≤ p := by exact_mod_cast hp
    have hY2 : (4 : ℝ) ≤ Y ^ 2 := by
      have := mul_le_mul hY hY (by norm_num) (le_trans (by norm_num) hY)
      rw [sq]
      linarith
    have hA : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (TT.card : ℝ) := one_le_mul_of_one_le_of_one_le hk2 hc1
    have hB := mul_le_mul hA hY2 (by norm_num) (le_trans zero_le_one hA)
    have hq := mul_le_mul_of_nonneg_left hp13 hinv0
    linarith
  have hk3 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
    rw [pow_succ]
    exact one_le_mul_of_one_le_of_one_le hk2 hmk
  have hr4 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have h2r : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have := mul_le_mul h2r h2r (by norm_num) (le_trans (by norm_num) h2r)
    rw [sq]
    linarith
  have hQ5 : (1 : ℝ) ≤ ((p : ℝ) ^ goodG' r de h x) ^ 5 := by
    have : 1 ≤ (p ^ goodG' r de h x) ^ 5 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hcs : (8 : ℝ) ≤ (cStar : ℝ) + ((r : ℝ) * TT.card * c0 + 2 * r * n' * cpp) := by
    have h9 : (8 : ℝ) ≤ cStar := by exact_mod_cast (by omega : 8 ≤ cStar)
    have h10 : (0 : ℝ) ≤ (r : ℝ) * TT.card * c0 + 2 * r * n' * cpp := by positivity
    linarith
  have e1 := mul_le_mul hC hk3 zero_le_one (le_trans zero_le_one hC)
  have e2 := mul_le_mul e1 hr4 (by norm_num) (le_trans (by norm_num) e1)
  have e3 := mul_le_mul e2 hc1 zero_le_one (le_trans (by norm_num) e2)
  have e4 := mul_le_mul e3 hQ5 zero_le_one (le_trans (by norm_num) e3)
  have e5 := mul_le_mul e4 hcs (by norm_num) (le_trans (by norm_num) e4)
  have e6 := mul_le_mul e5 hY (by norm_num) (le_trans (by norm_num) e5)
  have h2a : (2 : ℝ) ≤ a := le_trans (by norm_num) (le_trans e6 ha)
  exact ⟨hcard, h2a, hL1pos, hrN1, le_trans (by omega) hUG, hrN, by omega, hde, hY⟩
end Formalism.MainNotions.Pf14
