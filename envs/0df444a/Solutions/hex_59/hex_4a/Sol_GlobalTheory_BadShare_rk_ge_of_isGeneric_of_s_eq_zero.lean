-- Prove2me | solution 1 for GlobalTheory.BadShare.rk_ge_of_isGeneric_of_s_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:24.053472+00:00
-- url     : https://prove2.me/submissions/2e7850f8-e88b-4126-abad-4ff4f878f38b

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_94.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependentStatement
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCosetStatement
import Definitions.hex_37.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelevantBruhatCellsLevelDatumStatement
import Definitions.hex_54.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirst
import Theorems.hex_03.hex_e6.Thm_GlobalTheory_BadShare_FirstRows_avg_eigen
import Theorems.hex_ae.hex_80.Thm_GlobalTheory_BadShare_FirstRows_avg_independent
import Theorems.hex_e8.hex_61.Thm_GlobalTheory_BadShare_FirstRows_card_le_rk
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_BadShare_FirstRows_exists_unit_coeff
import Theorems.hex_83.hex_fe.Thm_GlobalTheory_T_exists_relevant_bruhat_cells_levelDatum
import Theorems.hex_c2.hex_74.Thm_GlobalTheory_T_rank_levelDatum_idempotent_eq_of_same_shape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
open FirstRows
namespace GlobalTheory.BadShare
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (M : Type) [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (ρ : Representation ℂ (GG g N) M), IsGeneric ρ → ∀ L : Lev g N, L.sharp = true → L.s = 0 →
    (1 - 1 / (g : ℝ)) * (g : ℝ) ^ L.k ≤ (rk ρ L.e : ℝ) := by
  intro g hg N M _ _ _ ρ hρ L hL hs
  obtain ⟨L₁, hL₁, hco, x, hx0, hx⟩ := exists_unit_coeff ρ hρ
  let L' : Lev g N := { L with ψ := L₁.ψ, hψ := L₁.hψ, co := L₁.co }
  have hkN : L.k < N := by have := L.hk; omega
  have hmem : ∀ u, L'.Mem u → ∀ a b : Fin N, (a : ℕ) < L.k → (b : ℕ) = L.k → u.val a b = 0 := by
    intro u hu a b ha hb
    exact hu.2 hL a b (by simp [L', hs]) (by simpa [L', hs] using ha) (by simpa [L', hs] using hb)
  have hchi : ∀ u, L'.Mem u → L'.chi u = L₁.chi u := by
    intro u hu
    unfold Lev.chi
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e1 : L'.Edge a b ↔ ((b : ℕ) = a + 1 ∧ (a : ℕ) + 1 ≠ L.k) := by
      simp only [Lev.Edge, L', hL, hs, if_true]
      omega
    have e2 : L₁.Edge a b ↔ (b : ℕ) = a + 1 := by simp [Lev.Edge, hL₁]
    by_cases h1 : (b : ℕ) = a + 1
    · rw [if_pos (e2.2 h1)]
      by_cases h2 : (a : ℕ) + 1 = L.k
      · rw [if_neg (fun h => (e1.1 h).2 h2), hmem u hu a b (by omega) (by omega), mul_zero]
      · rw [if_pos (e1.2 ⟨h1, h2⟩)]
    · rw [if_neg (fun h => h1 (e1.1 h).1), if_neg (fun h => h1 (e2.1 h))]
  rw [GlobalTheory.T.rank_levelDatum_idempotent_eq_of_same_shape g N M ρ L L' rfl rfl rfl]
  have hg0 : (0 : ℝ) < g := Nat.cast_pos.2 hg.out.pos
  rcases Nat.eq_zero_or_pos L.k with hk | hk
  · have h1 := card_le_rk ρ L' (fun _ : Unit => x) (linearIndependent_unique_iff.2 hx0)
      fun _ u hu => by rw [hchi u hu]; exact hx u hu.1
    rw [Fintype.card_unit] at h1
    have h1 : (1 : ℝ) ≤ rk ρ L'.e := by exact_mod_cast h1
    have : 0 < 1 / (g : ℝ) := by positivity
    rw [hk, pow_zero]
    linarith
  · obtain ⟨R, hcard, hR, hχ⟩ := GlobalTheory.T.exists_relevant_bruhat_cells_levelDatum g N L₁ hL₁ hco L.k hk hkN
    have h1 := card_le_rk ρ L' _ (avg_independent ρ hL₁ hx0 hx hkN R hR hχ) fun w u hu => by
      rw [hchi u hu]; exact avg_eigen ρ hL₁ hx (hR w w.2).1 hu.1 (hmem u hu)
    rw [Fintype.card_coe] at h1
    have h2 : (((g - 1) * g ^ (L.k - 1) : ℕ) : ℝ) ≤ rk ρ L'.e := by exact_mod_cast hcard.trans h1
    rw [Nat.cast_mul, Nat.cast_sub hg.out.pos, Nat.cast_pow, Nat.cast_one] at h2
    refine le_of_eq_of_le ?_ h2
    obtain ⟨m, hm⟩ : ∃ m, L.k = m + 1 := ⟨L.k - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    field_simp
end GlobalTheory.BadShare
