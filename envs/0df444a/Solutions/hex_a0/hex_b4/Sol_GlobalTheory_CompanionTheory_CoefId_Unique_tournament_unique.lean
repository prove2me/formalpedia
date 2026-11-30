-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.tournament_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:12:05.329934+00:00
-- url     : https://prove2.me/submissions/b47a2704-c5c4-4f53-a2a6-372649b1af1c

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
import Theorems.hex_5c.hex_2e.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_pair_sum
import Theorems.hex_16.hex_b7.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_tZero_eq
import Theorems.hex_0d.hex_fb.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_lev_comp
import Theorems.hex_cb.hex_cf.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_rk_lt_of_lev
import Theorems.hex_8a.hex_f0.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_rk_lt_of_eq
import Theorems.hex_15.hex_73.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_sigma_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution : ∀ {n : ℕ} (lev : Fin n → ℕ), Monotone lev → ∀ L : Fin n → ℤ, StrictAnti L →
    (∀ a b, lev a = lev b → L a - L b = ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) →
    (∀ a b, lev a = lev b →
      score (tZero lev) a - ((a : ℕ) : ℤ) = score (tZero lev) b - ((b : ℕ) : ℤ)) →
    ∀ (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n × Fin n)), T ⊆ prs n →
    (∀ a, score T a = score (tZero lev) a + 2 * (L a - L (σ a))) → σ = 1 ∧ T = tZero lev := by
  intro n lev hlev L hL h3 h4 σ T hT hs
  have hσ : σ = 1 :=
    sigma_eq_one hlev h3 h4 σ T hT hs (lev_comp hlev hL σ T hT hs)
  refine ⟨hσ, ?_⟩
  subst hσ
  have hst : ∀ a, score T a = score (tZero lev) a := by
    intro a
    rw [hs a]
    simp
  have hr1 : ∀ a b, lev a < lev b → rk lev b ≤ rk lev a := fun a b h => (rk_lt_of_lev h).le
  have hr2 : ∀ a b, a < b → lev a = lev b → rk lev a ≤ rk lev b :=
    fun a b h h' => (rk_lt_of_eq h h').le
  have hsum : ∑ p ∈ prs n, (if p ∈ T then rk lev p.1 else rk lev p.2)
      = ∑ p ∈ prs n, max (rk lev p.1) (rk lev p.2) := by
    rw [← pair_sum (rk lev) T hT, ← tZero_eq lev hlev (rk lev) hr1 hr2]
    exact Finset.sum_congr rfl fun a _ => by rw [hst a]
  have hterm := (Finset.sum_eq_sum_iff_of_le (fun p _ => by
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _)).1 hsum
  ext p
  constructor
  · intro hp
    have hpp := hT hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hpp).2
    have h := hterm p hpp
    rw [if_pos hp] at h
    refine Finset.mem_filter.2 ⟨hpp, ?_⟩
    by_contra hc
    have he : lev p.1 = lev p.2 := le_antisymm (hlev hlt.le) (not_lt.1 hc)
    have h1 := rk_lt_of_eq hlt he
    have h2 := le_max_right (rk lev p.1) (rk lev p.2)
    omega
  · intro hp
    obtain ⟨hpp, hlt⟩ := Finset.mem_filter.1 hp
    by_contra hc
    have h := hterm p hpp
    rw [if_neg hc] at h
    have h1 := rk_lt_of_lev hlt
    have h2 := le_max_left (rk lev p.1) (rk lev p.2)
    omega
end GlobalTheory.CompanionTheory.CoefId.Unique
