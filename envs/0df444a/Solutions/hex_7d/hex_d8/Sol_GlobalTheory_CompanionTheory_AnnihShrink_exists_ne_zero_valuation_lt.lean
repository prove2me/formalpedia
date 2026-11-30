-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AnnihShrink.exists_ne_zero_valuation_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T12:17:06.975801+00:00
-- url     : https://prove2.me/submissions/e4afd156-2b78-4f1e-bdac-eb8e12825015

import Mathlib
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnihilatorWithinNhds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnnihShrink
namespace GlobalTheory.CompanionTheory.AnnihShrink
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [ValuativeRel.IsNontrivial k]
    (γ : ValueGroupWithZero k) (hγ : γ ≠ 0) : ∃ t : k, t ≠ 0 ∧ valuation k t < γ := by
  obtain ⟨γ₀, h0, h1⟩ := ValuativeRel.IsNontrivial.condition (R := k)
  obtain ⟨ε, hε0, hε1⟩ : ∃ ε : ValueGroupWithZero k, ε ≠ 0 ∧ ε < 1 := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨γ₀, h0, h⟩
    · exact ⟨γ₀⁻¹, inv_ne_zero h0, inv_lt_one_of_one_lt₀ h⟩
  obtain ⟨t, ht⟩ := valuation_surjective (K := k) (ε * γ)
  have hpos : 0 < γ := zero_lt_iff.mpr hγ
  refine ⟨t, ?_, ?_⟩
  · rw [← (valuation k).ne_zero_iff, ht]
    exact mul_ne_zero hε0 hγ
  · rw [ht]
    exact mul_lt_of_lt_one_left hpos hε1
end GlobalTheory.CompanionTheory.AnnihShrink
