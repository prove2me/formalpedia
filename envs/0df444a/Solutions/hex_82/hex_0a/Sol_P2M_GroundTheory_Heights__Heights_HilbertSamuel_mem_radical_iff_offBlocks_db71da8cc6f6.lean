-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_radical_iff_offBlocks_db71da8cc6f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:16.223717+00:00
-- url     : https://prove2.me/submissions/4f60f7ff-d6f3-4a5e-affb-ead5806eccf6

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
import Theorems.hex_92.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_block_zero_e9c3ec5057a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (I : Ideal (MvPolynomial (Σ k, ι k) ℂ)) {m : K → ℕ} (hm : ∀ k, 1 ≤ m k)
    {f : MvPolynomial (Σ k, ι k) ℂ} (hf : IsWeightedHomogeneous (blockWeight ι) f m) :
    f ∈ I.radical ↔ f ∈ vanishingIdeal ℂ (zeroLocus ℂ I ∩ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}) := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
  constructor
  · exact fun h => vanishingIdeal_anti_mono Set.inter_subset_left h
  · intro h x hx
    by_cases hU : ∀ k, ∃ i, x ⟨k, i⟩ ≠ 0
    · exact h x ⟨hx, hU⟩
    · push Not at hU
      obtain ⟨k, hk⟩ := hU
      exact eval_eq_zero_of_block_zero hm hf hk
end GroundTheory.Heights₂.Heights.HilbertSamuel
