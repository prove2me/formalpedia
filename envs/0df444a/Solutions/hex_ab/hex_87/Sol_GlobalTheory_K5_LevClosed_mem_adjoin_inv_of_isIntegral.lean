-- Prove2me | solution 1 for GlobalTheory.K5.LevClosed.mem_adjoin_inv_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:28:53.481269+00:00
-- url     : https://prove2.me/submissions/12f3f23d-62da-46ae-bff0-c46a0863a6cb

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelAdjoinRootsIntegrallyClosedQuotient
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_KumDlog_IsDer_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.LevClosed
open Polynomial
namespace GlobalTheory.K5.LevClosed
theorem _root_.solution {R K : Type*} [CommRing R] [Field K] [Algebra R K] {z : K}
    (hz : z ≠ 0) (hi : IsIntegral R z) : z ∈ Algebra.adjoin R {z⁻¹} := by
  obtain ⟨f, hm, hf⟩ := hi
  letI : Invertible z := invertibleOfNonzero hz
  have h1 := eval₂_reverse_mul_pow (algebraMap R K) z f
  rw [hf, invOf_eq_inv] at h1
  have h2 : eval₂ (algebraMap R K) z⁻¹ f.reverse = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ hz)
  have h3 := divX_mul_X_add f.reverse
  rw [coeff_zero_reverse, hm.leadingCoeff] at h3
  have h4 := congrArg (eval₂ (algebraMap R K) z⁻¹) h3
  rw [h2, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, map_one] at h4
  have hzz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  have h5 : z = -(aeval z⁻¹ (divX f.reverse)) := by
    rw [aeval_def]
    linear_combination z * h4 - eval₂ (algebraMap R K) z⁻¹ (divX f.reverse) * hzz
  have hm' : -(aeval z⁻¹ (divX f.reverse)) ∈ Algebra.adjoin R {z⁻¹} :=
    neg_mem (aeval_mem_adjoin_singleton R _)
  rwa [← h5] at hm'
end GlobalTheory.K5.LevClosed
