-- Prove2me | solution 1 for GlobalTheory.BasePrimes.modEq_one_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:27:56.648489+00:00
-- url     : https://prove2.me/submissions/d51c3a6a-caad-4222-bd81-46c5ca4e8e04

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Theorems.hex_ab.hex_78.Thm_Formalism_L2_Col_Primes_natCast_dvd_intCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BasePrimes
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.BasePrimes
theorem _root_.solution (s : 𝓞 E →+* 𝓞 E) {a : 𝓞 E} {T c : ℕ} (ha : a * s a = (T : 𝓞 E))
    (h : (c : 𝓞 E) ∣ a - 1) : T ≡ 1 [MOD c] := by
  obtain ⟨y, hy⟩ := h
  have h1 : a = 1 + (c : 𝓞 E) * y := by
    rw [← hy]
    ring
  have h2 : s a = 1 + (c : 𝓞 E) * s y := by
    rw [h1, map_add, map_one, map_mul, map_natCast]
  have h3 : (c : 𝓞 E) ∣ (((T : ℤ) - 1 : ℤ) : 𝓞 E) := by
    refine ⟨y + s y + (c : 𝓞 E) * (y * s y), ?_⟩
    push_cast
    rw [← ha, h2]
    nth_rewrite 1 [h1]
    ring
  exact (Nat.modEq_iff_dvd.2 (Primes.natCast_dvd_intCast h3)).symm
end GlobalTheory.BasePrimes
