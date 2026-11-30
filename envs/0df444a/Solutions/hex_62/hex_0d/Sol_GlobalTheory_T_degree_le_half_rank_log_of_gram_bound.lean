-- Prove2me | solution 1 for GlobalTheory.T.degree_le_half_rank_log_of_gram_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:37:00.052583+00:00
-- url     : https://prove2.me/submissions/16c05344-7431-4877-9f58-36e30b2c3e7c

import Mathlib
import Definitions.hex_2a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeHalfRankLogOfGramBound
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeHalfRankLogOfGramBoundStatement
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_TorusSlope_deg_le_half_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m r : ℕ) (h : HermFam K (Fin m → K)) (ε : Fin r → Fin m → K) (C : ℝ), 0 < C → LinearIndependent K ε → (∀ σ : K →+* ℂ, ((C : ℂ) • h.gram σ ε - 1).PosSemidef) → ∀ W : Submodule (𝓞 K) (Fin m → K), W ≤ Submodule.span (𝓞 K) (Set.range ε) → deg h W ≤ (latRank K W : ℝ) / 2 * Real.log C := by
  first | exact @GlobalTheory.TorusSlope.deg_le_half_log | exact GlobalTheory.TorusSlope.deg_le_half_log | (intros; apply GlobalTheory.TorusSlope.deg_le_half_log <;> assumption)
end _root_.GlobalTheory.T
