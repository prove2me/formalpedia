-- Prove2me | solution 1 for GlobalTheory.T.constant_fibre_rank_stalk_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T21:02:28.11312+00:00
-- url     : https://prove2.me/submissions/3f4b9339-3238-4bd3-9ab2-a4ea222625ed

import Mathlib
import Definitions.hex_8d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantFibreRankStalkRank
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_3a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantFibreRankStalkRankStatement
import Theorems.hex_32.hex_bd.Thm_GlobalTheory_CompanionTheory_PerfVB_rankAtStalk_eq_of_finrank_fibres


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [AddCommGroup K] [Module R K] [Module.Finite R K] [Module.Projective R K] (g : ℕ), (∀ (k : Type) [Field k] [Algebra R k], Module.finrank k (k ⊗[R] K) = g) → ∀ p : PrimeSpectrum R, Module.rankAtStalk K p = g := by
  first | exact @GlobalTheory.CompanionTheory.PerfVB.rankAtStalk_eq_of_finrank_fibres | exact GlobalTheory.CompanionTheory.PerfVB.rankAtStalk_eq_of_finrank_fibres | (intros; apply GlobalTheory.CompanionTheory.PerfVB.rankAtStalk_eq_of_finrank_fibres <;> assumption)
end _root_.GlobalTheory.T
