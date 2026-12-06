-- Prove2me | solution 1 for GlobalTheory.T.rank_at_stalk_invariant_differentials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:07:24.852214+00:00
-- url     : https://prove2.me/submissions/678a581c-45ba-4579-aa04-aa6e0f0b72d6

import Mathlib
import Definitions.hex_97.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtStalkInvariantDifferentials
import Mathlib
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_e5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveOfLocalBasis
import Definitions.hex_14.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtStalkInvariantDifferentialsStatement
import Theorems.hex_b4.hex_4b.Thm_GlobalTheory_WmodRank_rankAtStalk_wmod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (A : Over (Sp O)) [GrpObj A] (d : ℕ), GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega A) d → ∀ p : PrimeSpectrum O, Module.rankAtStalk (R := O) (GlobalTheory.SqZeroPt.Wmod A) p = d := by
  first | exact @GlobalTheory.WmodRank.rankAtStalk_wmod | exact GlobalTheory.WmodRank.rankAtStalk_wmod | (intros; apply GlobalTheory.WmodRank.rankAtStalk_wmod <;> assumption)
end _root_.GlobalTheory.T
