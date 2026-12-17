-- Prove2me | solution 1 for GlobalTheory.T.integers_surjective_of_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:28.045886+00:00
-- url     : https://prove2.me/submissions/777f0dfe-63af-4b03-84ec-48c5b5a5d695

import Mathlib
import Definitions.hex_3c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiholomorphicLiftSystem
import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_11.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersSurjectiveOfRankOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_ca.Thm_GlobalTheory_UPel_HT_Datum_algebraMap_surjective_of_m_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p), D.m = 1 → Function.Surjective (algebraMap (𝓞 D.F) D.O) := by
  first | (exact @GlobalTheory.UPel.HT.Datum.algebraMap_surjective_of_m_eq_one) | (exact GlobalTheory.UPel.HT.Datum.algebraMap_surjective_of_m_eq_one) | (intros; apply GlobalTheory.UPel.HT.Datum.algebraMap_surjective_of_m_eq_one  <;> assumption)
end _root_.GlobalTheory.T
