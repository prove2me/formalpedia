-- Prove2me | solution 1 for GlobalTheory.T.fractionRing_away_etale_dedekind_artinian_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:26.045406+00:00
-- url     : https://prove2.me/submissions/58cfa224-f948-4939-85ff-cc161b13620a

import Mathlib
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReduced
import Mathlib
import Definitions.hex_80.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReducedStatement
import Theorems.hex_e8.hex_71.Thm_GlobalTheory_fractionRing_away_etale_isArtinian_isReduced


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B) (A' : Type) [CommRing A'] [Algebra B A'] [Algebra.Etale B A'], IsArtinianRing (FractionRing (Localization.Away (algebraMap B A' f))) ∧ IsReduced (FractionRing (Localization.Away (algebraMap B A' f))) := by
  first | (exact @GlobalTheory.fractionRing_away_etale_isArtinian_isReduced) | (exact GlobalTheory.fractionRing_away_etale_isArtinian_isReduced) | (intros; apply GlobalTheory.fractionRing_away_etale_isArtinian_isReduced <;> assumption)
end _root_.GlobalTheory.T
