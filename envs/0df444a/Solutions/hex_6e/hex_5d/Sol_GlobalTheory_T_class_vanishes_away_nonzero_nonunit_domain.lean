-- Prove2me | solution 1 for GlobalTheory.T.class_vanishes_away_nonzero_nonunit_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:34:47.427906+00:00
-- url     : https://prove2.me/submissions/d47c7657-283d-49d8-b571-f3cd681b4e97

import Mathlib
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomain
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_40.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomainStatement
import Theorems.hex_6f.hex_cb.Thm_GlobalTheory_EtC_classVanishesAway


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) (B : Type) [CommRing B] [IsDomain B], ¬ IsField B → IsUnit (q : B) → ∀ (n i : ℤ) (x : Ht q (sp B) n i), pull _ (spMap (algebraMap B (FractionRing B))) _ _ x = 0 → ∃ f : B, f ≠ 0 ∧ ¬ IsUnit f ∧ pull _ (spMap (algebraMap B (Localization.Away f))) _ _ x = 0 := by
  first | (exact @GlobalTheory.EtC.classVanishesAway) | (exact GlobalTheory.EtC.classVanishesAway) | (intros; apply GlobalTheory.EtC.classVanishesAway  <;> assumption)
end _root_.GlobalTheory.T
