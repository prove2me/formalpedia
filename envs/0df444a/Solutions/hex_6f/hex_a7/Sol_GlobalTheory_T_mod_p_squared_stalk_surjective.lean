-- Prove2me | solution 1 for GlobalTheory.T.mod_p_squared_stalk_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:54:17.394066+00:00
-- url     : https://prove2.me/submissions/a666d274-c0e0-4adf-b22f-9108f31f4a17

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModPSquaredStalkSurjective
import Definitions.hex_17.hex_5f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ModPSquaredStalkSurjective
import Theorems.hex_78.hex_c6.Thm_GlobalTheory_DI_StalkKer_stalkMap_surjective_ker
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.LogPair GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Y X : Scheme.{0}) (g : Y ⟶ Sp (ZMod (p ^ 2))) (f : X ⟶ Sp (ZMod p)) (π : X ⟶ Y), IsPullback π f g (spMap (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))) → ∀ y : X, Function.Surjective (π.stalkMap y).hom ∧ ∀ z, (π.stalkMap y).hom z = 0 ↔ ∃ w, z = p * w := by
  first | exact @_root_.GlobalTheory.DI.StalkKer.stalkMap_surjective_ker | exact _root_.GlobalTheory.DI.StalkKer.stalkMap_surjective_ker | (intros; apply _root_.GlobalTheory.DI.StalkKer.stalkMap_surjective_ker <;> assumption)
end _root_.GlobalTheory.T
