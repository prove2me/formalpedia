-- Prove2me | solution 1 for GlobalTheory.T.intBilinFormToReal_mem_balancedPsdCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:07.792205+00:00
-- url     : https://prove2.me/submissions/d7f17c8b-5d8d-40fb-be89-05b11105fbb7

import Mathlib
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdConeStatement
import Theorems.hex_4d.hex_91.Thm_GlobalTheory_PolFan_toReal_mem_psdCone_of_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X] (β : LinearMap.BilinForm ℤ X), β ∈ balForms H.bar X → (∀ y, 0 ≤ β y y) → toReal β ∈ psdCone H.bar X := by
  first | exact @GlobalTheory.PolFan.toReal_mem_psdCone_of_nonneg | exact GlobalTheory.PolFan.toReal_mem_psdCone_of_nonneg | (intros; apply GlobalTheory.PolFan.toReal_mem_psdCone_of_nonneg <;> assumption)
end _root_.GlobalTheory.T
