-- Prove2me | solution 1 for GlobalTheory.T.le_of_countable_holomorphic_images_cover_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:51:32.808569+00:00
-- url     : https://prove2.me/submissions/743d6e89-cc3c-4e06-aa65-3bdec80ea1ff

import Mathlib
import Definitions.hex_c7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfCountableHolomorphicImagesCover
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfCountableHolomorphicImagesCoverStatement
import Theorems.hex_ea.hex_48.Thm_GlobalTheory_le_of_countable_holomorphic_images_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d d' : ℕ) (K : Type) [Countable K] (U : K → Set (Fin d → ℂ)) (f : K → (Fin d → ℂ) → (Fin d' → ℂ)) (W : Set (Fin d' → ℂ)), (∀ i, IsOpen (U i)) → (∀ i, DifferentiableOn ℂ (f i) (U i)) → IsOpen W → W.Nonempty → W ⊆ ⋃ i, f i '' U i → d' ≤ d := by
  first | exact @GlobalTheory.le_of_countable_holomorphic_images_cover | exact GlobalTheory.le_of_countable_holomorphic_images_cover | (intros; apply GlobalTheory.le_of_countable_holomorphic_images_cover <;> assumption)
end _root_.GlobalTheory.T
