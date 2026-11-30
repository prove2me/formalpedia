-- Prove2me | solution 1 for GlobalTheory.TateGlue.map_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:04:22.845763+00:00
-- url     : https://prove2.me/submissions/bfe1fee9-b43d-4bf7-be0c-4edbda67b2bb

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue
namespace GlobalTheory.TateGlue
theorem _root_.solution {G : Type} [CommGroup G] (N P : ℕ) (f : G → G) (hf : ∀ a b, f (a * b) = f a * f b) (a b : G) :
    f (glue N P a b) = glue N P (f a) (f b) := by
  let φ : G →* G := MonoidHom.mk' f hf
  change φ (glue N P a b) = glue N P (φ a) (φ b)
  simp only [glue, map_mul, map_zpow]
end GlobalTheory.TateGlue
