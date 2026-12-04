-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Mat.map_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:14:16.362509+00:00
-- url     : https://prove2.me/submissions/a377163d-c717-4b53-a418-d0a2fb0dfc51

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {k k' : ι → ℕ} {K K' : Type} [Field K] [Field K'] {O O' : Subring K} {g h : Mat m K}
namespace GlobalTheory.FlagBundle
namespace Mat
theorem _root_.solution (g h : Mat m K) (φ : K →+* K') : (g * h).map φ = g.map φ * h.map φ :=
  funext fun _ => Matrix.map_mul
end Mat
end GlobalTheory.FlagBundle
