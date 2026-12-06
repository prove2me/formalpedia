-- Prove2me | solution 1 for GlobalTheory.T.exists_algHom_functionField_of_specializes_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:17.693829+00:00
-- url     : https://prove2.me/submissions/b929b97b-1444-4bdf-a8f1-f98cc42b399d

import Mathlib
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomFunctionFieldOfSpecializesGenericPoi
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_6e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomFunctionFieldOfSpecializesGenericPoiStatement
import Theorems.hex_79.hex_05.Thm_GlobalTheory_FlagBundle_exists_algHom_of_specializes_genericPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (Y : Var F) (K : Type) [Field K] [Algebra F K] (q : Sp K ⟶ Y.X), q (IsLocalRing.closedPoint K) ⤳ genericPoint Y.X → q ≫ Y.str = spMap (algebraMap F K) → ∃ ψ : Y.Fn →ₐ[F] K, q = spMap ψ.toRingHom ≫ (ratOf Y).pt := by
  first | exact @GlobalTheory.FlagBundle.exists_algHom_of_specializes_genericPoint | exact GlobalTheory.FlagBundle.exists_algHom_of_specializes_genericPoint | (intros; apply GlobalTheory.FlagBundle.exists_algHom_of_specializes_genericPoint <;> assumption)
end _root_.GlobalTheory.T
