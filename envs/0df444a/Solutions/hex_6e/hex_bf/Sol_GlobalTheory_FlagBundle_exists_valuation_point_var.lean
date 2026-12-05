-- Prove2me | solution 1 for GlobalTheory.FlagBundle.exists_valuation_point_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:56.077275+00:00
-- url     : https://prove2.me/submissions/4f9006e0-d836-4080-86f0-eaff03df3ff4

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_0f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGenericStatement
import Definitions.hex_8a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagLiftGenericPointSpecializesResidue
import Theorems.hex_7f.hex_70.Thm_GlobalTheory_FlagBundle_exists_valuation_point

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
namespace GlobalTheory.FlagBundle
theorem _root_.solution {F : Type} [Field F] (Y : Var F) (y : Y.X) :
    ∃ (V : ValuationSubring Y.Fn) (v : Sp V ⟶ Y.X), spMap (algebraMap V Y.Fn) ≫ v = (ratOf Y).pt ∧
      v (IsLocalRing.closedPoint V) = y :=
  exists_valuation_point (ratOf Y) y
end GlobalTheory.FlagBundle
