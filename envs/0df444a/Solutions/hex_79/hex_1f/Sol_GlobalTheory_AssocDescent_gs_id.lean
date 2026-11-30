-- Prove2me | solution 1 for GlobalTheory.AssocDescent.gs_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:08:59.568327+00:00
-- url     : https://prove2.me/submissions/1af17b38-98ff-4611-9a6b-785b2673bea5

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}
namespace GlobalTheory.AssocDescent
theorem _root_.solution (x : X) (U : X.Opens) (h : x ∈ U) (a : Γ(X, U)) :
    gs (𝟙 X) x U a = (X.presheaf.germ U x h).hom a := gs_eq (𝟙 X) x U h a
end GlobalTheory.AssocDescent
