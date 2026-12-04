-- Prove2me | solution 1 for Formalism.L2.G.sameUloc_of_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:06:16.357753+00:00
-- url     : https://prove2.me/submissions/f0e5ed66-0dc5-4665-b52e-6aba48d6935f

import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D)
namespace Formalism.L2.G
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (hJ : Joint0 X.lev0 u (T u)) :
    SameUloc X T u := hJ.Uloc_eq
end Formalism.L2.G
