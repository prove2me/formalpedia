-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mem_latticeInter_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:13.733891+00:00
-- url     : https://prove2.me/submissions/fe75dd89-e50a-4f50-bff2-e24d753810e7

import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_d5.hex_85.Def_Lemmata_GeneralBFactLeftAltForm_MQ
import Definitions.hex_0b.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsClearDenominators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {W : Type} [AddCommGroup W] [Module (KK O) W] [Module O W] [IsScalarTower O (KK O) W]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (M : Submodule O W) (L : Submodule (KK O) W) (x : L) : x ∈ latticeInter M L ↔ (x : W) ∈ M := Iff.rfl
end Formalism.MainNotions.G.GLWeightTheory
