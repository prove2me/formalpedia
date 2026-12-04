-- Prove2me | solution 1 for GlobalTheory.OrdLoc.NilpotentTwist.nil_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:20.51776+00:00
-- url     : https://prove2.me/submissions/3729cd88-afd9-47ab-a318-12d804f4aa88

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_04.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExpEqOneAddAddSq
import Definitions.hex_47.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_NilpotentTwistStatement
import Definitions.hex_25.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_IsUnitCharacterDiffAtChosenInertiaStatement
import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ChosenFrobeniusIsFrobeniusStatement
import Definitions.hex_7a.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_GaloisSubgroupLBasicPropertiesStatement
import Definitions.hex_78.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatingElementUnramifiedTwistEqPowMulUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.NilpotentTwist
namespace GlobalTheory.OrdLoc.NilpotentTwist
theorem _root_.solution {C : Type} [CommRing C] {t : C} (ht : IsNilpotent t) (z : C) : IsNilpotent (t * z) := by
  first
    | exact (Commute.all _ _).isNilpotent_mul_left ht
    | exact (Commute.all _ _).isNilpotent_mul_right ht
    | exact ht.mul_right (Commute.all _ _)
end GlobalTheory.OrdLoc.NilpotentTwist
