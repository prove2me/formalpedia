-- Prove2me | solution 1 for UpperTheory.V.Sd.heckeEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:41:25.055452+00:00
-- url     : https://prove2.me/submissions/bcdab718-e942-4040-a448-bcac3b4f87c2

import Definitions.hex_85.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ConstSmall
import Definitions.hex_85.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformModel
import Definitions.hex_53.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TwoNeZeroNat
import Definitions.hex_ba.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HeckeEx
import Theorems.hex_86.hex_ac.Thm_UpperTheory_Reformulated_B_hecke_existence_heckeEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CongruenceSubgroup UpperHalfPlane ModularForm UpperTheory.V.Af
open scoped MatrixGroups ModularForm Manifold
namespace UpperTheory.V.Sd
theorem _root_.solution :
    UpperTheory.V.Sd.HeckeEx :=
  _root_.UpperTheory.Reformulated.B.hecke_existence.heckeEx
end UpperTheory.V.Sd
