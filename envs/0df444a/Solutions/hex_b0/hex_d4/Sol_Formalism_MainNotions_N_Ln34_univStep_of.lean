-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.univStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:53:42.045438+00:00
-- url     : https://prove2.me/submissions/ca2c6bd8-bb54-4d63-923c-6e128f796e2c

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_82.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingInput
import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hL : UnivLinkStep) (hd : DvdStep) (hR : InvLiftStep) (hC : ClassMapStep)
    (hH : FrameStep) (hM : ModelFStep) (hU1 : FirstFrameHypothesis) (hk : KapPiStep) (hU2 : SecondPropositionHypothesis)
    (hD : DownSlotHypothesis) (hUp : UpSlotHypothesis) (hMx : MixedSlotHypothesis) : UnivStep :=
  fun D HW F Cm CA CB CK hA =>
    hL D HW F hA.2.2.2.2.1 hd (hR D HW F Cm CA CB CK hA) (hC D HW F Cm CA CB CK hA)
      (hH D HW F Cm CA CB CK hA) (hM D HW F Cm CA CB CK hA) (hU1 D HW F Cm CA CB CK hA)
      (hk D HW F Cm CA CB CK hA) (hU2 D HW F Cm CA CB CK hA) (hD D HW F Cm CA CB CK hA)
      (hUp D HW F Cm CA CB CK hA) (hMx D HW F Cm CA CB CK hA)
end Formalism.MainNotions.N.Ln34
