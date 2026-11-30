-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.local_theorem_of_lemma_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:43.172515+00:00
-- url     : https://prove2.me/submissions/c64df61a-0a4e-4ca1-8e88-4c57839642f6

import Definitions.hex_b6.hex_2b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitROfSteps
import Definitions.hex_ca.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_FontExAll
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Theorems.hex_0f.hex_0f.Thm_Formalism_MainNotions_N_Ln34_killR_of_stepProps
import Theorems.hex_59.hex_54.Thm_Formalism_MainNotions_N_Ln34_local_theorem_of_three_inputs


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
theorem _root_.solution (hG : GenStep) (hL : LiftStep) (hd : DvdStep) (hq : QuotStep)
    (hn : NormStep) (h9 : DeltaInvariantUniformizer) (he : ExtStep) (hw : WStep) (hk : KerLamStep) (hl : NinLamStep)
    (hg : GradNStep) (hf : FrobPiNStep) (hγ : GamPiStep) (ho : OneGenStep) (hu : UnivStep) :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
      (CA CB CK C : ℝ), 160 ≤ C → FontExAll D HW F → IntegralityFromMetric D HW F Cm CA CB CK C :=
  fun D HW F Cm CA CB CK C hC hFont =>
    local_theorem_of_three_inputs D HW F Cm CA CB CK C hC (hG D HW F Cm CA CB CK) (hL D HW F Cm CA CB CK)
      (killR_of_stepProps hd hq hn h9 he hw hk hl hg hf hγ ho hu D HW F Cm CA CB CK hFont)
end Formalism.MainNotions.N.Ln34
