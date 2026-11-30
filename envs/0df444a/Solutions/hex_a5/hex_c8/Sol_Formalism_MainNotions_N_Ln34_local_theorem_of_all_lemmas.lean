-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.local_theorem_of_all_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:36:25.623674+00:00
-- url     : https://prove2.me/submissions/bf071682-d582-4b1f-a0e1-e68de96712ba

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_eb.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapStep
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_82.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingInput
import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Theorems.hex_b0.hex_d4.Thm_Formalism_MainNotions_N_Ln34_univStep_of
import Theorems.hex_bf.hex_9a.Thm_Formalism_MainNotions_N_Ln34_local_theorem_of_lemma_properties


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
    (hg : GradNStep) (hf : FrobPiNStep) (hγ : GamPiStep) (ho : OneGenStep)
    (hUL : UnivLinkStep) (hR : InvLiftStep) (hC : ClassMapStep) (hH : FrameStep) (hM : ModelFStep)
    (hU1 : FirstFrameHypothesis) (hkp : KapPiStep) (hU2 : SecondPropositionHypothesis) (hD : DownSlotHypothesis) (hUp : UpSlotHypothesis)
    (hMx : MixedSlotHypothesis) :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
      (CA CB CK C : ℝ), 160 ≤ C → FontExAll D HW F → IntegralityFromMetric D HW F Cm CA CB CK C :=
  local_theorem_of_lemma_properties hG hL hd hq hn h9 he hw hk hl hg hf hγ ho
    (univStep_of hUL hd hR hC hH hM hU1 hkp hU2 hD hUp hMx)
end Formalism.MainNotions.N.Ln34
