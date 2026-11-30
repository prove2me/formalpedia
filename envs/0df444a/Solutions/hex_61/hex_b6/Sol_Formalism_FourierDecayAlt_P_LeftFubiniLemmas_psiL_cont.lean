-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.psiL_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:23:33.884735+00:00
-- url     : https://prove2.me/submissions/30cd353f-efe9-496f-a6dc-b94f09f269ae

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Theorems.hex_32.hex_10.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_embg_cont
import Theorems.hex_38.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_mup_cont
import Theorems.hex_8f.hex_12.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_rn_cont
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (p ρ : ℕ) : Continuous (psiL k p ρ) := by
  unfold psiL
  exact (((Formalism.FourierDecayAlt.P.Dx2.SplitF.embg_cont (k := k) p ρ).comp (continuous_snd.comp continuous_snd)).matrix_mul
    ((Formalism.FourierDecayAlt.P.Dx2.SplitF.mup_cont (k := k) p ρ).comp (continuous_fst.comp continuous_snd))).matrix_mul
    ((Formalism.FourierDecayAlt.P.Dx2.SplitF.rn_cont (k := k) p ρ).comp continuous_fst)
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
