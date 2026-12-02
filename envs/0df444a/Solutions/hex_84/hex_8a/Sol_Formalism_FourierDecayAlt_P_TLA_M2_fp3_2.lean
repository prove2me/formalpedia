-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TLA.M2.fp3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:16:12.68556+00:00
-- url     : https://prove2.me/submissions/8a8f4883-1197-46c0-8a08-f75d9e42696c

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_6e.hex_f3.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fp_fns
import Theorems.hex_25.hex_97.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fp_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (L : LevelData A r) {a b c : A} (ha : a ∈ L.fns) (hb : b ∈ L.fns) (hc : c ∈ L.fns) : FP L (a * b * c) := fp_mul (fp_mul (fp_fns L ha) (fp_fns L hb)) (fp_fns L hc)
end Formalism.FourierDecayAlt.P.TLA.M2
