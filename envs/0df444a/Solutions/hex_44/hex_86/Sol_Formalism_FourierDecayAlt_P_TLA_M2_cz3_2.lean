-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TLA.M2.cz3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:13:22.142398+00:00
-- url     : https://prove2.me/submissions/26d90bf6-054b-4bfd-9786-99b680469240

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_70.hex_d8.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_zfns
import Theorems.hex_ca.hex_1c.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_mul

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
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {a b c : A} (ha : a ∈ zfns L)
    (hb : b ∈ zfns L) (hc : c ∈ zfns L) : Cz st (a * b * c) := cz_mul (cz_mul (cz_zfns h ha) (cz_zfns h hb)) (cz_zfns h hc)
end Formalism.FourierDecayAlt.P.TLA.M2
