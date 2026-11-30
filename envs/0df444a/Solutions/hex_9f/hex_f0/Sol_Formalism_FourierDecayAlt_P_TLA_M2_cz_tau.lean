-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.cz_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:29.646216+00:00
-- url     : https://prove2.me/submissions/dae045cd-7d9c-4504-9608-367f9d666bf1

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_70.hex_d8.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_zfns
import Theorems.hex_12.hex_5f.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_smul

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
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) : Cz st (L.TT • L.ζi) := by
  have m1 : L.ζi ∈ zfns L := by unfold zfns; simp
  exact cz_smul L.TT (cz_zfns h m1)
end Formalism.FourierDecayAlt.P.TLA.M2
