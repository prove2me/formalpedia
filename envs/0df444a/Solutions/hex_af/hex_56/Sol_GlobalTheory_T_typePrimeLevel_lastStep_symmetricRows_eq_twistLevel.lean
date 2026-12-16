-- Prove2me | solution 1 for GlobalTheory.T.typePrimeLevel_lastStep_symmetricRows_eq_twistLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:44.1476+00:00
-- url     : https://prove2.me/submissions/d3a71d5e-1a76-4d42-bde9-38eb83749e8e

import Mathlib
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeLevelLastStepSymmetricRowsEqTwistLevel
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_18.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeLevelLastStepSymmetricRowsEqTwistLevelStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_4a.hex_6c.Thm_GlobalTheory_levGTop_rPsymF_eq_twLt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m), X.Ok → Pr.Ok → Ch.Ok → levGTop Ch (rPsymF Ch) = twLt Ch R.m := by
  first | exact @GlobalTheory.levGTop_rPsymF_eq_twLt | exact GlobalTheory.levGTop_rPsymF_eq_twLt | (intros; apply GlobalTheory.levGTop_rPsymF_eq_twLt <;> assumption)
end _root_.GlobalTheory.T
