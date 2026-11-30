-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCF.base_change_statement_of_jump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:43:59.997853+00:00
-- url     : https://prove2.me/submissions/c006d7ad-269a-458e-8a2a-461e91b194c7

import Definitions.hex_7f.hex_2e.Def_Formalism_SharpRestriction_LevelLetterCocycles_BcAtDesc
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_43.hex_c1.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeOfCoefficientJump
import Theorems.hex_cd.hex_7f.Thm_Formalism_MainNotions_UnusedSlot80_BCF_base_change_of_coefficient_jump

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.UnusedSlot80.BCW
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.UnusedSlot80.BCF
theorem _root_.solution (hJ : Formalism.MainNotions.N.GlobalTheory.CoefJumpGen) (D : D7) : Formalism.MainNotions.UnusedSlot80.H1fBaseChangeTheorem D :=
  base_change_of_coefficient_jump hJ D.loc
end Formalism.MainNotions.UnusedSlot80.BCF
