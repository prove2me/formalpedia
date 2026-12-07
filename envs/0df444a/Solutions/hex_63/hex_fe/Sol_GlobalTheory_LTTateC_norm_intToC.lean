-- Prove2me | solution 1 for GlobalTheory.LTTateC.norm_intToC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:52:22.301011+00:00
-- url     : https://prove2.me/submissions/0465e55a-21e0-46b0-9619-532abf49092e

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTateC
theorem _root_.solution (L : FinExt l) (x : ↥(OL L)) : ‖intToC L x‖ ≤ 1 :=
  (PadicComplex.norm_extends l _).trans_le (norm_le_one_of_mem_OL L x)
end GlobalTheory.LTTateC
