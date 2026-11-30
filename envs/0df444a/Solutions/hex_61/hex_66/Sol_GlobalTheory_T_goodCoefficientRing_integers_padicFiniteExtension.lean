-- Prove2me | solution 1 for GlobalTheory.T.goodCoefficientRing_integers_padicFiniteExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:39:50.105863+00:00
-- url     : https://prove2.me/submissions/2b3f04a6-c32e-426c-a543-b3805d58954a

import Mathlib
import Definitions.hex_0d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodCoefficientRingIntegersPadicFiniteExtension
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_a9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodCoefficientRingIntegersPadicFiniteExtensionStatement
import Theorems.hex_32.hex_40.Thm_GlobalTheory_HTW_Rec_goodO_finExt_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l), GoodO (Qp := ℚ_[l]) ↥LL.1 ↥(OL LL) := by
  first | exact @GlobalTheory.HTW.Rec.goodO_finExt_integers | exact GlobalTheory.HTW.Rec.goodO_finExt_integers | (intros; apply GlobalTheory.HTW.Rec.goodO_finExt_integers <;> assumption)
end _root_.GlobalTheory.T
