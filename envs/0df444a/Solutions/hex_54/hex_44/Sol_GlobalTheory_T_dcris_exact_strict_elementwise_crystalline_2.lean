-- Prove2me | solution 2 for GlobalTheory.T.dcris_exact_strict_elementwise_crystalline
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:09:47.948522+00:00
-- url     : https://prove2.me/submissions/b619640b-e522-47f3-82d9-268d609bc07a

import Mathlib
import Definitions.hex_64.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisExactStrictElementwiseCrystalline
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_6d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisExactStrictElementwiseCrystallineStatement
import Theorems.hex_85.hex_95.Thm_GlobalTheory_dcris_exact_strict_elementwise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.TruncatedSeriesCountingBounds.adm9 D := by
  first | exact @GlobalTheory.dcris_exact_strict_elementwise | exact GlobalTheory.dcris_exact_strict_elementwise | (intros; apply GlobalTheory.dcris_exact_strict_elementwise <;> assumption)
end _root_.GlobalTheory.T
