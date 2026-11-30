-- Prove2me | solution 1 for GlobalTheory.WachSum.sumPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:29:40.43815+00:00
-- url     : https://prove2.me/submissions/a87e12d7-d31c-4ceb-ac14-9c024ec9f04c

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnitDualParts
import Definitions.hex_27.hex_da.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_UnitsOfFieldDD
import Definitions.hex_17.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfWachMonoidal
import Definitions.hex_ec.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumPart
import Theorems.hex_88.hex_ae.Thm_GlobalTheory_Cmp_WachMonoidal_isCrys_of_isSumLat
import Theorems.hex_f6.hex_0d.Thm_GlobalTheory_Survey_UnitsOfFieldRootsOfUnity_sumFor_of_crys


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.WachSum
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace GlobalTheory.WachSum
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (H : LocHW l P) :
    GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts.SumPart l P H := by
  intro K s LL h
  exact GlobalTheory.Survey.UnitsOfFieldRootsOfUnity.sumFor_of_crys fun _ _ _ i i' hs hT hT' =>
    GlobalTheory.Cmp.WachMonoidal.isCrys_of_isSumLat i i' hT hT' hs
end GlobalTheory.WachSum
