-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.theorem_three_hypotheses_of_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:51:51.728055+00:00
-- url     : https://prove2.me/submissions/69b04c0e-5c61-4c98-a067-90b25820762f

import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_63.hex_57.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForK
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Theorems.hex_64.hex_2f.Thm_Formalism_MainNotions_StandardLattice_weylForK_holds
import Theorems.hex_35.hex_c1.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_integrality_of_commutation
import Theorems.hex_04.hex_56.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_integrality_of_commutation
import Theorems.hex_82.hex_75.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_integrality_of_commutation
import Theorems.hex_2c.hex_f5.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_integrality_of_commutation
import Theorems.hex_a4.hex_6d.Thm_Formalism_MainNotions_OnePlaceEstimates_integrality_of_commutation
import Theorems.hex_66.hex_11.Thm_Formalism_MainNotions_StandardLattice_integrality_of_commutation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hF : Formalism.MainNotions.PlaceDegreeData.DiscreteSeriesLowestKTypeFormula D) (hM : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) : Adm3 D :=
  integrality_of_commutation D hF weylForK_holds hM
end Formalism.MainNotions.StandardLattice
