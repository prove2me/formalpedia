-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lemma_B3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:20.328473+00:00
-- url     : https://prove2.me/submissions/b03693b4-16bd-4f1d-90ce-7f5043bb70aa

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Theorems.hex_16.hex_0c.Thm_Formalism_MainNotions_LemmaBAlt_joint_type_lower_bound
import Theorems.hex_b9.hex_55.Thm_Formalism_MainNotions_LemmaBAlt_joint_type_lattice_saturated

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h16 : PairedPathIndependence D) (hB2 : PathWeightComponents D) (hc : IntegralJointTypeSum D) : ConclusionB3 D := by
  intro p _ O _ _ _ S N r K _ _ LL B om hK h1 h2 PP hPP
  refine ⟨joint_type_lattice_saturated D h16 p O S N r K LL B hK PP hPP, ?_, hc p O S N r K LL B hK PP⟩
  intro q hq I' I'' hI' hI''
  exact joint_type_lower_bound D hB2 p O S N r K LL B om hK h1 h2 q.1 q.2 (hPP q hq) I' I'' hI' hI''
end Formalism.MainNotions.LemmaBAlt
