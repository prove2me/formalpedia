-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.slopeEstimate_of_lemmaB_slopeLine_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:14:13.281873+00:00
-- url     : https://prove2.me/submissions/33e94c5b-9eb5-4b9c-b93e-0e8629db3755

import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Theorems.hex_2f.hex_a2.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_definiteVolume
import Theorems.hex_c7.hex_49.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_unfolding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.StandardLattice.HarishChandraReduction
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.StandardLattice.HarishChandraReduction
theorem _root_.solution (D : D7) (hT : VolTie D) (hU : RT.MassRatioUnderVolume D) (hv : RT.GenusMassUnderVolume D) : VolumeMass D :=
  volumeMass_of_definiteVolume D (volumeMass_of_unfolding D (hU hT)) (hv hT)
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
