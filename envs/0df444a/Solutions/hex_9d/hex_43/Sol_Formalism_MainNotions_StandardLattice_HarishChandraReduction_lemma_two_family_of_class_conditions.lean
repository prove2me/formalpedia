-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.lemma_two_family_of_class_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:44.483705+00:00
-- url     : https://prove2.me/submissions/47b77837-6961-4a24-adb3-d50d047c989b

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
import Theorems.hex_f8.hex_8e.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_massStatement_of_classData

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
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.MainNotions.StandardLattice.HarishChandraReduction
theorem _root_.solution (tVol : VolTieF Fm) (hV : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.VolRatioTrueF Fm)
    (hI : ∀ x (i : Fm.Ix x), Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt (Fm.D x i) 0 ∧
      Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt (Fm.D x i) 1 ∧ Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt (Fm.D x i) 2) : FamilyMassVolumeBounds Fm :=
  fun x i => massStatement_of_classData (Fm.D x i) (tVol x i) (hV x i) (hI x i).1 (hI x i).2.1 (hI x i).2.2
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
