-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.familyWeylLaw_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:52:07.88488+00:00
-- url     : https://prove2.me/submissions/c4515431-1c92-4c67-a87f-7834b91edce6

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
import Theorems.hex_cc.hex_85.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_familyWeylLaw_of_packet
import Theorems.hex_de.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_discrete_series_of_formal_degree
import Theorems.hex_30.hex_c6.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_eq_mass_family
import Theorems.hex_64.hex_2f.Thm_Formalism_MainNotions_StandardLattice_weylForK_holds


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
theorem _root_.solution (tVol : flipTwoThree.fam0 Fm VolTie) (hV : flipTwoThree.fam0 Fm Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.VolRatioTrue)
    (hI2 : flipTwoThree.fam0 Fm fun D => Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt D 2)
    (hHC : ∀ x (i : Fm.Ix x), Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.HCFormalDegree (Fm.D x i)) (hL : DiscreteSeriesWeylDimension.LowKMultOne)
    (hE : DiscreteSeriesWeylDimension.DiscreteSeriesExists) : PartFiveFamilyBounds Fm :=
  familyWeylLaw_of_packet Fm (Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.volume_eq_mass_family Fm tVol hV hI2)
    (Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.discrete_series_of_formal_degree Fm ⟨0, fun x _ _ i => hHC x i⟩ weylForK_holds hL hE)
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
