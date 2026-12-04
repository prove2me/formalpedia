-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.tuSize_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:57:27.70683+00:00
-- url     : https://prove2.me/submissions/51e070e1-b413-408f-89d2-a563777caef1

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
import Theorems.hex_f1.hex_22.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_explicitConstants_family_of_volume_eq_mass
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_07.hex_3d.Thm_Formalism_MainNotions_GlobalTheoryTheory_rowsAF_fam
import Theorems.hex_43.hex_f1.Thm_Formalism_MainNotions_GlobalTheoryTheory_tuSize_fam
import Theorems.hex_d0.hex_aa.Thm_Formalism_MainNotions_StandardLattice_part_five_all_of_explicit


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
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.MainNotions.StandardLattice.HarishChandraReduction
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hle : cTmin Fm.CYL ≤ Fm.CTu)
    (h2v : flipTwoThree.fam0 Fm BaseVolumeEqualsMass) (h3 : flipTwoThree.fam0 Fm SigmaDegreeTwoSidedBoundOfGap) : TuSize Fm := by
  obtain ⟨x0, hx0⟩ := explicitConstants_family_of_volume_eq_mass Fm h2v h3 (max 5 (Fm.CYL + 1)) (max 5 (Fm.CYL + 1))
  obtain ⟨x1, hx1⟩ := GlobalTheoryTheory.rowsAF_fam Fm (max 5 (Fm.CYL + 1))
  refine GlobalTheoryTheory.tuSize_fam Fm (cTmin Fm.CYL) (max x0 x1) (fun x hx hxx i => ?_) hle
  exact part_five_all_of_explicit _ _ _ _ _ (hx0 x (le_trans (le_max_left _ _) hx) hxx i)
    (fun Δ w hB => hx1 x (le_trans (le_max_right _ _) hx) hxx i Δ w hB) (le_max_left _ _) (le_max_right _ _)
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
