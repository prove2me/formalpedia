-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.HarishChandraReduction.chosenProviso_4f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:03:21.988485+00:00
-- url     : https://prove2.me/submissions/b98f31e8-6e94-4b09-9127-8bc318711e68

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
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_0c.hex_77.Thm_Formalism_MainNotions_LinkB_proviso_mono
import Theorems.hex_61.hex_c8.Thm_Formalism_MainNotions_LinkB_rank_formula_of_part_four
import Theorems.hex_9e.hex_df.Thm_Formalism_MainNotions_StandardLattice_factDstar_fam
import Theorems.hex_83.hex_5b.Thm_Formalism_MainNotions_StandardLattice_factDuStar_fam
import Theorems.hex_3a.hex_21.Thm_Formalism_MainNotions_proviso_e
import Theorems.hex_b8.hex_77.Thm_Formalism_MainNotions_rankHypF_of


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
theorem _root_.solution (C0 : ℝ) (hC0 : Real.exp 1 ≤ C0)
    (h4f : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Conclusion4f (Fm.D x i) (Fm.ex x hx i).lev)
    (hR : RankTiesF Fm) : ChosenProviso Fm C0 := by
  obtain ⟨x2, hR⟩ := rankHypF_of Fm hR
  refine ⟨max (Fm.x1 + 1) x2, fun x hx i => ?_⟩
  have e1 : Fm.x1 < x := by
    have := (le_max_left (Fm.x1 + 1) x2).trans hx
    linarith
  exact LinkB.proviso_mono _ (Real.exp_pos 1) hC0
    (proviso_e (Fm.L x i) (LinkB.rank_formula_of_part_four _ (h4f x e1 i) (hR x ((le_max_right _ _).trans hx) i))
      (StandardLattice.factDuStar_fam Fm x e1 i) (StandardLattice.factDstar_fam Fm x e1 i))
end Formalism.MainNotions.StandardLattice.HarishChandraReduction
