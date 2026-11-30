-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.stmtF_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:14:49.922782+00:00
-- url     : https://prove2.me/submissions/e41edc5f-17d5-4568-b355-3aabcde63bc2

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_26.hex_76.Thm_Formalism_MainNotions_StandardLattice_finrank_host
import Theorems.hex_5c.hex_47.Thm_Formalism_MainNotions_StandardLattice_familyLevelSectionB_holds
import Theorems.hex_b3.hex_04.Thm_Formalism_MainNotions_StandardLattice_familyFormalDegree_holds
import Theorems.hex_46.hex_1d.Thm_Formalism_MainNotions_StandardLattice_levelStatement_of_landherrSmall
import Theorems.hex_2f.hex_a2.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_definiteVolume
import Theorems.hex_ce.hex_88.Thm_Formalism_MainNotions_StandardLattice_volumeMass_all_of_standardMassRatio
import Theorems.hex_92.hex_52.Thm_Formalism_MainNotions_StandardLattice_familyWeylLaw_holds
import Theorems.hex_bf.hex_f3.Thm_Formalism_MainNotions_StandardLattice_stmtF_of_items


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C3 : ℝ) (hC3 : 0 ≤ C3)
    (o1 : PeriodFamilyStatement Fm) (o2 : FamilyPartOne Fm → SiegelMassRatioCM)
    (o3 : FamilyPartOne Fm → VolTieF Fm → ∀ x (i : Fm.Ix x), Conclusion2 (Fm.D x i) ∧ DefiniteVolumeEqMass (Fm.D x i))
    (o4 : FamilyTheoremThreeAll Fm C3)
    (o5 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev)
    (o6 : FamilyMassVolumeBounds Fm → FamilyLevelConditionAdmitted Fm → ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ClassNumberFormula₂ (Fm.D x i) (Fm.ex x hx i).lev)
    (o7 : ∀ x (i : Fm.Ix x), LandherrSmall (Fm.D x i)) : KudlaFamilyStatement Fm C3 :=
  stmtF_of_items Fm C3 o1 (fun h => volumeMass_all_of_standardMassRatio (o2 h))
    (fun h hV x i => volumeMass_of_definiteVolume (Fm.D x i) (o3 h hV x i).1 (o3 h hV x i).2) o4 (familyFormalDegree_holds Fm C3)
    (fun p2 p3 h17 x hx i => levelStatement_of_landherrSmall (Fm.D x i) (Fm.ex x hx i).lev C3 (finrank_host _) (o5 x hx i)
      (o6 p2 h17 x hx i) (o7 x i) (p2 x i) (p3 x i) (h17 x hx i))
    (familyLevelSectionB_holds Fm C3) (familyWeylLaw_holds Fm C3 hC3)
end Formalism.MainNotions.StandardLattice
