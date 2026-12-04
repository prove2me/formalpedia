-- Prove2me | solution 1 for GlobalTheory.ModelSum.hasModel_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:28:47.925648+00:00
-- url     : https://prove2.me/submissions/79317fd7-6d1e-4020-857d-0a5b7008be48

import Mathlib
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_9d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionPowerTransportCartesianSquareStatement
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransitionFramesPushOpenImmersionImageStatement
import Definitions.hex_7a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesDisjointUnionCechDataStatement
import Definitions.hex_fa.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforwardStatement
import Definitions.hex_45.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasTransitionCompatibleFramesOfNoCompleteDVRPoinStatement
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PulledSectionsFormBasisIdOfPulledSectionsFormBasStatement
import Definitions.hex_43.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardPulledSectionsFormBasisEqPowDimStatement
import Definitions.hex_6c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardBasisPolarisationPowerZeroEqOneStatement
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusIsOpenOfOpenImmersionCoverStatement
import Definitions.hex_f1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FibresSplitOfOpenImmersionCoverStatement
import Definitions.hex_0c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFibrewiseThetaOfOpenImmersionCoverStatement
import Definitions.hex_d9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsComplOpenImmersionsStatement
import Definitions.hex_06.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCompleteDVRPointGenericPointStatement
import Definitions.hex_8e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianTripleGlueTwoOpenImmersionsStatement
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPointsOpenIntegralCover
import Theorems.hex_35.hex_1b.Thm_GlobalTheory_ModelSum_hasModel_of_maps
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_LN_Frames_exists_ampFrames
import Theorems.hex_77.hex_13.Thm_GlobalTheory_ModelSum_exists_ampFrames
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_ObjMaps_exists_sab_id
import Theorems.hex_f9.hex_fb.Thm_GlobalTheory_ProjSpace_isProjOver_of_disjoint_cover
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ModelSum
noncomputable section
open GlobalTheory GlobalTheory.ModelSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {O : Type} [CommRing O] {M : Scheme.{0}} {sM : M ⟶ Sp O} {tM : SAB H M} {m n : ℕ} {r s : ℤ}
namespace GlobalTheory.ModelSum
theorem _root_.solution [IsEmpty M] : HasModel sM tM m n r s := by
  have hp : ∀ {X : Scheme.{0}} [IsEmpty X] (f : X ⟶ Sp O), IsProjOver f := fun {X} _ f =>
    ProjSpace.isProjOver_of_disjoint_cover f (fun i : Empty => i.elim) (Subsingleton.elim _ _)
      (fun i => i.elim) fun i => i.elim
  have : IsEmpty tM.G.left := ⟨fun x => isEmptyElim (tM.G.hom x)⟩
  obtain ⟨k, -⟩ := ObjMaps.exists_sab_id tM
  obtain ⟨A, -, rfl, rfl, rfl⟩ := exists_ampFrames (G := tM.G) (L := tM.PP.L) (N := m ^ 2)
    (A := ⟨PEmpty, fun i => i.elim, fun i => i.elim⟩) (n := n) (r := r) (s := s)
    ⟨Subsingleton.elim _ _, fun i => i.elim, fun i => i.elim⟩ (fun z => isEmptyElim z)
    ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
  refine hasModel_of_maps (𝟙 M) (𝟙 M) sM (fun x => isEmptyElim x) (hp _) inferInstance tM ?_
    ⟨⟨⊤, Subsingleton.elim _ _, ?_⟩, fun x => isEmptyElim x, fun x => isEmptyElim x⟩ rfl k k A
  · obtain ⟨N, i, hi, e⟩ := hp (tM.G.hom ≫ sM)
    exact ⟨N, i, inferInstance, inferInstance, e⟩
  · have : IsEmpty (⊤ : M.Opens).toScheme := ⟨fun x => isEmptyElim x.1⟩
    infer_instance
end GlobalTheory.ModelSum
