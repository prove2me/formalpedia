-- Prove2me | solution 1 for GlobalTheory.AmpPull.exists_kap_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:41:24.09813+00:00
-- url     : https://prove2.me/submissions/3968ec05-7717-43f0-9269-c947347f242d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_3b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AmpleDeterminantFramesPullbackOfIsAffineHom
import Theorems.hex_8a.hex_95.Thm_GlobalTheory_AmpPull_kap_fst
import Theorems.hex_c3.hex_42.Thm_GlobalTheory_AmpPull_kap_snd
import Theorems.hex_61.hex_22.Thm_GlobalTheory_AmpPull_tens_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpPull
open GlobalTheory.LN GlobalTheory.ArcPull
variable {Z Z' : Scheme.{0}} {G : Over Z} {G' : Over Z'} {L : LB G.left} {L' : LB G'.left} {f : Z' ⟶ Z}
  {φ : G'.left ⟶ G.left}
namespace GlobalTheory.AmpPull
theorem _root_.solution (hP : IsPullback φ G'.hom G.hom f) {Y : Scheme.{0}} (a' : Y ⟶ Z') (a : Y ⟶ Z)
    (he : 𝟙 Y ≫ a = a' ≫ f) : ∃ κ' : (Over.mk a ⊗ G).left ⟶ (Over.mk a' ⊗ G').left,
      κ' ≫ kap hP.w (Over.mk a') (Over.mk a) (𝟙 Y) he = 𝟙 _ ∧ kap hP.w (Over.mk a') (Over.mk a) (𝟙 Y) he ≫ κ' = 𝟙 _ := by
  have c : (snd (Over.mk a) G).left ≫ G.hom = ((fst (Over.mk a) G).left ≫ a') ≫ f := by
    rw [Category.assoc, ← he, Category.id_comp]; exact pullback.condition.symm
  let κ' : (Over.mk a ⊗ G).left ⟶ (Over.mk a' ⊗ G').left :=
    pullback.lift (fst (Over.mk a) G).left (hP.lift _ _ c) (hP.lift_snd _ _ c).symm
  have k₁ : κ' ≫ (fst (Over.mk a') G').left = (fst (Over.mk a) G).left := pullback.lift_fst _ _ _
  have k₂ : κ' ≫ (snd (Over.mk a') G').left = hP.lift _ _ c := pullback.lift_snd _ _ _
  refine ⟨κ', tens_ext ?_ ?_, tens_ext ?_ (hP.hom_ext ?_ ?_)⟩
  · rw [Category.assoc, kap_fst, ← Category.assoc, k₁, Category.id_comp]; exact Category.comp_id _
  · rw [Category.assoc, kap_snd, ← Category.assoc, k₂, Category.id_comp, hP.lift_fst]
  · rw [Category.assoc, k₁, kap_fst, Category.id_comp]; exact Category.comp_id _
  · rw [Category.assoc, Category.assoc, ← Category.assoc κ', k₂, hP.lift_fst, kap_snd, Category.id_comp]
  · rw [Category.assoc, Category.assoc, ← Category.assoc κ', k₂, hP.lift_snd, ← Category.assoc, kap_fst,
      Category.id_comp]
    exact (congrArg (· ≫ a') (Category.comp_id _)).trans pullback.condition
end GlobalTheory.AmpPull
