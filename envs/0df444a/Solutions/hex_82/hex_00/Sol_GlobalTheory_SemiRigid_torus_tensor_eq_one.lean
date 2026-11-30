-- Prove2me | solution 1 for GlobalTheory.SemiRigid.torus_tensor_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:29.742052+00:00
-- url     : https://prove2.me/submissions/015537c7-36a6-4308-923e-878589fc534a

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_61.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_OneTmulNeZeroOfDomain
import Definitions.hex_18.hex_65.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsNoetherianModelOfSmooth
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoAppTopOfIsAffine
import Definitions.hex_c9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqCompSectionOfSurjectiveAppTop
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_ea.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExtOfForallQuotient
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_ab.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GroupRingHomConstOfLaurent
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Theorems.hex_c0.hex_41.Thm_GlobalTheory_SemiRigid_unitSec_univPt
import Theorems.hex_94.hex_fe.Thm_GlobalTheory_SemiRigid_unitSec_left
import Theorems.hex_3b.hex_16.Thm_GlobalTheory_SemiRigid_isPullback_univPt
import Theorems.hex_f0.hex_dd.Thm_GlobalTheory_SemiRigid_affine_eq_one
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_1b.hex_50.Thm_GlobalTheory_exists_specMap_fromSpec_eq
import Theorems.hex_34.hex_13.Thm_GlobalTheory_isIntegral_pullback_of_smooth
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_a8.hex_4f.Thm_GlobalTheory_torusExtension_smooth_geometricallyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SemiRigid
open SplitTorus
variable {K : Type} [Field K]
namespace GlobalTheory.SemiRigid
theorem _root_.solution {H : Over (Spec (.of K))} [GrpObj H] (E : TorusExtension H)
    (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (W : Over (Spec (.of K))) [IsIntegral W.left] (w : 𝟙_ _ ⟶ W)
    (d : splitTorus (Spec (.of K)) X ⊗ W ⟶ H) (h₁ : lift 1 (𝟙 W) ≫ d = 1)
    (h₂ : lift (𝟙 _) (toUnit _ ≫ w) ≫ d = 1) : d = 1 := by
  letI := E.addCommGroup
  letI := E.grpB
  have := E.i_hom
  have := E.q_hom
  have := E.isAbelian.proper
  have := (torusExtension_smooth_geometricallyConnected H E).2.2.2.2
  let w' : Spec (.of K) ⟶ W.left := w.left
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ := W.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (w' default)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨_, hx⟩⟩
  obtain ⟨ρ, hρ⟩ := exists_specMap_fromSpec_eq w' hV (by
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z default])
  let t := hV.fromSpec ≫ W.hom
  let j : Over.mk t ⟶ W := Over.homMk hV.fromSpec rfl
  let a : grpSpec X t ⟶ Over.mk t := Over.homMk (Spec.map _) rfl
  let m : grpSpec X t ⟶ splitTorus (Spec (.of K)) X ⊗ W := lift (univPt X t) (a ≫ j)
  have hm : IsPullback m.left a.left (snd _ W).left hV.fromSpec := by
    refine IsPullback.of_right ?_ (congrArg (·.left) (lift_snd (univPt X t) (a ≫ j)))
      (IsPullback.of_hasPullback (splitTorus (Spec (.of K)) X).hom W.hom)
    rw [show m.left ≫ pullback.fst _ _ = (univPt X t).left from
      congrArg (·.left) (lift_fst (univPt X t) (a ≫ j))]
    exact isPullback_univPt X t
  have : IsOpenImmersion m.left := MorphismProperty.of_isPullback hm.flip inferInstance
  have : IsIntegral (splitTorus (Spec (.of K)) X ⊗ W).left :=
    isIntegral_pullback_of_smooth (splitTorus (Spec (.of K)) X).hom W.hom
  have : IsDominant m.left := ⟨m.left.isOpenEmbedding.isOpen_range.dense
    ⟨_, (unitSec X t).left (Classical.arbitrary (PrimeSpectrum Γ(W.left, V))), rfl⟩⟩
  have hw : w' ≫ W.hom = 𝟙 _ := Over.w w
  have hc : Spec.map (CommRingCat.ofHom (R := torusRing Γ(W.left, V) X) (S := torusRing (.of K) X)
      (AddMonoidAlgebra.mapRingHom X ρ.hom)) ≫ a.left =
      Spec.map (CommRingCat.ofHom (algebraMap K _)) ≫ Spec.map ρ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext1
    exact RingHom.ext fun c ↦ AddMonoidAlgebra.mapRingHom_single _ _ _
  have key : m ≫ d = 1 := by
    refine affine_eq_one X t E.i E.q E.isKernel (m ≫ d) ?_ ρ rfl ?_
    · have : unitSec X t ≫ m = j ≫ lift 1 (𝟙 W) := by
        have ha : unitSec X t ≫ a = 𝟙 _ := Over.OverMorphism.ext (unitSec_left X t)
        simp only [m, comp_lift, unitSec_univPt, reassoc_of% ha, MonObj.comp_one, Category.comp_id]
      rw [reassoc_of% this, h₁, MonObj.comp_one]
    · have : ∀ {Z : Over (Spec (.of K))} (n : Z ⟶ grpSpec X t), n ≫ a ≫ j = toUnit _ ≫ w →
          n ≫ m ≫ d = 1 := fun n hn ↦ by
        rw [← MonObj.comp_one (n ≫ univPt X t), ← h₂, comp_lift_assoc, comp_lift_assoc, hn,
          Category.comp_id, comp_toUnit_assoc]
      refine this _ (Over.OverMorphism.ext ?_)
      change Spec.map _ ≫ a.left ≫ hV.fromSpec = (Spec.map _ ≫ a.left ≫ hV.fromSpec ≫ W.hom) ≫ w'
      rw [reassoc_of% hc, reassoc_of% hc, reassoc_of% hρ, hρ, hw, Category.comp_id]
  apply Over.OverMorphism.ext
  refine ext_of_isDominant_of_isSeparated H.hom ((Over.w d).trans (Over.w _).symm) m.left ?_
  rw [← Over.comp_left, key, ← Over.comp_left, MonObj.comp_one]
end GlobalTheory.SemiRigid
