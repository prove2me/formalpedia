-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_frame_iff_33f56ce12463
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:26.108235+00:00
-- url     : https://prove2.me/submissions/5dd8c51c-d4eb-45b5-ac7a-5096e87e55f3

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
import Theorems.hex_4a.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_faithful_pullback_of_isIso_890073f52725
import Theorems.hex_c8.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_of_comp_6c22f4147449
import Theorems.hex_7f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_ef3b1edfd892
import Theorems.hex_dd.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_open_14a719eed0e9
import Theorems.hex_27.hex_63.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_rings_c1ce48b15cc0
import Theorems.hex_c7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_genToInv___0605ecafc0a9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable (X : Scheme.{0}) (S : Finset Nat.Primes)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
namespace GlueBundles
theorem _root_.solution :
    GlueFrame (GroundTheory.Heights₂.Heights.Model.invOpen (toSpecZ X)
        (GroundTheory.Heights₂.Heights.Model.primeProd S))
      (fun p : S => GroundTheory.Heights₂.Heights.Model.baseChange (toSpecZ X) (ZLoc p))
      (fun p => GroundTheory.Heights₂.Heights.Model.baseChangeMap (toSpecZ X) (ZLoc p))
      (GroundTheory.Heights₂.Heights.Model.toInvOpen (toSpecZ X) ℚ
        (GroundTheory.Heights₂.Heights.Model.primeProd S)
        (GroundTheory.Heights₂.Heights.Model.isUnit_intCast_rat _
          (GroundTheory.Heights₂.Heights.Model.primeProd_ne_zero S)))
      (fun p => GroundTheory.Heights₂.Heights.Model.ratToLoc (toSpecZ X) p)
      (fun p => (GroundTheory.Heights₂.Heights.Model.toInvOpen_ι _ _ _ _).trans
        (GroundTheory.Heights₂.Heights.Model.ratToLoc_baseChangeMap _ p).symm) ↔
    GlueFrame (invOpen X (primeProd S)) (fun p : S => atP X p) (fun p => atPTo X p)
      (genRes X (primeProd S)) (fun p => (genOpen X (primeProd S)).ι ≫ genToAtP X p)
      (fun p => glue_square X (primeProd S) p) := by
  have hsq : ∀ p : S, GlueBundles.genToInv X S ≫ (invOpen X (primeProd S)).ι = genToAtP X p ≫ atPTo X p :=
    fun p => (GlueBundles.genToInv_ι X S).trans (genToAtP_atPTo X p).symm
  have hM : ∀ p : S, GroundTheory.Heights₂.Heights.Model.toInvOpen (toSpecZ X) ℚ
      (GroundTheory.Heights₂.Heights.Model.primeProd S)
      (GroundTheory.Heights₂.Heights.Model.isUnit_intCast_rat _
        (GroundTheory.Heights₂.Heights.Model.primeProd_ne_zero S)) ≫
        (GroundTheory.Heights₂.Heights.Model.invOpen (toSpecZ X)
          (GroundTheory.Heights₂.Heights.Model.primeProd S)).ι = genToAtP X p ≫ atPTo X p := fun p =>
    (GroundTheory.Heights₂.Heights.Model.toInvOpen_ι _ _ _ _).trans (genToAtP_atPTo X p).symm
  have step1 := GlueFrame.congr_rings
    (GroundTheory.Heights₂.Heights.Model.invOpen (toSpecZ X) (GroundTheory.Heights₂.Heights.Model.primeProd S))
    (toSpecZ X) (fun p : S => CommRingCat.of (ZLoc p))
    (c := fun p => CommRingCat.ofHom (Int.castRingHom (ZLoc p)))
    (c' := fun p => CommRingCat.ofHom (algebraMap ℤ (ZLoc p)))
    (funext fun p => congrArg CommRingCat.ofHom (RingHom.ext_int _ _))
    (GroundTheory.Heights₂.Heights.Model.toInvOpen (toSpecZ X) ℚ
      (GroundTheory.Heights₂.Heights.Model.primeProd S)
      (GroundTheory.Heights₂.Heights.Model.isUnit_intCast_rat _
        (GroundTheory.Heights₂.Heights.Model.primeProd_ne_zero S)))
    (fun p => GroundTheory.Heights₂.Heights.Model.ratToLoc (toSpecZ X) p) (fun p => genToAtP X p)
    (fun p => (GroundTheory.Heights₂.Heights.Model.ratToLoc_baseChangeMap _ _).trans
      (genToAtP_atPTo X p).symm)
    (fun p => (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
    (fun p => (GroundTheory.Heights₂.Heights.Model.toInvOpen_ι _ _ _ _).trans
        (GroundTheory.Heights₂.Heights.Model.ratToLoc_baseChangeMap _ _).symm) hM
  have step2 := GlueFrame.congr_open (fun p : S => atP X p) (fun p => atPTo X p) (GlueBundles.invOpen_eq X S)
    (GroundTheory.Heights₂.Heights.Model.toInvOpen (toSpecZ X) ℚ
      (GroundTheory.Heights₂.Heights.Model.primeProd S)
      (GroundTheory.Heights₂.Heights.Model.isUnit_intCast_rat _
        (GroundTheory.Heights₂.Heights.Model.primeProd_ne_zero S)))
    (GlueBundles.genToInv X S) ((GroundTheory.Heights₂.Heights.Model.toInvOpen_ι _ _ _ _).trans (GlueBundles.genToInv_ι X S).symm)
    (fun p => genToAtP X p) hM hsq
  refine step1.trans (step2.trans ⟨fun H => ?_, fun H => ?_⟩)
  · have := faithful_pullback_of_isIso (inv (genOpen X (primeProd S)).ι)
    refine GlueFrame.of_comp _ _ _ (inv (genOpen X (primeProd S)).ι) _ _ _
      (fun p => by
        simp only [Category.assoc]
        rw [glue_square X _ p]
        simp only [Category.assoc]) ((GlueFrame.congr _ _ _ rfl ?_ _ _).1 H)
    funext p
    simp
  · have := faithful_pullback_of_isIso (genOpen X (primeProd S)).ι
    refine GlueFrame.of_comp _ _ _ (genOpen X (primeProd S)).ι _ _ hsq
      (fun p => by rw [Category.assoc, hsq p, Category.assoc])
      ((GlueFrame.congr _ _ _ ?_ rfl _ _).1 H)
    simp [GlueBundles.genToInv]
end GlueBundles
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
