-- Prove2me | solution 1 for GlobalTheory.ConnDvr.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:28:22.419206+00:00
-- url     : https://prove2.me/submissions/eb9ae452-cb77-46ff-b379-e892adcf3262

import Mathlib
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_22.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfIsDomain
import Theorems.hex_56.hex_e2.Thm_GlobalTheory_ConnDvr_connectedSpace_of_isDomain
import Theorems.hex_ca.hex_bf.Thm_GlobalTheory_ConnDvr_injective_or_le_ker
import Theorems.hex_a5.hex_a6.Thm_GlobalTheory_ProperFunctions_isIso_appTop_of_isPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConnDvr
namespace GlobalTheory.ConnDvr
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (B : Over (Spec (CommRingCat.of V))) [IsProper B.hom], Function.Bijective B.hom.appTop.hom → GeometricallyConnected (thickObj V (IsLocalRing.maximalIdeal V) 0 B).hom → GeometricallyConnected B.hom := by
  intro V _ _ _ B _ hb hc
  refine ⟨geometrically_iff_of_commRing.2 ?_⟩
  intro K _ _ Y p q H
  rcases injective_or_le_ker (algebraMap V K) with h | h
  · have : FaithfulSMul V K := (faithfulSMul_iff_algebraMap_injective V K).2 h
    have hf : Module.Flat V K := inferInstance
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap V K))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact RingHom.flat_algebraMap_iff.2 hf
    have : IsIso B.hom.appTop := (ConcreteCategory.isIso_iff_bijective _).2 hb
    have : IsIso q.appTop := GlobalTheory.ProperFunctions.isIso_appTop_of_isPullback H
    have : IsDomain Γ(Y, ⊤) :=
      (asIso q.appTop).symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
    exact connectedSpace_of_isDomain Y
  · have h' : ∀ a ∈ IsLocalRing.maximalIdeal V ^ (0 + 1), algebraMap V K a = 0 := fun a ha => by
      rw [zero_add, pow_one] at ha
      exact h ha
    let y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (V ⧸ IsLocalRing.maximalIdeal V ^ (0 + 1))) :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ (algebraMap V K) h'))
    have hy : y ≫ thick V (IsLocalRing.maximalIdeal V) 0 =
        Spec.map (CommRingCat.ofHom (algebraMap V K)) := by
      simp only [y, thick, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    rw [← hy] at H
    let r : Y ⟶ pullback B.hom (thick V (IsLocalRing.maximalIdeal V) 0) :=
      pullback.lift p (q ≫ y) (by rw [H.w, Category.assoc])
    have H' : IsPullback r q (pullback.snd B.hom (thick V (IsLocalRing.maximalIdeal V) 0)) y := by
      refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (v₁₃ := B.hom) (h₂₂ := thick V _ 0) ?_ ?_
        (IsPullback.of_hasPullback _ _)
      · rw [pullback.lift_fst]; exact H
      · exact pullback.lift_snd _ _ _
    exact hc.geometrically_connectedSpace y r q H'
end GlobalTheory.ConnDvr
