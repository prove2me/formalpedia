-- Prove2me | solution 1 for GlobalTheory.UT.ExactTerm.comp_generic_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:28:57.402564+00:00
-- url     : https://prove2.me/submissions/d7a14db7-3367-4965-bed3-b3644c64d95c

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_d8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorsionLift
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGeneratorNeZero
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExactTermAfterTorsion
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ExactTerm
open TWM TWO
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v)
namespace GlobalTheory.UT.ExactTerm
theorem _root_.solution :
    Function.Injective fun q : (TO hϖ hv).left ⟶ D.toPre.P.A.left => (ιS hϖ hv).left ≫ q := fun f g h => by
  have : IsProper D.toPre.P.A.hom := D.toPre.P.isAb.proper
  have e : f ≫ D.toPre.P.A.hom = g ≫ D.toPre.P.A.hom := by
    obtain ⟨a, ha⟩ := Spec.map_surjective (R := CommRingCat.of V) (S := CommRingCat.of (Ov v)) (f ≫ D.toPre.P.A.hom)
    obtain ⟨b, hb⟩ := Spec.map_surjective (R := CommRingCat.of V) (S := CommRingCat.of (Ov v)) (g ≫ D.toPre.P.A.hom)
    have e₁ : a ≫ CommRingCat.ofHom (algebraMap (Ov v) F) = b ≫ CommRingCat.ofHom (algebraMap (Ov v) F) :=
      Spec.map_injective (by
        rw [Spec.map_comp, Spec.map_comp, ha, hb]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.toPre.P.A.hom) h).trans (Category.assoc _ _ _)))
    have e₂ : a = b := CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext
      (RingHom.congr_fun (congrArg CommRingCat.Hom.hom e₁) x))
    exact ha.symm.trans ((congrArg Spec.map e₂).trans hb)
  have hU : ValuativeCriterion.Uniqueness D.toPre.P.A.hom := IsSeparated.valuativeCriterion _
  let S : ValuativeCommSq D.toPre.P.A.hom :=
    { R := Ov v, K := F, i₁ := (ιS hϖ hv).left ≫ f, i₂ := f ≫ D.toPre.P.A.hom, commSq := ⟨Category.assoc _ _ _⟩ }
  exact congrArg CommSq.LiftStruct.l ((hU S).elim ⟨f, rfl, rfl⟩ ⟨g, h.symm, e.symm⟩)
end GlobalTheory.UT.ExactTerm
