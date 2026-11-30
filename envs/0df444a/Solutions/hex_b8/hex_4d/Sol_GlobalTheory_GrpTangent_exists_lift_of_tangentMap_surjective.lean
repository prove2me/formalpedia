-- Prove2me | solution 1 for GlobalTheory.GrpTangent.exists_lift_of_tangentMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T17:15:51.239696+00:00
-- url     : https://prove2.me/submissions/7b7c7861-c3fa-4615-9758-40ef2001b9cf

import Theorems.hex_da.hex_ed.Thm_GlobalTheory_GrpTangent_epsZeroAt_epsBaseAt
import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Theorems.hex_37.hex_6d.Thm_GlobalTheory_GrpTangent_toFibre_injective
import Theorems.hex_61.hex_e5.Thm_GlobalTheory_GrpTangent_toFibre_surjective
import Theorems.hex_50.hex_b0.Thm_GlobalTheory_GrpTangent_toFibre_comp
import Theorems.hex_11.hex_02.Thm_GlobalTheory_GrpTangent_isTangent_toFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GrpTangent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR epsScaleR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (mulN torsion IsAbelianScheme)
open scoped CategoryTheory.Obj
open TangentCrit
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [GrpObj H]
variable {k : Type} [CommRing k] (p : Sp k ⟶ S)
variable (f : G ⟶ H) [IsMonHom f]
namespace GlobalTheory.GrpTangent
theorem _root_.solution
    (h : Function.Surjective (tangentMap ((Over.pullback p).map f))) (x : Over.mk p ⟶ G)
    (v : Over.mk (dualBase k ≫ p) ⟶ H) (hv : epsZeroAt p ≫ v = x ≫ f) :
    ∃ w : Over.mk (dualBase k ≫ p) ⟶ G, epsZeroAt p ≫ w = x ∧ w ≫ f = v := by
  have zeroBase {X : Over S} (g : Over.mk p ⟶ X) : epsZeroAt p ≫ epsBaseAt p ≫ g = g := by
    rw [← Category.assoc, epsZeroAt_epsBaseAt, Category.id_comp]
  obtain ⟨⟨w, hw⟩, e⟩ := h ⟨toFibre p (v * (epsBaseAt p ≫ x ≫ f)⁻¹), (isTangent_toFibre p _).mpr (by
    rw [comp_mul, GrpObj.comp_inv, zeroBase, hv, mul_inv_cancel])⟩
  obtain ⟨w, rfl⟩ := toFibre_surjective p w
  have e' : w ≫ f = v * (epsBaseAt p ≫ x ≫ f)⁻¹ :=
    toFibre_injective p ((toFibre_comp p w f).trans (congrArg Subtype.val e))
  refine ⟨w * (epsBaseAt p ≫ x), ?_, ?_⟩
  · rw [comp_mul, (isTangent_toFibre p w).mp hw, zeroBase, _root_.one_mul]
  · rw [mul_comp, e', Category.assoc, inv_mul_cancel_right]
end GlobalTheory.GrpTangent
