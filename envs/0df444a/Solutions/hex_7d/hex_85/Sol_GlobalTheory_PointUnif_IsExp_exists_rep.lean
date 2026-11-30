-- Prove2me | solution 1 for GlobalTheory.PointUnif.IsExp.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:45:05.317845+00:00
-- url     : https://prove2.me/submissions/b9a03086-e5b1-4c9d-8066-1e9a32a9f120

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EpsPtScaleZero
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_PointUnif_linear_eq_zero_of_discrete
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointUnif
open GlobalTheory.TangentOrigin GlobalTheory.LieEtale GlobalTheory.EigenSplit
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp ℂ ⟶ S} {g g' : ℕ}
variable {e : (Fin g → ℂ) → (Over.mk y ⟶ G)}
variable {O : Type} [CommRing O] (act : OAct O G)
namespace GlobalTheory.PointUnif
namespace IsExp
theorem _root_.solution (he : IsExp e) (Λ : Submodule ℤ (Fin g → ℂ)) (hΛ : DiscreteTopology Λ)
    (hker : ∀ z, e z = 1 ↔ z ∈ Λ)
    (hF : ∀ a, ∃ F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ z, e (F z) = e z ≫ act.act a) :
    ∃ ρ : O →+* Module.End ℂ (Fin g → ℂ), ∀ a z, e (ρ a z) = e z ≫ act.act a := by
  choose F hF using hF
  have hu : ∀ A B : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), (∀ z, e (A z) = e (B z)) → A = B := fun A B h => by
    refine sub_eq_zero.1 (linear_eq_zero_of_discrete Λ hΛ _ fun z => (hker _).1 ?_)
    have := he.1 ((A - B) z) (B z)
    rw [LinearMap.sub_apply, sub_add_cancel, h] at this
    exact mul_eq_right.1 this.symm
  refine ⟨RingHom.mk' ⟨⟨F, hu _ _ fun z => ?_⟩, fun a b => hu _ _ fun z => ?_⟩ fun a b => hu _ _ fun z => ?_, hF⟩
  · rw [hF, act.one, Category.comp_id]; rfl
  · show e (F (a * b) z) = e (F a (F b z))
    rw [hF, hF, hF, mul_comm, act.mul, Category.assoc]
  · show e (F (a + b) z) = e (F a z + F b z)
    rw [he.1, hF, hF, hF, act.add, MonObj.comp_mul]
end IsExp
end GlobalTheory.PointUnif
