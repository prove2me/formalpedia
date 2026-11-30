-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WedgeOf.Shuffle.map_iotaQ_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:40.268759+00:00
-- url     : https://prove2.me/submissions/96f299bf-fa86-4f45-aae4-73eb02a13226

import Mathlib
import Definitions.hex_12.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IotaQInjective
import Definitions.hex_bd.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrossProductKernelQuotientVanishing
import Theorems.hex_e4.hex_ec.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_mk_crossZ
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_exists_boundary
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_CechDR_IsPull1_add
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CechDR_IsPull2_add
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.WedgeOf
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeOf GlobalTheory.CompanionTheory.WedgeOf.Shuffle
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
namespace GlobalTheory.CompanionTheory.WedgeOf.Shuffle
theorem _root_.solution (R : Type) [CommRing R] (C : Type) [Category.{0} C] [Finite C] [Quiver.IsThin C]
    (F : C ⥤ CommAlgCat.{0} R) (t : H1 F ⊗[R] H1 F) (ht : TensorProduct.lift (crossB F) t = 0) :
    TensorProduct.map (iotaQ F) (iotaQ F) t = 0 := by
  obtain ⟨s, rfl⟩ := TensorProduct.map_surjective (H1.mk_surjective F) (H1.mk_surjective F) t
  rw [← mk_crossZ] at ht
  obtain ⟨w, hw⟩ := H2.mk_eq_zero.1 ht
  obtain ⟨u, v, huv⟩ := exists_boundary F s w hw
  let q := (LinearMap.range (d0 F)).mkQ
  have hq : ∀ g, q (d0 F g) = 0 := fun g ↦ (Submodule.Quotient.mk_eq_zero _).2 ⟨g, rfl⟩
  have h1 : ∀ s : Z1 F ⊗[R] Z1 F, TensorProduct.map (iotaQ F) (iotaQ F) (TensorProduct.map (H1.mk F) (H1.mk F) s) =
      TensorProduct.map q q (TensorProduct.map (Z1 F).subtype (Z1 F).subtype s) := fun s ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f h => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have h2 : ∀ v : C0 F ⊗[R] C1 F, TensorProduct.map q q (TensorProduct.map (d0 F) LinearMap.id v) = 0 := fun v ↦ by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul f h => simp [hq]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  have h3 : ∀ u : C1 F ⊗[R] C0 F, TensorProduct.map q q (TensorProduct.map LinearMap.id (d0 F) u) = 0 := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul f h => simp [hq]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  rw [h1, huv, map_sub, h2, h3, sub_zero]
end GlobalTheory.CompanionTheory.WedgeOf.Shuffle
