-- Prove2me | solution 1 for GlobalTheory.LieEigen.exists_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:43:52.223067+00:00
-- url     : https://prove2.me/submissions/b54f6ebc-d71e-4add-9a27-fb69f3c4a0dd

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_LieEigen_prodPts_smul
import Theorems.hex_9d.hex_e1.Thm_GlobalTheory_LieEigen_isTangent_prodPts
import Theorems.hex_ea.hex_a9.Thm_GlobalTheory_LieEigen_exists_prodPts
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_LieEigen_prodPts_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_44.hex_66.Thm_GlobalTheory_SqZero_comp_lieExp
import Theorems.hex_1f.hex_67.Thm_GlobalTheory_SqZero_isTangent_comp
import Theorems.hex_32.hex_00.Thm_GlobalTheory_SqZero_lieExp_add
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_SqZero_lieExp_congr
import Theorems.hex_0b.hex_51.Thm_GlobalTheory_SqZero_prodPts_eq_lieExp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LieEigen
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD dualMapR)
open GlobalTheory.SqZero (prodPts_eq_lieExp lieExp_add comp_lieExp lieExp_congr)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {n : ℕ}
  {v : Fin n → (epsR R ⟶ G)}
namespace GlobalTheory.LieEigen
theorem _root_.solution (hv : IsLieBasis v) {O : Type} [CommRing O] (act : OAct O G) :
    ∃ ρ : O →+* Module.End R (Fin n → R), ∀ a c, prodPts (ρ a c) v = prodPts c v ≫ act.act a := by
  have := act.hom
  choose T hT using fun a c =>
    exists_prodPts hv (SqZero.isTangent_comp (act.act a) (isTangent_prodPts hv.1 c))
  have inj : ∀ {c c'}, prodPts c v = prodPts c' v → c = c' := fun h => prodPts_injective hv h
  let L : O → Module.End R (Fin n → R) := fun a =>
    { toFun := T a
      map_add' := fun c c' => inj (by
        rw [prodPts_add hv.1, hT, hT, hT, prodPts_add hv.1]
        exact map_mul (IsMonHom.monoidHom (act.act a) _) _ _)
      map_smul' := fun r c => inj (by
        rw [RingHom.id_apply, prodPts_smul, hT, hT, prodPts_smul, Category.assoc]) }
  have hL : ∀ a c, prodPts (L a c) v = prodPts c v ≫ act.act a := hT
  refine ⟨RingHom.mk'
    { toFun := L
      map_one' := LinearMap.ext fun c => inj (by rw [hL, act.one, Category.comp_id]; rfl)
      map_mul' := fun a b => LinearMap.ext fun c => inj (by
        rw [Module.End.mul_apply, hL, hL, hL, mul_comm, act.mul, Category.assoc]) }
    fun a b => LinearMap.ext fun c => inj ?_, hL⟩
  change prodPts (L (a + b) c) v = prodPts (L a c + L b c) v
  rw [prodPts_add hv.1, hL, hL, hL, act.add, MonObj.comp_mul]
end GlobalTheory.LieEigen
