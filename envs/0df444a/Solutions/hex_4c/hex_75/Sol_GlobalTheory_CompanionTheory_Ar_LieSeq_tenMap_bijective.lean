-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieSeq.tenMap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:51.588308+00:00
-- url     : https://prove2.me/submissions/8b8d7e95-244f-4ffc-806e-5e28640b795a

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_0e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermLieBasisStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_f0.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothQ
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
import Definitions.hex_df.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLattice
import Theorems.hex_c9.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_tenMap_tmul
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsIso_refl
import Theorems.hex_c6.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_refl
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSeq
variable {Ch : Type} [AddCommGroup Ch]
variable (k : Type) [Field k]
namespace GlobalTheory.CompanionTheory.Ar.LieSeq
theorem _root_.solution [Module.Free ℤ Ch] [Module.Finite ℤ Ch] : Function.Bijective (tenMap (Ch := Ch) k) := by
  let e : TensorProduct ℤ k (abelian₂ Ch) ≃ₗ[ℤ] (Ch →+ k) :=
    (TensorProduct.congr (LinearEquiv.refl ℤ k) lamDual) ≪≫ₗ (TensorProduct.comm ℤ k (Module.Dual ℤ Ch)) ≪≫ₗ
      (dualTensorHomEquiv ℤ Ch k) ≪≫ₗ (addMonoidHomLequivInt ℤ).symm
  have : (tenMap (Ch := Ch) k : _ → _) = e := by
    funext z
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c l =>
      rw [tenMap_tmul]
      refine AddMonoidHom.ext fun χ => ?_
      have e2 : ((dualTensorHomEquiv ℤ Ch k) (lamDual l ⊗ₜ[ℤ] c)) χ = (lamDual l χ) • c := by
        simp [dualTensorHomEquiv]
      have e3 : (e (c ⊗ₜ[ℤ] l)) χ = ((dualTensorHomEquiv ℤ Ch k) (lamDual l ⊗ₜ[ℤ] c)) χ := rfl
      rw [e3, e2, zsmul_eq_mul, _root_.mul_comm]
      rfl
  rw [this]
  exact e.bijective
end GlobalTheory.CompanionTheory.Ar.LieSeq
