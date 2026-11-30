-- Prove2me | solution 1 for GlobalTheory.GeomComp.exists_finite_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:26:31.11613+00:00
-- url     : https://prove2.me/submissions/bbbb7baa-a513-46d2-bf25-6256d959bf01

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIntegralOfIsIntegralOfIsAlgClosed
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteExtGeomIntegralLocalization
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.GeomComp
namespace GlobalTheory.GeomComp
theorem _root_.solution (K C R : Type) [Field K] [Field C] [Algebra K C] [CommRing R] [Algebra K R]
    (Ω : IntermediateField K C) [Algebra.IsAlgebraic K Ω] (x : Ω ⊗[K] R) :
    ∃ (k : IntermediateField K C) (hk : k ≤ Ω) (e : k ⊗[K] R), FiniteDimensional K k ∧
      Algebra.TensorProduct.map (IntermediateField.inclusion hk) (AlgHom.id K R) e = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥, bot_le, 0, inferInstance, map_zero _⟩
  | tmul a r =>
    have ha : _root_.IsIntegral K (a : C) :=
      (Algebra.IsAlgebraic.isAlgebraic a).isIntegral.map Ω.val
    refine ⟨IntermediateField.adjoin K {(a : C)}, by simp,
      ⟨a, IntermediateField.mem_adjoin_simple_self K _⟩ ⊗ₜ r,
      IntermediateField.adjoin.finiteDimensional ha, ?_⟩
    rfl
  | add x y hx hy =>
    obtain ⟨k₁, h₁, e₁, f₁, rfl⟩ := hx
    obtain ⟨k₂, h₂, e₂, f₂, rfl⟩ := hy
    have key : ∀ (a b : IntermediateField K C) (hab : a ≤ b) (hb : b ≤ Ω) (e : a ⊗[K] R),
        Algebra.TensorProduct.map (IntermediateField.inclusion hb) (AlgHom.id K R)
          (Algebra.TensorProduct.map (IntermediateField.inclusion hab) (AlgHom.id K R) e) =
        Algebra.TensorProduct.map (IntermediateField.inclusion (hab.trans hb)) (AlgHom.id K R) e := by
      intro a b hab hb e
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul a r => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    refine ⟨k₁ ⊔ k₂, sup_le h₁ h₂,
      (Algebra.TensorProduct.map (IntermediateField.inclusion (le_sup_left : k₁ ≤ k₁ ⊔ k₂))
        (AlgHom.id K R) : k₁ ⊗[K] R →ₐ[K] _) e₁ +
      (Algebra.TensorProduct.map (IntermediateField.inclusion (le_sup_right : k₂ ≤ k₁ ⊔ k₂))
        (AlgHom.id K R) : k₂ ⊗[K] R →ₐ[K] _) e₂,
      inferInstance, ?_⟩
    rw [map_add, key, key]
end GlobalTheory.GeomComp
