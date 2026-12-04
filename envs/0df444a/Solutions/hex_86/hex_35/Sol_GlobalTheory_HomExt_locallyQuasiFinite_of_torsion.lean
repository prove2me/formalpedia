-- Prove2me | solution 1 for GlobalTheory.HomExt.locallyQuasiFinite_of_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:22:24.613773+00:00
-- url     : https://prove2.me/submissions/85fd9b9b-41a2-4dfe-befb-18c9230ea3de

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfDensePartOfIsIntegral
import Definitions.hex_2a.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompPowEqOneOfPullbackHom
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteTorsionSemiAbelian
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOfIsClosedOfFiniteInterClosedPoints
import Definitions.hex_a2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHomExtensionSemiAbelianNormal
import Theorems.hex_72.hex_9d.Thm_GlobalTheory_HomExt_finite_torsion_points
import Theorems.hex_8d.hex_94.Thm_GlobalTheory_HomExt_finite_preimage_of_finite_lifts
import Theorems.hex_ff.hex_1c.Thm_GlobalTheory_SemiAbTorsion_comp_pow_points
import Theorems.hex_cf.hex_60.Thm_GlobalTheory_SemiAbTorsion_finite_points_over
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_34.hex_5d.Thm_GlobalTheory_jacobsonSpace_of_locallyOfFiniteType_int
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_jacobson_closedPoints_tools_int
import Theorems.hex_56.hex_ae.Thm_GlobalTheory_locallyQuasiFinite_of_finite_fibres_closedPoints
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory GlobalTheory.HomExt
namespace GlobalTheory.HomExt
theorem _root_.solution {X : Scheme.{0}} (z : X ⟶ Sp ℤ) [LocallyOfFiniteType z]
    {G G' Γ : Over X} [GrpObj G] [GrpObj G'] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (hG' : IsSemiAbelian G') (p : Γ ⟶ G) (q : Γ ⟶ G') [LocallyOfFiniteType p.left]
    (hext : ∀ {T : Scheme.{0}} (a b : T ⟶ Γ.left), a ≫ p.left = b ≫ p.left →
      a ≫ q.left = b ≫ q.left → a = b)
    (key : ∀ (k : Type) [Field k] (c : Sp k ⟶ Γ.left) (n : ℕ),
      c ≫ (p ^ n).left = c ≫ (1 : Γ ⟶ G).left → c ≫ (q ^ n).left = c ≫ (1 : Γ ⟶ G').left) :
    LocallyQuasiFinite p.left := by
  have : JacobsonSpace Γ.left := jacobsonSpace_of_locallyOfFiniteType_int (p.left ≫ G.hom ≫ z)
  have : JacobsonSpace G.left := jacobsonSpace_of_locallyOfFiniteType_int (G.hom ≫ z)
  refine locallyQuasiFinite_of_finite_fibres_closedPoints p.left fun w hw ↦ ?_
  have hσ : IsClosed ({p.left w} : Set G.left) := p.left.closePoints_subset_preimage_closedPoints hw
  generalize p.left w = σ at hσ
  have : Finite (G.left.residueField σ) :=
    (jacobson_closedPoints_tools_int G.left (G.hom ≫ z)).2.1 σ hσ
  let t₀ : Sp (G.left.residueField σ) ⟶ X := G.left.fromSpecResidueField σ ≫ G.hom
  have := SemiAbTorsion.finite_points_over z G (G.left.residueField σ) t₀
  let x₀ : Over.mk t₀ ⟶ G := Over.homMk (G.left.fromSpecResidueField σ) rfl
  have hn : 0 < Nat.card (Over.mk t₀ ⟶ G) := Nat.card_pos
  have hx₀ : x₀ ^ Nat.card (Over.mk t₀ ⟶ G) = 1 := pow_card_eq_one'
  generalize Nat.card (Over.mk t₀ ⟶ G) = n at hn hx₀
  let Ω := AlgebraicClosure (G.left.residueField σ)
  let r : Sp Ω ⟶ Sp (G.left.residueField σ) := spMap (algebraMap (G.left.residueField σ) Ω)
  let y : Sp Ω ⟶ G.left := r ≫ G.left.fromSpecResidueField σ
  have hy : σ ∈ Set.range y :=
    ⟨default, (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply σ _)⟩
  let r' : Over.mk (y ≫ G.hom) ⟶ Over.mk t₀ := Over.homMk r (Category.assoc _ _ _).symm
  have := finite_torsion_points hG' (y ≫ G.hom) hn
  refine (finite_preimage_of_finite_lifts p.left y ?_).subset
    (Set.preimage_mono (Set.singleton_subset_iff.mpr hy))
  let l : {x : Sp Ω ⟶ Γ.left // x ≫ p.left = y} → (Over.mk (y ≫ G.hom) ⟶ Γ) := fun x ↦
    Over.homMk x.1 (by
      change x.1 ≫ Γ.hom = y ≫ G.hom
      rw [← Over.w p, ← Category.assoc, x.2])
  have hl (x) : (l x ≫ q) ^ n = 1 := by
    have e : l x ≫ p = r' ≫ x₀ := Over.OverMorphism.ext x.2
    have h₁ : l x ≫ p ^ n = l x ≫ (1 : Γ ⟶ G) := by
      rw [SemiAbTorsion.comp_pow_points, e, ← SemiAbTorsion.comp_pow_points, hx₀, MonObj.comp_one,
        MonObj.comp_one]
    have h₂ : l x ≫ q ^ n = l x ≫ (1 : Γ ⟶ G') :=
      Over.OverMorphism.ext (key Ω x.1 n (congrArg CommaMorphism.left h₁))
    rwa [SemiAbTorsion.comp_pow_points, MonObj.comp_one] at h₂
  refine Finite.of_injective (β := {x : Over.mk (y ≫ G.hom) ⟶ G' // x ^ n = 1})
    (fun x ↦ ⟨l x ≫ q, hl x⟩) fun a b h ↦ Subtype.ext (hext _ _ (a.2.trans b.2.symm) ?_)
  exact congrArg (fun u ↦ u.1.left) h
end GlobalTheory.HomExt
