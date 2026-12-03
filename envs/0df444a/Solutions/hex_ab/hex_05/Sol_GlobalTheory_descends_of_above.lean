-- Prove2me | solution 1 for GlobalTheory.descends_of_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:56.929005+00:00
-- url     : https://prove2.me/submissions/9fce58cd-6b92-4989-8933-bfbf6b3b25e3

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelFiniteOverModuliModelDescends
import Theorems.hex_7a.hex_62.Thm_GlobalTheory_isPullback_genericFibre_of_isFinite
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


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
open GlobalTheory.Models
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (O₀ : Type) [CommRing O₀] (β₀ : O₀ →+* KA l) (C : Cpt Xo.s Xo.univ.t β₀) (b : O₀ →+* O) (_ : (ofModel Y).Above C b (pullback.fst _ _) Y.m0.toSABMap), IsDedFrac β₀ → IsDedFrac β → β.comp b = (IntermediateField.inclusion c.le).toRingHom.comp β₀ → Y.Descends := by
  intro E _ _ _ H D l Xo c O _ β Y O₀ _ β₀ C b A hβ₀ hβ hb

  have hsm : Smooth (spMap (IntermediateField.inclusion c.le).toRingHom) := by
    change Smooth (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion c.le).toRingHom))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    let _ : Algebra (KA l) c.F := (IntermediateField.inclusion c.le).toRingHom.toAlgebra
    have : IsScalarTower ℚ (KA l) c.F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have : FiniteDimensional ℚ c.F := c.fin
    have : FiniteDimensional (KA l) c.F := Module.Finite.of_restrictScalars_finite ℚ (KA l) c.F
    have : Algebra.IsSeparable (KA l) c.F := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : Algebra.FormallyEtale (KA l) c.F := Algebra.FormallyEtale.of_isSeparable _ _
    have : Algebra.FinitePresentation (KA l) c.F :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    show Algebra.Smooth (KA l) c.F
    exact ⟨inferInstance, inferInstance⟩

  have hCn : GlobalTheory.IsNormalScheme C.X := ⟨fun x => (C.normal x).1, fun x => (C.normal x).2⟩
  have hYn : GlobalTheory.IsNormalScheme Y.X := ⟨fun x => (Y.normal x).1, fun x => (Y.normal x).2⟩
  have hCft : LocallyOfFiniteType C.s := by
    obtain ⟨N, i, hi, hcomp⟩ := C.proj
    have := isProper_str O₀ N
    rw [← hcomp]
    infer_instance
  obtain ⟨π, hπ, hfin, hjc, φμ, hmu, hφc⟩ : ∃ (π : Y.X ⟶ C.X) (hπ : π ≫ C.s = Y.s ≫ spMap b),
      IsFinite (pullback.lift π Y.s hπ) ∧
      (Y.jQ ≫ pullback.fst _ _) ≫ π = pullback.fst _ _ ≫ C.jQ ≫ pullback.fst _ _ ∧
      ∃ φμ : Y.t.G.left ⟶ C.t.G.left, IsGrpPullback Y.t.G C.t.G π φμ ∧
        Y.m.φ ≫ φμ = Y.m0.toSABMap.φ ≫ C.m.φ :=
    ⟨A.π, A.π_over, A.fin, A.j_comm, A.mu.φ, A.mu.cart, A.φ_comm⟩
  have hspec : spMap β ≫ spMap b = spMap (IntermediateField.inclusion c.le).toRingHom ≫ spMap β₀ := by
    change Spec.map (CommRingCat.ofHom β) ≫ Spec.map (CommRingCat.ofHom b) =
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion c.le).toRingHom) ≫
        Spec.map (CommRingCat.ofHom β₀)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hb]

  obtain ⟨e, he₁, he₂⟩ : ∃ e : pullback Y.s (spMap β) ⟶ pullback C.s (spMap β₀),
      e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ π ∧
      e ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (IntermediateField.inclusion c.le).toRingHom := by
    refine ⟨pullback.lift (pullback.fst _ _ ≫ π)
      (pullback.snd _ _ ≫ spMap (IntermediateField.inclusion c.le).toRingHom) ?_,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    rw [Category.assoc, hπ, ← Category.assoc, pullback.condition, Category.assoc, hspec,
      Category.assoc]
  have hj : Y.jQ ≫ e = pullback.fst _ _ ≫ C.jQ := by
    apply pullback.hom_ext
    · rw [Category.assoc, he₁, ← Category.assoc, hjc, Category.assoc]
    · rw [Category.assoc, he₂, ← Category.assoc, Y.jQ_over, Category.assoc, C.jQ_over,
        pullback.condition]
  have : IsOpenImmersion C.jQ := C.jQ_open
  have : IsDominant C.jQ := ⟨C.jQ_dense⟩
  have : IsDominant Y.jQ := ⟨Y.jQ_dense⟩
  have hpb := isPullback_genericFibre_of_isFinite β₀ β b (IntermediateField.inclusion c.le).toRingHom
    hβ₀.2.2 hβ.2.2 hb C.s Y.s Xo.s π hπ C.jQ C.jQ_over Y.jQ Y.jQ_over e he₁ he₂ hj

  have hCm : IsGrpPullback Xo.univ.t.G C.t.G (C.jQ ≫ pullback.fst _ _) C.m.φ := C.m.cart
  obtain ⟨φK, hφK₁, hφK₂⟩ : ∃ φK : Xo.univ.t.G.left ⟶ pullback C.t.G.hom (pullback.fst C.s (spMap β₀)),
      φK ≫ pullback.fst _ _ = C.m.φ ∧ φK ≫ pullback.snd _ _ = Xo.univ.t.G.hom ≫ C.jQ := by
    refine ⟨pullback.lift C.m.φ (Xo.univ.t.G.hom ≫ C.jQ) ?_, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
    rw [hCm.1.w, Category.assoc]
  have hGK := isGrpPullback_pullback C.t.G (pullback.fst C.s (spMap β₀))
  have h3 : IsGrpPullback Xo.univ.t.G ((Over.pullback (pullback.fst C.s (spMap β₀))).obj C.t.G)
      C.jQ φK := by
    refine IsGrpPullback.cancel hGK ?_ hφK₂
    have e1 : φK ≫ pullback.fst C.t.G.hom (pullback.fst C.s (spMap β₀)) = C.m.φ := hφK₁
    rw [e1]
    exact hCm

  have h6 := isGrpPullback_pullback Y.t.G (pullback.fst Y.s (spMap β))
  obtain ⟨φ₂, hφ₂₁, hφ₂₂⟩ : ∃ φ₂ : pullback Y.t.G.hom (pullback.fst Y.s (spMap β)) ⟶
      pullback C.t.G.hom (pullback.fst C.s (spMap β₀)),
      φ₂ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φμ ∧ φ₂ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ e := by
    refine ⟨pullback.lift (pullback.fst _ _ ≫ φμ) (pullback.snd _ _ ≫ e) ?_,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    rw [Category.assoc, hmu.1.w, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
      he₁]
  have h7 : IsGrpPullback ((Over.pullback (pullback.fst Y.s (spMap β))).obj Y.t.G)
      ((Over.pullback (pullback.fst C.s (spMap β₀))).obj C.t.G) e φ₂ := by
    refine IsGrpPullback.cancel hGK ?_ hφ₂₂
    have e1 : φ₂ ≫ pullback.fst C.t.G.hom (pullback.fst C.s (spMap β₀)) =
        pullback.fst Y.t.G.hom (pullback.fst Y.s (spMap β)) ≫ φμ := hφ₂₁
    rw [e1, he₁]
    exact IsGrpPullback.comp h6 hmu

  have hYm : IsGrpPullback Y.oF.t.G Y.t.G (Y.jQ ≫ pullback.fst _ _) Y.m.φ := Y.m.cart
  obtain ⟨ψ, hψ₁, hψ₂⟩ : ∃ ψ : Y.oF.t.G.left ⟶ pullback Y.t.G.hom (pullback.fst Y.s (spMap β)),
      ψ ≫ pullback.fst _ _ = Y.m.φ ∧ ψ ≫ pullback.snd _ _ = Y.oF.t.G.hom ≫ Y.jQ := by
    refine ⟨pullback.lift Y.m.φ (Y.oF.t.G.hom ≫ Y.jQ) ?_, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
    rw [hYm.1.w, Category.assoc]
  have hm0 := Y.m0.toSABMap.cart.1.w
  have h10 : ψ ≫ φ₂ = Y.m0.toSABMap.φ ≫ φK := by
    apply pullback.hom_ext
    · rw [Category.assoc, hφ₂₁, ← Category.assoc, hψ₁, hφc, Category.assoc, hφK₁]
    · rw [Category.assoc, hφ₂₂, ← Category.assoc, hψ₂, Category.assoc, hj, Category.assoc, hφK₂,
        ← Category.assoc, ← Category.assoc, hm0]
  unfold Model.Descends
  exact ⟨_, pullback.snd C.s (spMap β₀), (Over.pullback (pullback.fst C.s (spMap β₀))).obj C.t.G,
    inferInstance, C.jQ, φK, e, (Over.pullback (pullback.fst Y.s (spMap β))).obj Y.t.G, inferInstance,
    pullback.fst Y.t.G.hom (pullback.fst Y.s (spMap β)), φ₂, ψ, C.jQ_open, C.jQ_over, h3, hpb, hj,
    h6, h7, hψ₁, hψ₂, h10⟩
end GlobalTheory
