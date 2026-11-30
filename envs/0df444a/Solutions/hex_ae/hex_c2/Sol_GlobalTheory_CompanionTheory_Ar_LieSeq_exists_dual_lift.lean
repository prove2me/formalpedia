-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieSeq.exists_dual_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:57:08.062736+00:00
-- url     : https://prove2.me/submissions/c553d36d-297c-4f62-8185-92426a01f310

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
import Theorems.hex_f2.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_exists_stalkTo
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
namespace GlobalTheory.CompanionTheory.Ar.LieSeq
theorem _root_.solution {Y Z : Scheme.{0}} (f : Y ⟶ Z) [Smooth f] {k : Type} [Field k] (y : Sp k ⟶ Y)
    (w : Sp (DualNumber k) ⟶ Z) (h : spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ w = y ≫ f) :
    ∃ v : Sp (DualNumber k) ⟶ Y, spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ v = y ∧ v ≫ f = w := by
  let fs : DualNumber k →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom
  have hfs : Function.Surjective fs := fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  haveI : IsLocalHom fs := ⟨fun a ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha⟩
  let c : Sp k := IsLocalRing.closedPoint k
  let yp : Y := y c
  have hpt : (spMap fs) c = IsLocalRing.closedPoint (DualNumber k) :=
    IsLocalRing.comap_closedPoint fs
  have hw : w (IsLocalRing.closedPoint (DualNumber k)) = f yp := by
    have e : (spMap fs ≫ w) c = (y ≫ f) c := by rw [show spMap fs ≫ w = y ≫ f from h]
    simpa [Scheme.Hom.comp_apply, hpt] using e
  obtain ⟨βy, hβy⟩ := exists_stalkTo y yp rfl
  obtain ⟨βw, hβw⟩ := exists_stalkTo w (f yp) hw
  have hsm : (f.stalkMap yp).hom.FormallySmooth :=
    Scheme.Hom.mem_smoothLocus.mp (f.smoothLocus_eq_top.ge (Set.mem_univ yp))
  have hcomp : βw ≫ CommRingCat.ofHom fs = f.stalkMap yp ≫ βy := by
    apply Spec.map_injective
    rw [← cancel_mono (Z.fromSpecStalk (f yp))]
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hβw,
      Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, hβy]
    exact h
  algebraize [(f.stalkMap yp).hom]
  letI : Algebra (Z.presheaf.stalk (f yp)) k := ((βy.hom).comp (f.stalkMap yp).hom).toAlgebra
  letI : Algebra (Z.presheaf.stalk (f yp)) (DualNumber k) := (βw.hom).toAlgebra
  have e1 : ∀ b, fs (βw.hom b) = βy.hom ((f.stalkMap yp).hom b) := fun b =>
    congrArg (fun φ => φ.hom b) hcomp
  let F : Y.presheaf.stalk yp →ₐ[Z.presheaf.stalk (f yp)] k :=
    { βy.hom with commutes' := fun _ => rfl }
  let G : DualNumber k →ₐ[Z.presheaf.stalk (f yp)] k :=
    { fs with commutes' := fun b => e1 b }
  have hnil : IsNilpotent (RingHom.ker (G : DualNumber k →+* k)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    have ha : a.fst = 0 := ha
    have hb : b.fst = 0 := hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let l := Algebra.FormallySmooth.liftOfSurjective F G hfs hnil
  have hl : ∀ a, fs (l a) = βy.hom a := fun a =>
    Algebra.FormallySmooth.liftOfSurjective_apply F G hfs hnil a
  have hl2 : ∀ b, l ((f.stalkMap yp).hom b) = βw.hom b := fun b => l.commutes b
  refine ⟨Spec.map (CommRingCat.ofHom (l : Y.presheaf.stalk yp →+* DualNumber k)) ≫ Y.fromSpecStalk yp, ?_, ?_⟩
  · rw [← hβy, ← Category.assoc, spMap, ← Spec.map_comp]
    congr 2
    ext a
    exact hl a
  · rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp, ← hβw]
    exact congrArg (fun φ => Spec.map φ ≫ Z.fromSpecStalk (f yp))
      (CommRingCat.hom_ext (RingHom.ext fun b => hl2 b))
end GlobalTheory.CompanionTheory.Ar.LieSeq
