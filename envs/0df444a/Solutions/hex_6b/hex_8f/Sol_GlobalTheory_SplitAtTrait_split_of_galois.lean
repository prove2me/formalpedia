-- Prove2me | solution 1 for GlobalTheory.SplitAtTrait.split_of_galois
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:36:02.584677+00:00
-- url     : https://prove2.me/submissions/6cc68e84-a2c0-41a5-8258-8ea9e281a9c1

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_3a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_44.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRResidueGaloisAutomorphismsStatement
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumMatchLengthSymmPreimagesStatement
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusPointWithCharactersIffPullDegStatement
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusExtensionDescentGaloisInvariantStatement
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
import Theorems.hex_08.hex_1f.Thm_GlobalTheory_SplitAtTrait_bc_rel
import Theorems.hex_c2.hex_6c.Thm_GlobalTheory_SplitAtTrait_torus_ext
import Theorems.hex_60.hex_26.Thm_GlobalTheory_SplitTorus_charUnit_val
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_T_exists_splitTorusExtension_descent_galois_invariant
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.SplitAtTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
set_option maxHeartbeats 1600000
theorem solution (hL : Laws) (h2 : Laws2) (h3 : Laws3) (h4 : Laws4) (h5 : Laws5) (h6 : Laws6) {V R : Type}
    [CommRing V] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {I : Ideal R} (hR : AdmBase R I)
    (hI : I = IsLocalRing.maximalIdeal R) (f : O' →+* V) (u : V) (χ : Sp V ⟶ Y.X) (t : SAB H (Sp V))
    (m : SABMap t Y.t χ) (g : V →+* R) (hf : ∀ x, x ≠ 0 → IsUnit (g (f x))) (hu : ¬ IsUnit (g u))
    (W : ArcWit Y a I (g.comp f) (g u) (spMap g ≫ χ)) (y : Sp (FractionRing R) ⟶ Xo.XF c)
    (hy : y ≫ Y.j = jK R ≫ spMap g ≫ χ) (k : Type) [Field k] (p : V →+* k) [(I ^ (0 + 1)).IsMaximal]
    (α : k →+* R ⧸ I ^ (0 + 1)) (hα : α.comp p = (Ideal.Quotient.mk _).comp g)
    (hG : letI := Ideal.Quotient.field (I ^ (0 + 1)); letI := α.toAlgebra
      FiniteDimensional k (R ⧸ I ^ (0 + 1)) ∧ IsGalois k (R ⧸ I ^ (0 + 1)) ∧
        ∀ τ : (R ⧸ I ^ (0 + 1)) ≃ₐ[k] (R ⧸ I ^ (0 + 1)), ∃ σ : R ≃+* R, (∀ x, σ (g x) = g x) ∧
          ∀ x, Ideal.Quotient.mk _ (σ x) = τ (Ideal.Quotient.mk _ x)) :
    ∃ S : SplitExt (Sp k), S.IsGt ((Over.pullback (spMap p)).obj t.G) := by
  letI := Ideal.Quotient.field (I ^ (0 + 1))
  letI := α.toAlgebra
  obtain ⟨hfin, hgal, haut⟩ := hG
  obtain ⟨n, hn⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ m W.m
  have sq : thick R I 0 ≫ spMap g = spMap α ≫ spMap p :=
    (spMap_comp g _).symm.trans ((congrArg spMap hα.symm).trans (spMap_comp p α))
  have sq' : thick R I 0 ≫ spMap (g.comp f) = spMap α ≫ spMap (p.comp f) := by
    rw [spMap_comp, spMap_comp, reassoc_of% sq]
  have gG : IsGrpPullback (thickObj R I 0 W.t.G) t.G (spMap α ≫ spMap p) ((fstG I 0 W.t.G).left ≫ n.φ) :=
    ((isGrpPullback_pullback W.t.G (thick R I 0)).comp n.cart).congr sq rfl
  have gB : IsGrpPullback (thickObj R I 0 W.P.D.toPre.P.A) a.D₀.P.A (spMap α ≫ spMap (p.comp f))
      (pullback.fst W.P.D.toPre.P.A.hom (thick R I 0) ≫ W.φ) :=
    ((isGrpPullback_pullback W.P.D.toPre.P.A (thick R I 0)).comp W.spec.1).congr sq' rfl
  obtain ⟨φG, G₁, G₂⟩ : ∃ φG : (thickObj R I 0 W.t.G).left ⟶ ((Over.pullback (spMap p)).obj t.G).left,
      φG ≫ pullback.fst t.G.hom (spMap p) = (fstG I 0 W.t.G).left ≫ n.φ ∧
      φG ≫ ((Over.pullback (spMap p)).obj t.G).hom = (thickObj R I 0 W.t.G).hom ≫ spMap α :=
    ⟨pullback.lift _ _ (gG.1.w.trans (Category.assoc _ _ _).symm), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨φB, B₁, B₂⟩ : ∃ φB : (thickObj R I 0 W.P.D.toPre.P.A).left ⟶
      ((Over.pullback (spMap (p.comp f))).obj a.D₀.P.A).left,
      φB ≫ pullback.fst a.D₀.P.A.hom (spMap (p.comp f)) = pullback.fst W.P.D.toPre.P.A.hom (thick R I 0) ≫ W.φ ∧
      φB ≫ ((Over.pullback (spMap (p.comp f))).obj a.D₀.P.A).hom =
        (thickObj R I 0 W.P.D.toPre.P.A).hom ≫ spMap α :=
    ⟨pullback.lift _ _ (gB.1.w.trans (Category.assoc _ _ _).symm), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have haff := (W.P.U.gt 0).q_affine
  refine GlobalTheory.T.exists_splitTorusExtension_descent_galois_invariant k (R ⧸ I ^ (0 + 1)) ((Over.pullback (spMap p)).obj t.G)
    ((Over.pullback (spMap (p.comp f))).obj a.D₀.P.A) (GlobalTheory.isAbelianScheme_pullback_obj _ _ a.D₀.P.isAb)
    (thickObj R I 0 W.t.G) (thickObj R I 0 W.P.D.toPre.P.A) W.P.D.toPre.X φG φB
    ((isGrpPullback_pullback t.G (spMap p)).cancel (gG.congr rfl G₁.symm) G₂)
    ((isGrpPullback_pullback a.D₀.P.A (spMap (p.comp f))).cancel (gB.congr rfl B₁.symm) B₂)
    (W.P.U.gt 0).q (W.P.U.gt 0).i (W.P.U.gt 0).q_hom (W.P.U.gt 0).q_flat (W.P.U.gt 0).q_surj inferInstance
    (W.P.U.gt 0).i_hom (W.P.U.gt 0).isKernel (fun τ s s₁ s₂ => ?_)
  obtain ⟨σ, σ₁, σ₂⟩ := haut τ
  have σg : (σ : R →+* R).comp g = g := RingHom.ext σ₁
  have σI : I.map (σ : R →+* R) ≤ I := by
    rw [hI, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (map_mem_nonunits_iff (σ : R →+* R) x).2 hx
  have σt : thick R I 0 ≫ spMap (σ : R →+* R) = spMap (τ : _ →+* _) ≫ thick R I 0 :=
    (spMap_comp _ _).symm.trans ((congrArg spMap (RingHom.ext σ₂)).trans (spMap_comp _ _))
  have τα : spMap (τ : _ →+* _) ≫ spMap α = spMap α :=
    (spMap_comp _ _).symm.trans (congrArg spMap (RingHom.ext τ.commutes))
  have c₀ : (fstG I 0 W.t.G).left ≫ W.t.G.hom = (thickObj R I 0 W.t.G).hom ≫ thick R I 0 := pullback.condition
  have rel := fun (T : Scheme.{0}) (z : T ⟶ (thickObj R I 0 W.t.G).left) =>
    bc_rel hL h2 h3 h4 h5 h6 hR hR hf hu (σ : R →+* R) σ.injective σI
      (by rw [← RingHom.comp_assoc, σg]) (σ₁ u).symm (by rw [← Category.assoc, ← spMap_comp, σg]) W W y hy 0 z (z ≫ s)
      (by rw [hn, ← reassoc_of% G₁, Category.assoc, reassoc_of% s₁])
      (by rw [reassoc_of% c₀, σt, c₀, Category.assoc, reassoc_of% s₂])
  have pq : (W.P.U.gt 0).pG.left = (W.P.U.gt 0).q.left ≫ pullback.fst W.P.D.toPre.P.A.hom (thick R I 0) := rfl
  constructor
  · apply pullback.hom_ext
    · have r₁ := (rel _ (𝟙 _)).1
      rw [Category.id_comp, Category.id_comp, pq] at r₁
      simp only [Category.assoc] at r₁ ⊢
      rw [B₁]; exact r₁.symm
    · have wq : (W.P.U.gt 0).q.left ≫ (thickObj R I 0 W.P.D.toPre.P.A).hom = (thickObj R I 0 W.t.G).hom :=
        Over.w _
      have B₂' : φB ≫ pullback.snd a.D₀.P.A.hom (spMap (p.comp f)) =
        (thickObj R I 0 W.P.D.toPre.P.A).hom ≫ spMap α := B₂
      simp only [Category.assoc]
      rw [B₂', reassoc_of% wq, reassoc_of% s₂, τα]
  · obtain ⟨τ₁, k₁, k₂⟩ := ((rel _ (W.P.U.gt 0).i.left).2 (fun x => (charUnit _ _ (W.e x)).val)).1
      ⟨𝟙 _, Category.id_comp _, fun x => by rw [Scheme.Hom.id_appTop]; rfl⟩
    rw [← k₁]
    congr 1
    have wi : (W.P.U.gt 0).i.left ≫ (thickObj R I 0 W.t.G).hom = (splitTorus _ W.P.D.toPre.X).hom := Over.w _
    refine torus_ext _ _ ?_ fun x => ?_
    · rw [GlobalTheory.SplitTorus.bcMap_hom, ← wi, reassoc_of% k₁, s₂, Category.assoc]
    · obtain ⟨x, rfl⟩ := W.e.surjective x
      refine Eq.trans ?_ (k₂ x).symm
      beta_reduce
      rw [GlobalTheory.SplitTorus.charUnit_val, GlobalTheory.SplitTorus.bcMap_appTop_chi]
