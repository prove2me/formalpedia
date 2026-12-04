-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.XR.LevelPt.exists_of_tateIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:57:53.465488+00:00
-- url     : https://prove2.me/submissions/fd0aa413-8128-47e7-893c-d03bf309314e

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_58.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoBaseChangeStatement
import Definitions.hex_71.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoPullbackEquivStatement
import Definitions.hex_d3.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullLevelFiniteExtension
import Theorems.hex_60.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_XR_LevelPt_exists_finite_subfield
import Theorems.hex_a9.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_XR_LevelPt_spMap_comp_spMap
import Theorems.hex_4a.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_XR_LevelPt_epi_spMap
import Theorems.hex_f4.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_XR_LevelPt_exists_reps
import Theorems.hex_fb.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_XR_LevelPt_exists_extend
import Theorems.hex_6f.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_XR_LevelPt_finite_La
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_5a.hex_18.Thm_GlobalTheory_CompanionTheory_Relay_tate_iso_base_change
import Theorems.hex_11.hex_f6.Thm_GlobalTheory_T_tate_iso_base_change
import Theorems.hex_74.hex_70.Thm_GlobalTheory_T_tate_iso_pullback_equiv
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_e2.hex_70.Thm_PositivityTheory_HtPt_Mg_epi_spMap
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR GlobalTheory.CompanionTheory.Ar.XR.LevelPt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.XR.LevelPt
theorem _root_.solution {D : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O]
    {β : O →+* c.F} (Y : Model Xo c β) {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [IsAlgClosed L] [CharZero L] (y : Sp K ⟶ Xo.XF c) (N : ℕ) (hN : 1 ≤ N)
    (I : TateIsoAt D Y.oF.t (spMap (algebraMap K L) ≫ y)) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (z : Ωˣ)
      (ev : D.La → (Over.mk (spMap (algebraMap K Ω) ≫ y ≫ Y.j) ⟶ Y.t.G)),
      FiniteDimensional K Ω ∧ IsFullLevelAt D Y.t (spMap (algebraMap K Ω) ≫ y ≫ Y.j) N z ev := by
  classical
  have hN0 : 0 < N := hN
  haveI := Y.oF.proper

  let q : pullback Y.oF.t.G.hom y ⟶ Sp K := pullback.snd _ _
  have hw : ∀ a, (I.ev N a).left ≫ Y.oF.t.G.hom = spMap (algebraMap K L) ≫ y := fun a =>
    Over.w (I.ev N a)
  let g : D.La → (Sp L ⟶ pullback Y.oF.t.G.hom y) := fun a =>
    pullback.lift (I.ev N a).left (spMap (algebraMap K L)) (hw a)
  have hg : ∀ a, g a ≫ q = spMap (algebraMap K L) := fun a => pullback.lift_snd _ _ _
  have hgf : ∀ a, g a ≫ pullback.fst _ _ = (I.ev N a).left := fun a => pullback.lift_fst _ _ _
  haveI := finite_La D
  obtain ⟨T, _, r, u, hru⟩ := exists_reps D.La N hN0
  choose F hF e he using fun τ : T => exists_finite_subfield q (g (u τ)) (hg _)

  let Fz : IntermediateField K L := IntermediateField.adjoin K {((I.ζ N : Lˣ) : L)}
  haveI : FiniteDimensional K Fz := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  haveI : ∀ τ, FiniteDimensional K (F τ) := hF
  let Ω : IntermediateField K L := Fz ⊔ ⨆ τ, F τ
  have hΩfin : FiniteDimensional K Ω := by
    haveI : FiniteDimensional K (⨆ τ, F τ : IntermediateField K L) :=
      IntermediateField.finiteDimensional_iSup_of_finite
    exact IntermediateField.finiteDimensional_sup _ _
  have hFΩ : ∀ τ, F τ ≤ Ω := fun τ => (le_iSup F τ).trans le_sup_right
  have hz : ((I.ζ N : Lˣ) : L) ∈ Ω :=
    (le_sup_left : Fz ≤ Ω) (IntermediateField.subset_adjoin K _ rfl)
  let z : (↥Ω)ˣ := Units.mk0 ⟨_, hz⟩ (fun h => (I.ζ N).ne_zero (congrArg Subtype.val h))
  let eΩ : T → (Sp Ω ⟶ pullback Y.oF.t.G.hom y) := fun τ =>
    spMap (IntermediateField.inclusion (hFΩ τ)).toRingHom ≫ e τ
  have heΩ : ∀ τ, spMap (algebraMap Ω L) ≫ eΩ τ = g (u τ) := fun τ => by
    rw [← he τ]
    simp only [eΩ]
    rw [← Category.assoc, spMap_comp_spMap]
    rfl
  haveI := epi_spMap (algebraMap Ω L)
  have hover : ∀ τ, eΩ τ ≫ q = spMap (algebraMap K Ω) := fun τ => by
    rw [← cancel_epi (spMap (algebraMap Ω L)), ← Category.assoc, heΩ, hg, spMap_comp_spMap]
    rfl
  have hpull : ∀ τ, eΩ τ ≫ pullback.fst _ _ ≫ Y.oF.t.G.hom = spMap (algebraMap K Ω) ≫ y := fun τ => by
    calc eΩ τ ≫ pullback.fst _ _ ≫ Y.oF.t.G.hom = eΩ τ ≫ q ≫ y := congrArg (eΩ τ ≫ ·) pullback.condition
      _ = (eΩ τ ≫ q) ≫ y := (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ y) (hover τ)

  have hφ : Y.m.φ ≫ Y.t.G.hom = Y.oF.t.G.hom ≫ Y.j := Y.m.cart.1.w
  have hevw : ∀ τ, (eΩ τ ≫ pullback.fst _ _ ≫ Y.m.φ) ≫ Y.t.G.hom = spMap (algebraMap K Ω) ≫ y ≫ Y.j := fun τ => by
    have h := congrArg (· ≫ Y.j) (hpull τ)
    simp only [Category.assoc] at h ⊢
    rw [hφ]
    exact h
  let ev : D.La → (Over.mk (spMap (algebraMap K Ω) ≫ y ≫ Y.j) ⟶ Y.t.G) := fun a =>
    Over.homMk (eΩ (r a) ≫ pullback.fst _ _ ≫ Y.m.φ) (hevw (r a))
  refine ⟨Ω, inferInstance, inferInstance, z, ev, hΩfin, ?_⟩
  intro k _ _ i

  haveI : Algebra.IsAlgebraic Ω L := Algebra.IsAlgebraic.tower_top (K := K) Ω
  obtain ⟨i', hi'⟩ : ∃ i' : L →+* k, ∀ x : Ω, i' (algebraMap Ω L x) = i x := exists_extend i
  have hcomp : i'.comp (algebraMap Ω L) = i := RingHom.ext hi'
  have hprop : IsProper (pullback.snd Y.oF.t.G.hom (spMap (algebraMap K L) ≫ y)) := inferInstance
  obtain ⟨I', hI'⟩ := GlobalTheory.T.tate_iso_base_change E H D (Xo.XF c) Y.oF.t L k i' _ hprop I
  have hx : spMap i ≫ spMap (algebraMap K Ω) ≫ y ≫ Y.j =
      (spMap i' ≫ spMap (algebraMap K L) ≫ y) ≫ (Y.jQ ≫ pullback.fst _ _) := by
    have h1 : spMap i ≫ spMap (algebraMap K Ω) = spMap i' ≫ spMap (algebraMap K L) := by
      rw [spMap_comp_spMap, spMap_comp_spMap, ← hcomp]
      rfl
    rw [← Category.assoc, h1]
    simp only [Category.assoc]
    rfl
  obtain ⟨I'', hζ, hev⟩ := (GlobalTheory.T.tate_iso_pullback_equiv E H D Y.X (Xo.XF c) Y.t Y.oF.t _ Y.m k _ _ hx).2 I'
  refine ⟨I'', ?_, fun a => ?_⟩
  · rw [← hζ]
    rw [(hI' N hN0).1]
    exact hi' z
  · obtain ⟨b, hb⟩ := hru a
    have hev1 : I.ev N a = I.ev N (u (r a)) := by
      have : I.ev N (N • b) = 1 := (I.ker N hN0 _).2 ⟨b, rfl⟩
      conv_lhs => rw [hb]
      rw [I.add, this, _root_.mul_one]
    have h2 : (I.ev N a).left = spMap (algebraMap Ω L) ≫ eΩ (r a) ≫ pullback.fst _ _ := by
      rw [← Category.assoc, heΩ, hgf, hev1]
    rw [← hev, (hI' N hN0).2 a, h2]
    show _ = spMap i ≫ eΩ (r a) ≫ pullback.fst _ _ ≫ Y.m.φ
    simp only [Category.assoc]
    rw [← Category.assoc (spMap i'), spMap_comp_spMap, hcomp]
end GlobalTheory.CompanionTheory.Ar.XR.LevelPt
