-- Prove2me | solution 1 for GlobalTheory.KeyGalDesc.exists_keyPB_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:59:56.117416+00:00
-- url     : https://prove2.me/submissions/80ee0160-4f30-465f-a638-e2df4f41c3c2

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Theorems.hex_1f.hex_0c.Thm_GlobalTheory_KeyCancel_dualNumber_ringHom_ext
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_c2.hex_cc.Thm_GlobalTheory_LieCombBaseChange_epsScale_over
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_14.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_iso
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply


section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KeyGalDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
private lemma presheaf_map_constFn {A : Type} [CommRing A] {X : Scheme.{0}} (p : X ⟶ Sp A) {U V : X.Opens} (h : V ≤ U)
    (c : A) : (X.presheaf.map (homOfLE h).op).hom (constFn p U c) = constFn p V c := by
  have key : ∀ (e : U ≤ p ⁻¹ᵁ ⊤) (e' : V ≤ p ⁻¹ᵁ ⊤) (z : Γ(Sp A, ⊤)),
      (X.presheaf.map (homOfLE h).op).hom ((p.appLE ⊤ U e).hom z) = (p.appLE ⊤ V e').hom z := by
    intro e e' z
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_map]
  exact key _ _ _
private lemma appLE_constFn_theta_law {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {X Y : Scheme.{0}}
    (p : X ⟶ Sp A) (q : Y ⟶ Sp B) (φ : Y ⟶ X) (hsq : φ ≫ p = q ≫ spMap f) (U : X.Opens) (V : Y.Opens)
    (h : V ≤ φ ⁻¹ᵁ U) (c : A) : (φ.appLE U V h).hom (constFn p U c) = constFn q V (f c) := by
  have key : ∀ (e : U ≤ p ⁻¹ᵁ ⊤) (e' : V ≤ q ⁻¹ᵁ ⊤) (z : Γ(Sp A, ⊤)),
      (φ.appLE U V h).hom ((p.appLE ⊤ U e).hom z) = (q.appLE ⊤ V e').hom ((spMap f).appTop.hom z) := by
    intro e e' z
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    generalize_proofs e₃
    revert e₃
    rw [hsq]
    intro e₃
    rw [Scheme.Hom.comp_appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    rfl
  have hn := congrArg (fun g => g.hom c) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hn
  unfold constFn
  rw [hn]
  exact key _ _ _
private lemma isUnit_of_sec_eq_const_mul_nonvanishing {A : Type} [CommRing A] (P : Out.PolAV (Sp A)) (th th' : P.L.Sec) (a : A)
    (ha : ∀ i, LB.Sec.f th' i = constFn P.A.hom _ a * LB.Sec.f th i)
    (hth' : ∀ s : Sp A, ∃ x : P.A.left, P.A.hom x = s ∧ x ∈ Out.nonzeroLocus th') : IsUnit a := by
  by_contra hna
  obtain ⟨m, hm, ham⟩ := Ideal.exists_le_maximal (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨x, hx, hxL⟩ := hth' ⟨m, hm.isPrime⟩
  unfold Out.nonzeroLocus at hxL
  rw [TopologicalSpace.Opens.mem_iSup] at hxL
  obtain ⟨k, hk⟩ := hxL
  rw [ha, Scheme.basicOpen_mul] at hk
  have hk1 := hk.1
  unfold constFn Scheme.Hom.appLE at hk1
  rw [CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen,
    basicOpen_eq_of_affine] at hk1
  have h2 : P.A.hom x ∈ PrimeSpectrum.basicOpen a := hk1.2
  rw [hx] at h2
  exact (show a ∉ m from h2) (ham (Ideal.subset_span rfl))
private lemma isLieComb_comp_cast' {A : Type} [CommRing A] {G : Over (Sp A)} [GrpObj G] {m n : ℕ} (h : m = n)
    {c : Fin n → A} {v : Fin n → (epsR A ⟶ G)} {w : epsR A ⟶ G} (hc : IsLieComb c v w) :
    IsLieComb (fun k : Fin m => c (k.cast h)) (fun k => v (k.cast h)) w := by
  subst h
  simpa using hc
private lemma isLieBasis_comp_cast {A : Type} [CommRing A] {G : Over (Sp A)} [GrpObj G] {m n : ℕ} (h : m = n)
    {v : Fin n → (epsR A ⟶ G)} (hv : IsLieBasis v) : IsLieBasis (fun k : Fin m => v (k.cast h)) := by
  subst h
  simpa using hv
end GlobalTheory.KeyGalDesc
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyGalDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
namespace GlobalTheory.KeyGalDesc
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : Out.PolAV (Sp R))
    (hg rig hr th hth v hv th' hth' v' hv') (a : R) (Mx : Matrix (Fin P.g) (Fin P.g) R)
    (ha : ∀ i, LB.Sec.f th' i = constFn P.A.hom _ a * LB.Sec.f th i) (hM : ∀ i, IsLieComb (Mx i) v (v' i)) :
    ∃ (Q : Out.PolAV (Sp R')) (hg₁ : _) (rig₁ : _) (hr₁ : _) (th₁ : _) (hth₁ : _) (v₁ : _) (hv₁ : _) (th₁' : _) (hth₁' : _)
      (v₁' : _) (hv₁' : _) (Mx₁ : Matrix (Fin Q.g) (Fin Q.g) R'),
      KeyPB ⟨Q, hg₁, rig₁, hr₁, th₁, hth₁, v₁, hv₁⟩ ⟨P, hg, rig, hr, th, hth, v, hv⟩ f ∧
      KeyPB ⟨Q, hg₁, rig₁, hr₁, th₁', hth₁', v₁', hv₁'⟩ ⟨P, hg, rig, hr, th', hth', v', hv'⟩ f ∧
      (∀ i, LB.Sec.f th₁' i = constFn Q.A.hom _ (f a) * LB.Sec.f th₁ i) ∧ (∀ i, IsLieComb (Mx₁ i) v₁ (v₁' i)) ∧
      Mx₁.det = f Mx.det := by
  classical
  obtain ⟨y, hy⟩ := exists_keyPB_ring (⟨P, hg, rig, hr, th, hth, v, hv⟩ : KeyIn R) f
  obtain ⟨y₂, hy₂⟩ := exists_keyPB_ring (⟨P, hg, rig, hr, th', hth', v', hv'⟩ : KeyIn R) f
  obtain ⟨φ, he, w, hgq, F, hpb, hwg, hrig, hth1, hF1, hFe, hv1⟩ := id hy
  obtain ⟨φ₂, -, -, hgq₂, F₂, hpb₂, -, -, -, hF₂1, hF₂e, hv₂⟩ := hy₂

  have hF : F = ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f := by
    apply GlobalTheory.KeyCancel.dualNumber_ringHom_ext
    · intro c
      rw [hF1]
      have pr1 : ∀ c : R, ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f (algebraMap R _ c) = algebraMap R' _ (f c) := by
        clear * - f
        intro c
        unfold ReciprocityTheory.ChartRestriction.G.Chart.dualMapR
        apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
      exact (pr1 c).symm
    · rw [hFe]
      have pr2 : ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f DualNumber.eps = DualNumber.eps := by
        clear * - f
        unfold ReciprocityTheory.ChartRestriction.G.Chart.dualMapR
        apply TrivSqZeroExt.ext <;> simp
      exact pr2.symm
  have hF₂ : F₂ = F := by
    apply GlobalTheory.KeyCancel.dualNumber_ringHom_ext
    · intro c
      rw [hF₂1, hF1]
    · rw [hF₂e, hFe]

  let Mx₁ : Matrix (Fin y.P.g) (Fin y.P.g) R' := fun i k => f (Mx (i.cast hgq) (k.cast hgq))
  have hov : ∀ (c : R') (k : Fin y.P.g), (spMap (epsScaleR c) ≫ (y.v k).left) ≫ y.P.A.hom = (epsR R').hom := by
    intro c k
    rw [Category.assoc, Over.w (y.v k), GlobalTheory.LieCombBaseChange.epsScale_over]
  let u : Fin y.P.g → Fin y.P.g → (epsR R' ⟶ y.P.A) := fun i k =>
    Over.homMk (spMap (epsScaleR (Mx₁ i k)) ≫ (y.v k).left) (hov _ k)
  let v₁' : Fin y.P.g → (epsR R' ⟶ y.P.A) := fun i => (List.ofFn (u i)).prod
  have hcomb : ∀ i, IsLieComb (Mx₁ i) y.v (v₁' i) := fun i => ⟨u i, fun k => rfl, rfl⟩
  have hover : ∀ i, (v₁' i).left ≫ φ = spMap F ≫ (v' (i.cast hgq)).left := by
    intro i
    rw [hF]
    refine (GlobalTheory.lieComb_baseChange R R' f P.A y.P.A φ hpb y.P.g (fun k => v (k.cast hgq)) (v' (i.cast hgq))
      (fun k => Mx (i.cast hgq) (k.cast hgq)) y.v (v₁' i) ?_ (isLieComb_comp_cast' hgq (hM _))).mpr (hcomb i)
    intro k
    have h0 := hv1 k
    rw [hF] at h0
    exact h0

  obtain ⟨e, he1, he2⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.grpPullback_iso hpb hpb₂
  have hv₁' : IsLieBasis v₁' := by
    have := he1
    apply ReciprocityTheory.ChartRestriction.G.Chart.isLieBasis_iso e
    have hb := isLieBasis_comp_cast (hgq.trans hgq₂.symm) y₂.basis
    have hfun : (fun i => v₁' i ≫ e.hom) = fun k => y₂.v (k.cast (hgq.trans hgq₂.symm)) := by
      funext i
      apply Over.OverMorphism.ext
      apply hpb₂.1.hom_ext
      · rw [Over.comp_left, Category.assoc, he2, hover, hv₂, hF₂]
        congr 3
      · rw [Over.w (v₁' i ≫ e.hom), Over.w (y₂.v _)]
    rw [hfun]
    exact hb

  have hfa : IsUnit (f a) := (isUnit_of_sec_eq_const_mul_nonvanishing P th th' a ha hth').map f
  let th₁' : y.P.L.Sec := ⟨fun i => constFn y.P.A.hom _ (f a) * y.th.f i, fun i j => by
    rw [map_mul, map_mul, y.th.compat i j, presheaf_map_constFn, presheaf_map_constFn]
    ring⟩
  have hcu : ∀ U, IsUnit (constFn y.P.A.hom U (f a)) := fun U => by
    unfold constFn
    exact (hfa.map _).map _
  have hnz : Out.nonzeroLocus th₁' = Out.nonzeroLocus y.th := by
    unfold Out.nonzeroLocus
    refine iSup_congr fun k => ?_
    show y.P.A.left.basicOpen (constFn y.P.A.hom _ (f a) * y.th.f k) = _
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (hcu _), inf_eq_right.mpr (Scheme.basicOpen_le _ _)]
  have hth₁' : ∀ s : Sp R', ∃ x : y.P.A.left, y.P.A.hom x = s ∧ x ∈ Out.nonzeroLocus th₁' := by
    rw [hnz]
    exact y.th_ne
  have hsq : φ ≫ P.A.hom = y.P.A.hom ≫ spMap f := hpb.1.w
  refine ⟨y.P, y.g_pos, y.rig, y.rig_gen, y.th, y.th_ne, y.v, y.basis, th₁', hth₁', v₁', hv₁', Mx₁, hy,
    ⟨φ, he, w, hgq, F, hpb, hwg, hrig, ?_, hF1, hFe, hover⟩, fun i => rfl, hcomb, ?_⟩
  · intro j i h
    rw [ha, map_mul, hth1 j i h]
    show _ = _ * resG _ _ (constFn y.P.A.hom _ (f a) * y.th.f i)
    rw [map_mul, appLE_constFn_theta_law f P.A.hom y.P.A.hom φ hsq, presheaf_map_constFn]
    ring
  · show ((Mx.map f).submatrix (finCongr hgq) (finCongr hgq)).det = _
    rw [Matrix.det_submatrix_equiv_self]
    exact (RingHom.map_det f Mx).symm
end GlobalTheory.KeyGalDesc
