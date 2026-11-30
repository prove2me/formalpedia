-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.exists_localData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:54:47.151645+00:00
-- url     : https://prove2.me/submissions/4c1496ae-6176-457d-ba57-5981f437081c

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_d4.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointVectors
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_bc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStableEigenTangentsStatement
import Definitions.hex_6e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffRatioRegularStatement
import Definitions.hex_17.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullbackStatement
import Definitions.hex_9a.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFramesInvertibleChangeStatement
import Definitions.hex_87.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorsSpreadFromStalkStatement
import Definitions.hex_36.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenAtComponentStalkStatement
import Definitions.hex_66.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointMultiplicityCompatStatement
import Definitions.hex_07.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalPointSpecializesComponentStatement
import Definitions.hex_8d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionExteriorValueStatement
import Definitions.hex_e1.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatModelTorusRing
import Theorems.hex_c8.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_dualMap_eq
import Theorems.hex_54.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_exists_frame_ring
import Theorems.hex_c8.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_FrameEig_isComb_iff
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
import Theorems.hex_63.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spMap_dual_comp
import Theorems.hex_c3.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_isComb_iff
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_f7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_zPt_fst
import Theorems.hex_50.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_zPt_snd
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d6.hex_ed.Thm_GlobalTheory_T_eigen_frames_invertible_change
import Theorems.hex_9c.hex_03.Thm_GlobalTheory_T_exists_stable_eigen_tangents
import Theorems.hex_48.hex_83.Thm_GlobalTheory_T_exterior_coeff_ratio_regular
import Theorems.hex_52.hex_a1.Thm_GlobalTheory_T_local_point_specializes_component
import Theorems.hex_5d.hex_74.Thm_GlobalTheory_T_stable_eigen_at_component_stalk
import Theorems.hex_ca.hex_5e.Thm_GlobalTheory_T_stable_eigen_tangents_pullback
import Theorems.hex_bd.hex_6f.Thm_GlobalTheory_T_tangent_vectors_spread_from_stalk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.Ar.LocFn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (U : Set (Xo.XF c)) (τ : E →+* ℂ) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (Z : CptOver Y U) (a : ⋀[Z.Ω]^D.p Z.V) (b : ⋀[Z.Ω]^D.q Z.V) (S : Type) [CommRing S] [Algebra c.F S] (z : Formalism.L2.Pj.FrPt Xo c S) (q : Ideal S) [q.IsPrime] (hp : D.mult τ = D.p) (hq : D.mult (ComplexEmbedding.conjugate τ) = D.q), IsLineGenOn (Z.eig τ) (Z.eig (ComplexEmbedding.conjugate τ)) D.p D.q a b Z.genFib → centre (spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z) ∈ U → ∃ (R : Type) (_ : CommRing R) (x : Sp R ⟶ Y.X) (_ : IsOpenImmersion x) (θ : R →+* (Localization.AtPrime q)) (φ₂ : R →+* Z.Ω) (e₁ : Fin D.p → (epsAt x ⟶ Y.t.G)) (e₂ : Fin D.q → (epsAt x ⟶ Y.t.G)) (f : R) (b₁ : Fin D.p → Z.V) (b₂ : Fin D.q → Z.V) (α κ : Z.Ω) (C₁ : Matrix (Fin D.p) (Fin D.p) (Localization.AtPrime q)) (C₂ : Matrix (Fin D.q) (Fin D.q) (Localization.AtPrime q)), spMap θ ≫ x = spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z ≫ Y.j ∧ spMap φ₂ ≫ x = Z.ξ₀ ≫ Y.j ∧ a = α • exteriorPower.ιMulti Z.Ω D.p b₁ ∧ b = κ • exteriorPower.ιMulti Z.Ω D.q b₂ ∧ φ₂ f = α / κ ∧ (∀ i, GlobalTheory.CompanionTheory.Ar.IsTanAt Y.t.G x (e₁ i)) ∧ (∀ i, GlobalTheory.CompanionTheory.Ar.IsTanAt Y.t.G x (e₂ i)) ∧ (∀ i, (Z.M.pt (b₁ i)).left = spMap (GlobalTheory.CompanionTheory.Ar.dualMap φ₂) ≫ (e₁ i).left) ∧ (∀ i, (Z.M.pt (b₂ i)).left = spMap (GlobalTheory.CompanionTheory.Ar.dualMap φ₂) ≫ (e₂ i).left) ∧ IsUnit C₁.det ∧ IsUnit C₂.det ∧ (∀ i, ∃ V : Sp (DualNumber (Localization.AtPrime q)) ⟶ Xo.univ.t.G.left, Tied Y (spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z) V (spMap (Formalism.L2.Pj.dualMap θ) ≫ (e₁ i).left) ∧ Formalism.L2.Pj.IsCombAt (spMap (algebraMap S (Localization.AtPrime q)) ≫ z.x) (fun k => spMap (Formalism.L2.Pj.dualMap (algebraMap S (Localization.AtPrime q))) ≫ z.u τ (k.cast hp.symm)) (C₁ i) V) ∧ (∀ i, ∃ V : Sp (DualNumber (Localization.AtPrime q)) ⟶ Xo.univ.t.G.left, Tied Y (spMap (algebraMap S (Localization.AtPrime q)) ≫ zPt z) V (spMap (Formalism.L2.Pj.dualMap θ) ≫ (e₂ i).left) ∧ Formalism.L2.Pj.IsCombAt (spMap (algebraMap S (Localization.AtPrime q)) ≫ z.x) (fun k => spMap (Formalism.L2.Pj.dualMap (algebraMap S (Localization.AtPrime q))) ≫ z.u (ComplexEmbedding.conjugate τ) (k.cast hq.symm)) (C₂ i) V) := by
  intro E _ _ _ H D l Xo c U τ O _ β Y Z a b S _ _ z q _ hp hq hgen hcen
  classical
  let T := Localization.AtPrime q
  let y : Sp T ⟶ Xo.XF c := spMap (algebraMap S T) ≫ zPt z
  let c₀ : c.F →+* T := (algebraMap S T).comp (algebraMap c.F S)
  have hy2 : y ≫ pullback.snd _ _ = spMap c₀ := by
    simp only [y, c₀, Category.assoc, zPt_snd, spMap, ← Spec.map_comp]
    rfl
  have hy1 : under y = spMap (algebraMap S T) ≫ z.x := by
    simp only [y, under, Category.assoc, zPt_fst]
  obtain ⟨h, κ, hκ₁, hκ₂⟩ := GlobalTheory.T.local_point_specializes_component E H D l Xo c U O β Y Z T y c₀ hy2 hcen
  let P : Cpt (Z.ξ₀ ≫ Y.j) := ⟨centre (y ≫ Y.j), h⟩
  let x₀ := Y.X.fromSpecStalk P.1
  let θs : Y.X.presheaf.stalk P.1 →+* T := (Scheme.stalkClosedPointTo (y ≫ Y.j)).hom
  have hθs : spMap θs ≫ x₀ = y ≫ Y.j := Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
  have hκ₂' : θs.comp κ = c₀ := hκ₂
  obtain ⟨r₁, e₁, he₁⟩ := GlobalTheory.T.exists_stable_eigen_tangents E H l c Y.X Y.t (Y.X.presheaf.stalk P.1) x₀ κ τ
  obtain ⟨r₂, e₂, he₂⟩ := GlobalTheory.T.exists_stable_eigen_tangents E H l c Y.X Y.t (Y.X.presheaf.stalk P.1) x₀ κ (ComplexEmbedding.conjugate τ)
  obtain ⟨V₁, hV₁, hVf₁⟩ := GlobalTheory.T.stable_eigen_tangents_pullback E H D l Xo c O β Y T y _ x₀ κ θs τ r₁ e₁ hθs he₁
  obtain ⟨V₂, hV₂, hVf₂⟩ := GlobalTheory.T.stable_eigen_tangents_pullback E H D l Xo c O β Y T y _ x₀ κ θs _ r₂ e₂ hθs he₂
  rw [hκ₂'] at hVf₁ hVf₂
  obtain ⟨u₁, hu₁, huf₁⟩ := exists_frame_ring z (algebraMap S T) (under y) hy1 τ D.p hp
  obtain ⟨u₂, hu₂, huf₂⟩ := exists_frame_ring z (algebraMap S T) (under y) hy1 (ComplexEmbedding.conjugate τ) D.q hq
  obtain ⟨hr₁, M₁, hM₁, M₁', hl₁, -⟩ := GlobalTheory.T.eigen_frames_invertible_change Xo.X T Xo.univ.t.G (under y) _ Xo.univ.t.act _ _ _ u₁ V₁ huf₁ hVf₁
  obtain ⟨hr₂, M₂, hM₂, M₂', hl₂, -⟩ := GlobalTheory.T.eigen_frames_invertible_change Xo.X T Xo.univ.t.G (under y) _ Xo.univ.t.act _ _ _ u₂ V₂ huf₂ hVf₂
  subst hr₁ hr₂
  obtain ⟨b₁, hbE₁, hbF₁⟩ := GlobalTheory.T.stable_eigen_at_component_stalk E H D l Xo c U O β Y Z P κ τ _ e₁ hκ₁ he₁
  obtain ⟨b₂, hbE₂, hbF₂⟩ := GlobalTheory.T.stable_eigen_at_component_stalk E H D l Xo c U O β Y Z P κ _ _ e₂ hκ₁ he₂
  have hP : P ∈ Z.genFib := by
    have key : ∀ t : Sp T, (y ≫ Y.j) t = pullback.fst Y.s (spMap β) (Y.jQ (y t)) := fun t => by
      simp only [Model.j, Scheme.Hom.comp_apply]
    exact ⟨Y.jQ (y (IsLocalRing.closedPoint T)), (key _).symm⟩
  obtain ⟨α, κ', ha, hb, s, hs⟩ := GlobalTheory.T.exterior_coeff_ratio_regular Y.X Z.Ω _ Z.V _ _ _ _ a b P b₁ b₂ (hgen.2.2 P hP) hbF₁ hbF₂
  haveI := Y.t.semi.smooth
  obtain ⟨R, _, x, _, θA, e', f', -, hθA, hf', ht, hleft⟩ := GlobalTheory.T.tangent_vectors_spread_from_stalk Y.X Y.t.G P.1 (Fin D.p ⊕ Fin D.q)
    (Sum.elim e₁ e₂) s (by rintro (i | i); exacts [(hbE₁ i).1, (hbE₂ i).1])
  have hcomp : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C),
      spMap (g.comp f) = spMap g ≫ spMap f := fun f g => by
    simp only [spMap, ← Spec.map_comp]; rfl
  have hθ : spMap (θs.comp θA) ≫ x = spMap (algebraMap S T) ≫ zPt z ≫ Y.j := by
    rw [hcomp, Category.assoc, hθA]
    exact hθs.trans (Category.assoc _ _ _)
  have hcε : ∀ i : Fin D.p ⊕ Fin D.q, spMap (Formalism.L2.Pj.dualMap θs) ≫ (Sum.elim e₁ e₂ i).left =
      spMap (Formalism.L2.Pj.dualMap (θs.comp θA)) ≫ (e' i).left := fun i => by
    rw [hleft i, ← dualMap_eq, ← dualMap_eq, ← Category.assoc, LieVB.spMap_dual_comp]
  have hcγ : ∀ i : Fin D.p ⊕ Fin D.q, (genMap (Z.ξ₀ ≫ Y.j) P).comp θA = (genMap (Z.ξ₀ ≫ Y.j) P).comp θA ∧
      spMap (GlobalTheory.CompanionTheory.Ar.dualMap (genMap (Z.ξ₀ ≫ Y.j) P)) ≫ (Sum.elim e₁ e₂ i).left =
      spMap (GlobalTheory.CompanionTheory.Ar.dualMap ((genMap (Z.ξ₀ ≫ Y.j) P).comp θA)) ≫ (e' i).left := fun i => ⟨rfl, by
    rw [hleft i, ← Category.assoc, LieVB.spMap_dual_comp]⟩
  refine ⟨R, inferInstance, x, inferInstance, θs.comp θA, (genMap (Z.ξ₀ ≫ Y.j) P).comp θA, fun i => e' (Sum.inl i),
    fun j => e' (Sum.inr j), f', b₁, b₂, α, κ', M₁, M₂, hθ, ?_, ha, hb, ?_, fun i => ht _, fun j => ht _, ?_, ?_,
    Matrix.isUnit_det_of_right_inverse hl₁, Matrix.isUnit_det_of_right_inverse hl₂, ?_, ?_⟩
  · rw [hcomp, Category.assoc, hθA]
    exact LieTangent.spec_genMap _ P
  · change genMap (Z.ξ₀ ≫ Y.j) P (θA f') = α / κ'
    rw [hf']; exact hs
  · intro i
    rw [(hbE₁ i).2]
    exact (hcγ (Sum.inl i)).2
  · intro i
    rw [(hbE₂ i).2]
    exact (hcγ (Sum.inr i)).2
  · intro i
    refine ⟨(V₁ i).left, ?_, ?_⟩
    · have := hV₁ i
      rw [show spMap (Formalism.L2.Pj.dualMap θs) ≫ (e₁ i).left = _ from hcε (Sum.inl i)] at this
      exact this
    · rw [← hy1]
      have := (FrameEig.isComb_iff (M₁ i) u₁ (V₁ i)).1 (hM₁ i)
      simpa only [hu₁] using this
  · intro i
    refine ⟨(V₂ i).left, ?_, ?_⟩
    · have := hV₂ i
      rw [show spMap (Formalism.L2.Pj.dualMap θs) ≫ (e₂ i).left = _ from hcε (Sum.inr i)] at this
      exact this
    · rw [← hy1]
      have := (FrameEig.isComb_iff (M₂ i) u₂ (V₂ i)).1 (hM₂ i)
      simpa only [hu₂] using this
end GlobalTheory.CompanionTheory.Ar.LocFn
