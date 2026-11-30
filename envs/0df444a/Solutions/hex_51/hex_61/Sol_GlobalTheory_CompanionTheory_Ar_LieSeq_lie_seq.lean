-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieSeq.lie_seq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:56:42.945169+00:00
-- url     : https://prove2.me/submissions/769c6e41-4f66-4607-85a1-62fbaace84b7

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
import Theorems.hex_6d.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_lie_kernel
import Theorems.hex_be.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_lie_surjective
import Theorems.hex_6c.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_exists_charAct
import Theorems.hex_4c.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_tenMap_bijective
import Theorems.hex_ac.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_germ_coord
import Theorems.hex_86.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_pt_comp_diagMap
import Theorems.hex_85.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_tenMap_end
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_07.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_lieModel_pullback
import Theorems.hex_1d.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_smooth_q
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_act
import Theorems.hex_61.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_diff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_40.hex_50.Thm_GlobalTheory_T_exists_cocharacter_lie_model
import Theorems.hex_55.hex_c5.Thm_GlobalTheory_T_formal_germ_lie_basis
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X : Scheme.{0}) (t : SAB H X) (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X) (Q : AbQuot t x) (d d' : ℕ) (g : GermAt t x d) (gB : GermAt Q.tB (𝟙 (Sp k)) d'), ∃ (Λ : Type) (_ : AddCommGroup Λ) (_ : Module (𝓞 E) Λ) (_ : Module.Free ℤ Λ) (_ : Module.Finite ℤ Λ) (P : Matrix (Fin d') (Fin d) k) (j : TensorProduct ℤ k Λ →ₗ[k] (Fin d → k)), Q.IsDiff g gB P ∧ Function.Surjective P.mulVec ∧ Function.Injective j ∧ (∀ u, P.mulVec u = 0 ↔ u ∈ LinearMap.range j) ∧ (∀ a, P * rho g.B a = rho gB.B a * P) ∧ ∀ a v, j (LinearMap.baseChange k ((LinearMap.lsmul (𝓞 E) Λ a).restrictScalars ℤ) v) = (rho g.B a).mulVec (j v) := by
  intro E _ _ _ H _ hstar X t k _ _ p _ _ x Q d d' g gB
  haveI := Q.q_hom
  haveI := Q.i_hom
  let Gk := (Over.pullback x).obj t.G
  let actk : 𝓞 E → (Gk ⟶ Gk) := fun a => (Over.pullback x).map (t.act.act a)
  obtain ⟨LG, _, _, ⟨Mk⟩⟩ := lieModel_exists (Sp k) Gk k (𝟙 _)
  obtain ⟨LB, _, _, ⟨MB⟩⟩ := lieModel_exists (Sp k) Q.tB.G k (𝟙 _)
  obtain ⟨MT, hMT⟩ := GlobalTheory.T.exists_cocharacter_lie_model (Sp k) Q.Ch k (𝟙 _)
  have hgp : IsGrpPullback Gk t.G x (pullback.fst t.G.hom x) := isGrpPullback_pullback t.G x
  obtain ⟨M, hM⟩ : ∃ M : LieModel t.G x LG, ∀ e, (Mk.pt e).left ≫ pullback.fst t.G.hom x = (M.pt e).left := by
    have := (LiePull.lieModel_pullback X (Sp k) t.G Gk x _ hgp k (𝟙 _) LG).2 Mk
    rwa [Category.id_comp] at this
  obtain ⟨rG, hrG, -⟩ := lieModel_exists_unique_act X t.G k x LG M (𝓞 E) t.act.act t.act.hom t.act.one t.act.mul
    t.act.add
  obtain ⟨rB, hrB, -⟩ := lieModel_exists_unique_act (Sp k) Q.tB.G k (𝟙 _) LB MB (𝓞 E) Q.tB.act.act Q.tB.act.hom
    Q.tB.act.one Q.tB.act.mul Q.tB.act.add
  have hleft : ∀ a, (actk a).left ≫ pullback.fst t.G.hom x = pullback.fst t.G.hom x ≫ (t.act.act a).left :=
    fun a => pullback.lift_fst _ _ _
  have hMk : ∀ a e, Mk.pt (rG a e) = Mk.pt e ≫ actk a := by
    intro a e
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [hM, Over.comp_left, Category.assoc, hleft, ← Category.assoc, hM, hrG a e]
      rfl
    · exact (Over.w (Mk.pt (rG a e))).trans (Over.w (Mk.pt e ≫ actk a)).symm
  obtain ⟨dq, hdq, -⟩ := lieModel_exists_unique_diff (Sp k) Gk Q.tB.G k (𝟙 _) LG LB Mk MB Q.q
  obtain ⟨di, hdi, -⟩ := lieModel_exists_unique_diff (Sp k) (splitTorus (Sp k) Q.Ch) Gk k (𝟙 _) _ LG MT Mk Q.i
  obtain ⟨hinj, hex⟩ := lie_kernel Q.i Q.q Q.isKernel MT Mk MB di dq hdi hdq
  have hsurj := lie_surjective Q.q (smooth_q Q) Mk MB dq hdq
  have hequiv : ∀ a e, dq (rG a e) = rB a (dq e) := by
    intro a e
    apply MB.inj
    rw [hdq, hMk, Category.assoc, Q.act_q, ← Category.assoc, ← hdq]
    exact (hrB a (dq e)).symm
  obtain ⟨h, hh⟩ := exists_charAct Q.i Q.q Q.isKernel actk Q.tB.act.act
    (fun a => by haveI := t.act.hom a; infer_instance) Q.tB.act.hom
    (by simp only [actk, t.act.one]; exact (Over.pullback x).map_id _)
    (fun a b => by simp only [actk, t.act.mul]; exact (Over.pullback x).map_comp _ _)
    (fun a b => by simp only [actk, t.act.add]; exact Functor.map_mul (Over.pullback x) _ _)
    Q.act_q
  have hT : ∀ a δ, di (δ.comp (h a : Q.Ch →+ Q.Ch)) = rG a (di δ) := by
    intro a δ
    apply Mk.inj
    rw [hdi, hMk, hdi, show MT.pt (δ.comp (h a : Q.Ch →+ Q.Ch)) = _ from pt_comp_diagMap MT hMT δ (h a),
      Category.assoc, Category.assoc, hh]
  obtain ⟨eG, hcG, hrhoG⟩ := GlobalTheory.T.formal_germ_lie_basis E H hstar X t k x d g LG M
  obtain ⟨eB, hcB, hrhoB⟩ := GlobalTheory.T.formal_germ_lie_basis E H hstar (Sp k) Q.tB k (𝟙 _) d' gB LB MB
  let f : (Fin d → k) →ₗ[k] (Fin d' → k) := eB.toLinearMap ∘ₗ dq ∘ₗ eG.symm.toLinearMap
  let P : Matrix (Fin d') (Fin d) k := LinearMap.toMatrix' f
  have hP : ∀ u, P.mulVec u = f u := fun u => LinearMap.toMatrix'_mulVec f u
  let j : TensorProduct ℤ k (abelian₂ Q.Ch) →ₗ[k] (Fin d → k) := eG.toLinearMap ∘ₗ di ∘ₗ tenMap k
  letI modL : Module (𝓞 E) (abelian₂ Q.Ch) := Module.compHom _ (lamEnd h)
  refine ⟨abelian₂ Q.Ch, inferInstance, modL, inferInstance, inferInstance, P, j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l v hv1 hv2
    have hv : v = (Mk.pt (eG.symm (Pi.single l 1))).left := by
      apply pullback.hom_ext
      · rw [hM, germ_coord g M eG hcG l]
        exact hv1
      · exact hv2.trans (Over.w (Mk.pt (eG.symm (Pi.single l 1)))).symm
    have e1 : v ≫ Q.q.left = (MB.pt (dq (eG.symm (Pi.single l 1)))).left := by
      rw [hdq, hv]; rfl
    rw [e1]
    have e2 : (fun i => P i l) = eB (dq (eG.symm (Pi.single l 1))) := by
      funext i
      have := congrFun (hP (Pi.single l 1)) i
      rw [Matrix.mulVec_single_one] at this
      exact this
    rw [e2]
    exact hcB _
  · intro w
    obtain ⟨u, hu⟩ := hsurj (eB.symm w)
    exact ⟨eG u, by rw [hP]; simp [f, hu]⟩
  · exact eG.injective.comp (hinj.comp (tenMap_bijective k).1)
  · intro u
    rw [hP]
    constructor
    · intro hu
      have h0 : dq (eG.symm u) = 0 := eB.map_eq_zero_iff.1 hu
      obtain ⟨δ, hδ⟩ := (hex _).1 h0
      obtain ⟨z, rfl⟩ := (tenMap_bijective k).2 δ
      exact ⟨z, by simp [j, hδ]⟩
    · rintro ⟨z, rfl⟩
      have : dq (di (tenMap k z)) = 0 := (hex _).2 ⟨_, rfl⟩
      simp [f, j, this]
  · intro a
    have key : ∀ u, (P * rho g.B a).mulVec u = (rho gB.B a * P).mulVec u := by
      intro u
      obtain ⟨w, rfl⟩ := eG.surjective u
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hP, ← hrhoG rG hrG a w]
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      rw [hequiv, hrhoB rB hrB]
    exact Matrix.toLin'.injective (LinearMap.ext fun u => by simpa [Matrix.toLin'_apply] using key u)
  · intro a v
    have e : (LinearMap.lsmul (𝓞 E) (abelian₂ Q.Ch) a).restrictScalars ℤ = lamEnd h a := rfl
    rw [e]
    simp only [j, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [tenMap_end, hT, hrhoG rG hrG]
end GlobalTheory.CompanionTheory.Ar.LieSeq
