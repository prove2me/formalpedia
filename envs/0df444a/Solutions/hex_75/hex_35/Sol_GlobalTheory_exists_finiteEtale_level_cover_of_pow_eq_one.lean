-- Prove2me | solution 1 for GlobalTheory.exists_finiteEtale_level_cover_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:45:09.149198+00:00
-- url     : https://prove2.me/submissions/0a73a511-6392-45fe-bbd3-47f2c23b01ba

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Theorems.hex_b9.hex_44.Thm_GlobalTheory_LevelCover_exists_rep
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_LevelCover_exists_spec
import Theorems.hex_a2.hex_8a.Thm_GlobalTheory_LevelCover_good_push_iff
import Theorems.hex_8a.hex_59.Thm_GlobalTheory_LevelCover_unitS_comp
import Theorems.hex_0b.hex_1c.Thm_GlobalTheory_LevelCover_unitS_spMap
import Theorems.hex_ea.hex_be.Thm_GlobalTheory_LevelCover_existsUnique_comb
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_LevelCover_lbIso_cancel
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_b2.hex_b8.Thm_GlobalTheory_SymBaseChange_exists_endo
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory
open LevelCover
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (o : Type) [CommRing o] (g N' : ℕ) (J : Type) (b : TBase o (N' ^ 2)) (R : Type) [CommRing R] [IsNoetherianRing R] (β : o →+* R) (P : Out.PolAV (Sp R)) (act : J → (P.A ⟶ P.A)) (Q : Fin (2 * g) → (Out.baseOver (Sp R) ⟶ P.A)), 0 < N' → β b.ζ ^ (N' ^ 2) = 1 → (P.g = g ∧ (∀ i, IsMonHom (act i)) ∧ (∀ i, Q i ^ N' = 1) ∧ (∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ Sp R) (y : Over.mk x ⟶ P.A), y ^ N' = 1 → ∃! c : Ix g N', Out.linComb (fun i => (Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver (Sp R)) ≫ Q i) (fun i => (c i).val) = y)) → ∃ (R₁ : Type) (_ : CommRing R₁) (_ : Algebra R R₁) (t₁ : TObj g (N' ^ 2) J b (spMap (algebraMap R R₁) ≫ spMap β)) (ψ₁ : t₁.A.left ⟶ P.A.left), Module.Finite R R₁ ∧ Algebra.Etale R R₁ ∧ (IsGrpPullback t₁.A P.A (spMap (algebraMap R R₁)) ψ₁ ∧ LBIso t₁.L (P.L.pull ψ₁) ∧ (∀ i, (t₁.act i).left ≫ ψ₁ = ψ₁ ≫ (act i).left) ∧ ∀ i, (t₁.pt i ^ N').left ≫ ψ₁ = (spMap (algebraMap R R₁)) ≫ (Q i).left) ∧ ∀ (R' : Type) [CommRing R'] (y : R →+* R') (t' : TObj g (N' ^ 2) J b (spMap y ≫ spMap β)) (ψ : t'.A.left ⟶ P.A.left), (IsGrpPullback t'.A P.A (spMap y) ψ ∧ LBIso t'.L (P.L.pull ψ) ∧ (∀ i, (t'.act i).left ≫ ψ = ψ ≫ (act i).left) ∧ ∀ i, (t'.pt i ^ N').left ≫ ψ = (spMap y) ≫ (Q i).left) → ∃! y₁ : R₁ →+* R', y₁.comp (algebraMap R R₁) = y ∧ (∀ i, (t'.pt i).left ≫ ψ = spMap y₁ ≫ (t₁.pt i).left ≫ ψ₁) ∧ TMap t' t₁ (spMap y₁) := by
  intro hL _ o _ g N' J b R _ _ β P act Q hN hζ ⟨hg, hact, hQ, _⟩
  have hu : IsUnit ((N' ^ 2 : ℕ) : Γ(Sp R, ⊤)) := by
    simpa using (b.unit.map β).map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  have hc : unitS (spMap β) b.ζ ^ (N' ^ 2) = 1 := by
    have : Units.map β.toMonoidHom b.ζ ^ (N' ^ 2) = 1 := Units.ext hζ
    rw [unitS_spMap, unitOn, ← map_pow, this, map_one]
  obtain ⟨Z, p, zf, ze, good, rep⟩ := exists_rep hL P g N' (unitS (spMap β) b.ζ) Q hN hu hc hQ
  obtain ⟨R₁, _, _, e, fin, et, he⟩ := exists_spec Z
  have : IsNoetherianRing R₁ := IsNoetherianRing.of_finite R R₁
  obtain ⟨P₁, ψ₁, hψ, hg₁, hm, w, hw⟩ := hL.polBaseChange _ _ (spMap (algebraMap R R₁)) P
  have hp : IsGrpPullback P₁.A P.A (spMap (algebraMap R R₁)) ψ₁ := ⟨hψ, fun T x y x₀ y₀ hx hy => by
    rw [(Over.OverMorphism.ext hx : x₀ = Out.toBase hψ.w x), (Over.OverMorphism.ext hy : y₀ = Out.toBase hψ.w y),
      ← hm]
    rfl⟩
  have hb : LBIso P₁.L (P.L.pull ψ₁) := LBIso.symm ⟨w, hw⟩
  let pt : Fin (2 * g) → (Out.baseOver (Sp R₁) ⟶ P₁.A) := fun i =>
    Over.homMk (hψ.lift (e.hom ≫ (p i).left) (𝟙 _) (by rw [Category.assoc, Over.w, he, Category.id_comp]))
      (hψ.lift_snd _ _ _)
  have hpt : ∀ i, (pt i).left ≫ ψ₁ = e.hom ≫ (p i).left := fun i => hψ.lift_fst _ _ _
  let h₁ : Over.mk ((Out.baseOver (Sp R₁)).hom ≫ spMap (algebraMap R R₁)) ⟶ Z :=
    Over.homMk e.hom (he.trans (Category.id_comp _).symm)
  have g₁ := good _ h₁
  rw [show (fun i => h₁ ≫ p i) = fun i => pushPt hp.1.w (pt i) from
    funext fun i => Over.OverMorphism.ext (hpt i).symm, good_push_iff P g N' _ Q hp P₁.isLB hb,
    ← unitS_comp] at g₁
  obtain ⟨tor, lab, pair⟩ := g₁
  choose act₁ hom₁ ha₁ using fun j => @SymBaseChange.exists_endo _ _ _ _ _ _ _ _ hp (act j) (hact j)
  have ha : ∀ j, (act₁ j).left ≫ ψ₁ = ψ₁ ≫ (act j).left := fun j => by
    have := congrArg (·.left) (ha₁ j (𝟙 _))
    simpa [pushPt] using this
  let t₁ : TObj g (N' ^ 2) J b (spMap (algebraMap R R₁) ≫ spMap β) :=
    { A := P₁.A, ab := P₁.isAb, dim := by rw [← hg, ← hg₁]; exact P₁.smoothDim
      L := P₁.L, isLB := P₁.isLB, rigid := P₁.rigid, sym := P₁.sym, ample := P₁.ample, ktriv := P₁.ktriv
      pt := pt, torsion := tor
      bij := existsUnique_comb hL (pow_pos hN 2).ne' b _ P₁ (hg₁.trans hg) pt tor pair
      pairing := pair, act := act₁, hom := hom₁ }
  refine ⟨R₁, inferInstance, inferInstance, t₁, ψ₁, fin, et, ⟨hp, hb, ha, lab⟩,
    fun R' _ y t' ψ ⟨hp', hb', ha', lab'⟩ => ?_⟩
  obtain ⟨h, hh, hu⟩ := rep _ _ ((good_push_iff P g N' (unitS (spMap β) b.ζ) Q hp' t'.isLB hb' t'.pt).2
    ⟨t'.torsion, lab', fun i j => by rw [← unitS_comp]; exact t'.pairing i j⟩)
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : R₁ →+* R', spMap y₁ = h.left ≫ e.inv :=
    ⟨(Spec.preimage (h.left ≫ e.inv)).hom, Spec.map_preimage _⟩
  have sc : ∀ z : R₁ →+* R', spMap (z.comp (algebraMap R R₁)) = spMap z ≫ spMap (algebraMap R R₁) := fun z =>
    Spec.map_comp (CommRingCat.ofHom (algebraMap R R₁)) (CommRingCat.ofHom z)
  have inj : ∀ {A : Type} [CommRing A] {z z' : A →+* R'}, spMap z = spMap z' → z = z' := fun e =>
    congrArg (·.hom) (Spec.map_injective e)
  have base : spMap y₁ ≫ spMap (algebraMap R R₁) = spMap y := by
    rw [hy₁, ← he, Category.assoc, e.inv_hom_id_assoc, Over.w h]
    exact Category.id_comp _
  have pts : ∀ i, (t'.pt i).left ≫ ψ = spMap y₁ ≫ (pt i).left ≫ ψ₁ := fun i => by
    rw [hpt, hy₁, Category.assoc, e.inv_hom_id_assoc]
    exact (congrArg (·.left) (hh i)).symm
  let φ : t'.A.left ⟶ P₁.A.left := hψ.lift ψ (t'.A.hom ≫ spMap y₁) (by rw [hp'.1.w, Category.assoc, base])
  have φ₁ : φ ≫ ψ₁ = ψ := hψ.lift_fst _ _ _
  have φ₂ : φ ≫ P₁.A.hom = t'.A.hom ≫ spMap y₁ := hψ.lift_snd _ _ _
  refine ⟨y₁, ⟨inj ((sc _).trans base), pts, φ, hp.cancel (hp'.congr base.symm φ₁.symm) φ₂,
    lbIso_cancel P.isLB P₁.isLB t'.isLB φ₁ hb hb', fun i => hψ.hom_ext ?_ ?_, fun j => hψ.hom_ext ?_ ?_⟩,
    fun y₂ ⟨b₂, p₂, _⟩ => inj ?_⟩
  · rw [Category.assoc, φ₁, pts, Category.assoc]
  · show (_ ≫ φ) ≫ _ = (_ ≫ (pt i).left) ≫ _
    rw [Category.assoc, φ₂, ← Category.assoc, Over.w, Category.assoc, Over.w]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · show (_ ≫ φ) ≫ _ = (φ ≫ (act₁ j).left) ≫ _
    rw [Category.assoc, φ₁, ha', Category.assoc, ha, ← Category.assoc, φ₁]
  · show (_ ≫ φ) ≫ _ = (φ ≫ (act₁ j).left) ≫ _
    rw [Category.assoc, φ₂, ← Category.assoc, Over.w, Category.assoc, Over.w, φ₂]
  · let h₂ : Over.mk ((Out.baseOver (Sp R')).hom ≫ spMap y) ⟶ Z := Over.homMk (spMap y₂ ≫ e.hom) (by
      show (_ ≫ _) ≫ _ = 𝟙 _ ≫ _
      rw [Category.assoc, he, ← sc, b₂, Category.id_comp])
    have : h₂ = h := hu h₂ fun i => Over.OverMorphism.ext (by
      show (spMap y₂ ≫ e.hom) ≫ _ = (t'.pt i).left ≫ ψ
      rw [p₂, Category.assoc, ← hpt])
    rw [hy₁, ← this]
    show _ = (spMap y₂ ≫ e.hom) ≫ e.inv
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
end GlobalTheory
