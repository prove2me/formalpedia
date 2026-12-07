-- Prove2me | solution 2 for GlobalTheory.ThetaExtend.exists_tObj_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:52:56.871159+00:00
-- url     : https://prove2.me/submissions/10f46b1f-952b-4995-bfad-04a33b774138

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_7b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticTorsionSystemIsGeometricBasis
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_8a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeHomExtendsDedekindOfIsGrpPullbackAl
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Theorems.hex_89.hex_a3.Thm_GlobalTheory_ThetaExtend_bij_of_pairing
import Theorems.hex_d8.hex_3c.Thm_GlobalTheory_ThetaExtend_dim_of_generic
import Theorems.hex_0c.hex_98.Thm_GlobalTheory_ThetaExtend_exists_pol
import Theorems.hex_74.hex_29.Thm_GlobalTheory_ThetaExtend_weilIs_of_generic
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_abelianScheme_hom_extends_dedekind_of_isGrpPullback
import Theorems.hex_40.hex_f2.Thm_GlobalTheory_existsUnique_hom_extension_semiAbelian
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.ThetaObjPull
namespace GlobalTheory.ThetaExtend
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (g k : ℕ) (J La : Type) [AddCommGroup La] (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] La) (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La) (o B : Type) [CommRing o] [CommRing B] (b : TBase o k) (ζ : B) (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (β : o →+* V) (s₁ : Sp V ⟶ Sp B) (s' : Sp K ⟶ Sp o) (s₁' : Sp K ⟶ Sp B) (c : SiegPre g k ζ s₁) (c' : SiegPre g k ζ s₁') (t' : TObj g k J b s'), s' = spMap (algebraMap V K) ≫ spMap β → c.Principal → SiegPB c' c (spMap (algebraMap V K)) → TSieg bas bas' t' c' → ∃ t : TObj g k J b (spMap β), TMap t' t (spMap (algebraMap V K)) := by
  intro hL _ g k J La _ bas bas' o B _ _ b ζ V K _ _ _ _ _ _ β s₁ s' s₁' c c' t' hs ⟨ha, hk⟩ ⟨φ, φ₂, gp₀, sq, iP, hlev⟩
    ⟨e, he, iS, hpt⟩
  subst hs
  have := t'.ab.comm
  have hinv : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  have gp : IsGrpPullback t'.A c.A (spMap (algebraMap V K)) (e.inv.left ≫ φ) :=
    ((isGrpPullback_of_iso e.symm).comp gp₀).congr (Category.id_comp _) rfl
  have hΛ : (abelian₂ t'.A t'.L).IsLB := LB.isLB_linComb t'.isLB _ _
  obtain ⟨L, h, hr, hsym, hamp, hK, iL⟩ := exists_pol hL c.ab t'.pol gp c.isLB (fun T x y => by
    have a₁ := (cls_eq_iff c'.isLB (pull_isLB c.isLB _)).2 iP
    have a₂ := (cls_eq_iff c'.isLB (pull_isLB hΛ _)).2 iS
    have a₃ : cls _ hΛ = lam (cls t'.L t'.isLB) (fst _ _) (snd _ _) := cls_cube_two t'.isLB _ _ hΛ
    rw [cls_pull hΛ, a₁, cls_pull c.isLB, a₃, pull_lam] at a₂
    let x' : T ⟶ t'.A := x
    let y' : T ⟶ t'.A := y
    have a₄ := congrArg (pull (lift (x' ≫ e.inv) (y' ≫ e.inv)).left) a₂
    rw [pull_lam, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc, Category.assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.comp_id, ← pull_comp] at a₄
    refine Eq.trans ?_ a₄
    congr 2
    apply pullback.hom_ext
    · refine (congrArg (fun q => q.left) (lift_fst (pushHom gp T x') (pushHom gp T y'))).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.1).trans ?_)
      rw [← Category.assoc, ← Over.comp_left, lift_fst, Over.comp_left, Category.assoc]
      rfl
    · refine (congrArg (fun q => q.left) (lift_snd (pushHom gp T x') (pushHom gp T y'))).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.2).trans ?_)
      rw [← Category.assoc, ← Over.comp_left, lift_snd, Over.comp_left, Category.assoc]
      rfl) ha hk
  have hdim := dim_of_generic c.ab gp.1 t'.dim (eSec t'.A (IsLocalRing.closedPoint K))
  choose act hact hact' _ using fun j => abelianScheme_hom_extends_dedekind_of_isGrpPullback
    existsUnique_hom_extension_semiAbelian V K c.A c.A t'.A t'.A _ _ c.ab c.ab gp gp (t'.act j) (t'.hom j)
  let P : Out.PolAV (Sp V) :=
    { A := c.A, isAb := c.ab, g := g, smoothDim := hdim, L := L, isLB := h, rigid := hr, sym := hsym, ample := hamp,
      ktriv := hK }
  let pt : Fin (2 * g) → (Out.baseOver (Sp V) ⟶ c.A) := fun i => c.lev (bas'.symm (bas (Pi.single i 1)))
  have tors : ∀ i, pt i ^ k = 1 := fun i => c.lev_tors _
  have hp : ∀ i, (t'.pt i).left ≫ e.inv.left ≫ φ = spMap (algebraMap V K) ≫ (pt i).left := fun i => by
    rw [← hpt i, ← Category.assoc, ← Over.comp_left, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hlev _
  have pair : ∀ i j, Out.WeilIs c.A L k (pt i) (pt j) (unitS (spMap β) b.ζ ^ Out.stdSymp g i j) := fun i j => by
    refine weilIs_of_generic hL P t'.pol gp iL (tors i) (tors j) (hp i) (hp j) _ ?_
    have u : Units.map (spMap (algebraMap V K)).appTop.hom.toMonoidHom (unitS (spMap β) b.ζ) =
        unitS (spMap (algebraMap V K) ≫ spMap β) b.ζ := by
      apply Units.ext
      show (spMap (algebraMap V K)).appTop.hom ((spMap β).appTop.hom _) = (_ ≫ spMap β).appTop.hom _
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [map_zpow, u]
    exact t'.pairing i j
  exact ⟨{ A := c.A, ab := c.ab, dim := hdim, L := L, isLB := h, rigid := hr, sym := hsym, ample := hamp, ktriv := hK,
           pt := pt, torsion := tors, bij := bij_of_pairing hL P b (spMap β) pt tors pair, pairing := pair,
           act := act, hom := hact }, e.inv.left ≫ φ, gp, iL, hp, hact'⟩
end GlobalTheory.ThetaExtend
