-- Prove2me | solution 1 for GlobalTheory.PolExtension.exists_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:51:42.145885+00:00
-- url     : https://prove2.me/submissions/7a825b90-9ef5-481c-8c80-e7d45b96d480

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_d0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalExtendsAndExtendGen
import Definitions.hex_db.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CorrOfGenericOfIsSeparated
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCubicalSymmetricExtension
import Theorems.hex_b7.hex_7f.Thm_GlobalTheory_PolExtension_corr_of_generic_val
import Theorems.hex_79.hex_87.Thm_GlobalTheory_GenExtend_existsUnique_gen_extend
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_46.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_normalized_to
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_a3.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_oneGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolExtension
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CubTransport
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
variable [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] [GeometricallyConnected G.hom]
  {A : Over (Spec (CommRingCat.of K))} [GrpObj A] [IsCommMonObj A] {F : A.left ⟶ G.left}
omit [IsCommMonObj A] [QuasiCompact G.hom]
namespace GlobalTheory.PolExtension
theorem _root_.solution (gp : IsGrpPullback A G (etaK V K) F) {L : LB G.left} (hL : L.IsLB)
    {M : LB A.left} (hM : M.IsLB) (hs : Out.Sym A M) (w : LB.Iso M (L.pull F)) (hw : w.IsGen) :
    ∃ s : LB.Gen (LB.LinComb L (K := Fin 2) ![(ι[G]).left, 𝟙 G.left] ![1, -1]), s.IsGen ∧
      LB.Gen.Corr L _ _ _ _ (LB.pullGen L _ _ s (eSec G)) (LB.oneGen L) := by
  have hp := gp.1
  obtain ⟨U, hU, t, ht⟩ := hs (IsLocalRing.closedPoint K)
  obtain ⟨n, hn⟩ : ∃ n : pullback G.hom (etaK V K) ⟶ (A.hom ⁻¹ᵁ U).toScheme, n ≫ (A.hom ⁻¹ᵁ U).ι = hp.isoPullback.inv :=
    ⟨IsOpenImmersion.lift _ _ (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      have : A.hom (hp.isoPullback.inv y) = IsLocalRing.closedPoint K :=
        Subsingleton.elim (α := PrimeSpectrum K) _ _
      exact (congrArg (· ∈ U) this).mpr hU), IsOpenImmersion.lift_fac _ _ _⟩
  have hι : (ι[A]).left ≫ F = F ≫ (ι[G]).left := by
    have e := congrArg (fun q => q.left) (map_inv (pushHom gp A) (𝟙 A))
    simp only [Hom.inv_def, Category.id_comp] at e
    refine e.trans ?_
    show (𝟙 _ ≫ F) ≫ _ = _
    rw [Category.id_comp]
  obtain ⟨t₁, ht₁, -⟩ := exists_up ((isGen_iff w).1 hw) hL hM _ (DVR.pullGen_isGen _ _ _ _ ht n)
  obtain ⟨t₂, ht₂, -⟩ := exists_gen hL
    (φ' := fun k : Fin 2 => pullback.fst G.hom (etaK V K) ≫ ![(ι[G]).left, 𝟙 G.left] k) (ε' := ![1, -1])
    (fun _ _ k => Finset.prod_congr rfl fun i _ => congrArg (fun q => k q ^ (![1, -1] : Fin 2 → ℤ) i) (by
      fin_cases i
      · show (n ≫ _ ≫ (ι[A]).left) ≫ F = _ ≫ (ι[G]).left
        rw [← Category.assoc, hn, Category.assoc, hι, ← Category.assoc, hp.isoPullback_inv_fst]
      · show (n ≫ (A.hom ⁻¹ᵁ U).ι) ≫ F = _ ≫ 𝟙 _
        rw [hn, hp.isoPullback_inv_fst, Category.comp_id])) t₁ ht₁
  have a₁ : eSec G ≫ G.hom = 𝟙 _ := Over.w η[G]
  have e₂ : eSec G ≫ (ι[G]).left = eSec G := by
    rw [eSec, ← Over.comp_left, GrpObj.one_inv]
  let e : Spec (CommRingCat.of K) ⟶ pullback G.hom (etaK V K) := pullback.lift (etaK V K ≫ eSec G) (𝟙 _) (by
    rw [Category.assoc, a₁, Category.id_comp]; exact Category.comp_id _)
  have he : e ≫ pullback.fst G.hom (etaK V K) = etaK V K ≫ eSec G := pullback.lift_fst _ _ _
  obtain ⟨u, hu, cu⟩ := DVR.exists_normalized_to hL _ _ t₂ ht₂ (pullback.snd G.hom (etaK V K)) e
    (pullback.lift_snd _ _ _) _ _ (LB.oneGen L) (LB.isGen_oneGen L) (by
      have : e ≫ pullback.fst G.hom (etaK V K) ≫ (ι[G]).left = e ≫ pullback.fst G.hom (etaK V K) := by
        rw [← Category.assoc, he, Category.assoc]
        exact congrArg (etaK V K ≫ ·) e₂
      simp [DVR.fsum, Fin.sum_univ_two, this, Finsupp.single_neg])
  obtain ⟨ρ, hρ, vρ⟩ := exists_gen hL (φ' := fun k : Fin 2 => eSec G ≫ ![(ι[G]).left, 𝟙 G.left] k) (ε' := ![1, -1])
    (fun U _ k => by simp [Fin.prod_univ_two, e₂]) (LB.oneGen L) (LB.isGen_oneGen L)
  obtain ⟨s, ⟨hs₁, hs₂⟩, -⟩ := GenExtend.existsUnique_gen_extend V K G.left G.left G.hom (eSec G) inferInstance
    (forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ _ inferInstance inferInstance) a₁ e he L hL
    (Fin 2) ![(ι[G]).left, 𝟙 G.left] ![1, -1] u ρ hu hρ (corr_of_val hL fun y J hJ =>
      (val_corr hJ cu _).trans ((val_one _).trans
        ((val_pull hJ ρ _ _).trans ((vρ _ _ y J hJ).trans (val_one _))).symm))
  have : Flat (𝟙_ (Over (Spec (CommRingCat.of V)))).hom := inferInstanceAs (Flat (𝟙 _))
  refine ⟨s, hs₁, corr_of_generic_val (K := K) (𝟙_ _) hL fun y J hJ => ?_⟩
  refine (val_pull hJ _ _ _).trans (Eq.trans ?_ ((val_corr hJ cu (pullback.snd _ _)).trans
    ((val_one _).trans (val_one _).symm)))
  rw [← hs₂]
  refine Eq.trans ?_ ((val_pull hJ _ _ _).trans (val_pull hJ _ _ _)).symm
  rw [Category.assoc, he, ← Category.assoc, ← pullback.condition]
  exact congrArg (fun q => val s (q ≫ eSec G) y J) (Category.comp_id _).symm
end GlobalTheory.PolExtension
