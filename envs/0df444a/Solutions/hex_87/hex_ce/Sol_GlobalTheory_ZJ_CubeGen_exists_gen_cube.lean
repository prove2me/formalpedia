-- Prove2me | solution 1 for GlobalTheory.ZJ.CubeGen.exists_gen_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:23.782846+00:00
-- url     : https://prove2.me/submissions/f28995ad-bb51-4275-b996-c68267a1dada

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_62.hex_52.Thm_GlobalTheory_ZJ_CubeGen_ev_gs
import Theorems.hex_16.hex_58.Thm_GlobalTheory_ZJ_CubeGen_range_subset_iff
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_ZJ_CubeGen_exists_gen_of_sec
import Theorems.hex_94.hex_df.Thm_GlobalTheory_ZJ_CubeGen_norm_ev_prod
import Theorems.hex_18.hex_7d.Thm_GlobalTheory_ZJ_CubeGen_normOne_iff
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_ZJ_CubeGen_nv_mul
import Theorems.hex_ad.hex_f0.Thm_GlobalTheory_ZJ_CubeGen_nv_pull
import Theorems.hex_9f.hex_8b.Thm_GlobalTheory_ZJ_CubeGen_nv_form
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.CubeGen
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {G' : Over S'} [GrpObj G']
namespace GlobalTheory.ZJ.CubeGen
theorem _root_.solution (L : RigLB G) (cub : CubicalStr G L) (θ : LB.Sec L.L) {T : Over S} (x b c : T ⟶ G)
    (h : ∀ i y, (six x b c i).left y ∈ Out.nonzeroLocus θ) :
    ∃ g : LB.Gen (L.L.pull x.left), g.IsGen ∧ ∀ ν : Nrm L.L, IsNrm L.L ν → ∀ (p : ℕ) [Fact p.Prime]
      (q : Sp (PadicAlgCl p) ⟶ T.left) (δ : ℝ), 0 < δ → NormOne ν L.rig (q ≫ T.hom) →
      NormOne (φ := thφ G (x3 G)) (ε := thε) ν cub.t (q ≫ (lift x (lift b c)).left) →
      (∀ i j, Set.range (q ≫ (six x b c i).left) ⊆ L.L.U j →
        ‖valF (q ≫ (six x b c i).left) _ (θ.f j)‖ * ν p (q ≫ (six x b c i).left) j = δ) → NormOne ν g q := by
  obtain ⟨t, ht, hv⟩ := exists_gen_of_sec θ (fun i => (six x b c i).left) ![1, 1, 1, -1, -1, -1] h
  let t₁ := LB.pullGen L.L (thφ G (x3 G)) thε cub.t (lift x (lift b c)).left
  let t₂ := LB.pullGen L.L (K := PUnit) (fun _ => eSec G) (fun _ => 1) L.rig T.hom
  have e0 : T.hom ≫ eSec G = (1 : T ⟶ G).left := by
    show _ = (toUnit _ ≫ η[G]).left
    simp [eSec]
  have F : FormEq (Sum.elim (Sum.elim (fun k => (lift x (lift b c)).left ≫ thφ G (x3 G) k)
      (fun i => (six x b c i).left)) (fun _ : PUnit => T.hom ≫ eSec G))
      (Sum.elim (Sum.elim thε ![1, 1, 1, -1, -1, -1]) (fun _ => 1)) (fun _ : PUnit => x.left) (fun _ => 1) := by
    intro U _ f
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [prod_cub x b c f, e0]
    apply Additive.ofMul.injective
    simp [Fin.prod_univ_succ, six, ofMul_mul, ofMul_inv]
    abel
  obtain ⟨g, hg, hgv⟩ := exists_gen L.isLB F (LB.mulGen L.L _ _ _ _ (LB.mulGen L.L _ _ _ _ t₁ t) t₂)
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ cub.isGen _) ht)
      (DVR.pullGen_isGen _ _ _ _ L.rigGen _))
  refine ⟨g, hg, fun ν hν p _ q δ hδ hr hc hθ => ?_⟩
  let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint (PadicAlgCl p)
  choose J hJ using fun χ : Sp (PadicAlgCl p) ⟶ G.left => exists_chart L.isLB (χ z)
  have hJ' : Good L.L z J := hJ
  have n₁ : nv ν t₁ q z J = 1 := (nv_pull hJ' _ _ _).trans ((normOne_iff hν hJ' cub.isGen _).1 hc)
  have n₂ : nv ν t₂ q z J = 1 := (nv_pull hJ' _ _ _).trans ((normOne_iff hν hJ' L.rigGen _).1 hr)
  have n₃ : nv ν t q z J = 1 := by
    obtain ⟨u, hu, e⟩ := hv _ q z J hJ'
    have a : ∀ i, ‖ev z (u i).val‖ * ν p (q ≫ (six x b c i).left) (J (q ≫ (six x b c i).left)) = δ := fun i => by
      rw [hu i, ev_gs _ z (hJ _)]
      exact hθ i _ ((range_subset_iff _ z _).2 (hJ _))
    rw [nv, e, norm_ev_prod, ← Finset.prod_mul_distrib]
    simp only [← mul_zpow, a]
    simp [Fin.prod_univ_succ]
    field_simp
  refine (normOne_iff hν hJ' hg q).2 ((nv_form hν F q (hgv _ q z J hJ')).trans ((nv_mul hJ' _ _ q).trans ?_))
  exact (congrArg₂ (· * ·) ((nv_mul hJ' t₁ t q).trans ((congrArg₂ (· * ·) n₁ n₃).trans (_root_.mul_one _))) n₂).trans
    (_root_.mul_one _)
end GlobalTheory.ZJ.CubeGen
