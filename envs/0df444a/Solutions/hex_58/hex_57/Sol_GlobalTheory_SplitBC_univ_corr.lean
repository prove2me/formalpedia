-- Prove2me | solution 1 for GlobalTheory.SplitBC.univ_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:42.312616+00:00
-- url     : https://prove2.me/submissions/fc6d95eb-7700-4c98-8ac4-31831c9726a2

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_87.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SplitBaseChange
import Theorems.hex_0b.hex_52.Thm_GlobalTheory_SplitBC_val_univ_one
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_4e.hex_13.Thm_GlobalTheory_ConstGrp_push_injective
import Theorems.hex_e5.hex_a1.Thm_GlobalTheory_ConstPoint_exists_gtPt_through
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitBC
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D₀ : DegPre R}
  {D₁ : DegPre R'} (p : IsPullDeg f D₀ D₁) {n : ℕ} {s₀ : ∀ T : Over (Sp R), (T ⟶ D₀.P.A) → GtPt D₀ T}
  {s₁ : ∀ T : Over (Sp R'), (T ⟶ D₁.P.A) → GtPt D₁ T}
namespace GlobalTheory.SplitBC
theorem _root_.solution (hG : GlobalFnsSt) (h₀ : IsSplit D₀ n s₀) (h₁ : IsSplit D₁ n s₁) (χ : D₁.X) :
    (∀ k, DegPre.gtφT D₁ D₁.P.A (s₁ D₁.P.A (𝟙 _)).b χ k ≫ prj p =
      prj p ≫ DegPre.gtφT D₀ D₀.P.A (s₀ D₀.P.A (𝟙 _)).b (p.xe χ) k) ∧
    ∀ (Z : Scheme.{0}) (r : Z ⟶ D₁.P.A.left) (z : Z) J J', Good D₀.P.L z J → Good D₁.P.L z J' →
      val ((s₀ D₀.P.A (𝟙 _)).s (p.xe χ)) (r ≫ prj p) z J =
        (∏ k, ConstFam.wVal p.w z J J' (r ≫ DegPre.gtφT D₁ D₁.P.A (s₁ D₁.P.A (𝟙 _)).b χ k) ^ DegPre.gtε k) *
          val ((s₁ D₁.P.A (𝟙 _)).s χ) r z J' := by
  have gp := pull_grp p
  obtain ⟨g, hg⟩ := ConstPoint.exists_gtPt_through hG gp p.w_gen p.xe.toAddMonoidHom p.c_pr
    (T := D₀.P.A) (T' := D₁.P.A) (prj p) gp.1.w (s₀ D₀.P.A (𝟙 _))
  let ρ : Over.mk (D₁.P.A.hom ≫ spMap f) ⟶ D₀.P.A := Over.homMk (prj p) gp.1.w
  have hρ : pushHom gp D₁.P.A (𝟙 _) = ρ := Over.OverMorphism.ext (Category.id_comp _)
  have r₁ : pushHom gp D₁.P.A g.b = ρ ≫ (s₀ D₀.P.A (𝟙 _)).b := Over.OverMorphism.ext ((hg 0).1 2)
  have hb : g.b = (s₁ D₁.P.A (𝟙 _)).b := ConstGrp.push_injective gp _ (by
    rw [r₁, h₀.1, h₁.1, map_pow, hρ, MonObj.comp_pow, Category.comp_id])
  have he : (1 : 𝟙_ (Over (Sp R')) ⟶ D₁.P.A).left ≫ D₁.P.A.hom = 𝟙 _ := Over.w _
  have key := gen_unique' D₁.P.isLB (u := g.s χ) (u' := (s₁ D₁.P.A (𝟙 _)).s χ) (fun U _ k => by rw [hb]) D₁.P.A.hom _ he
    (hG _ _ D₁.P.isAb).2 (g.isGen χ) ((s₁ D₁.P.A (𝟙 _)).isGen χ) (fun y J' hJ' => by
      obtain ⟨J, hJ⟩ := TorusCoord.exists_good' D₀.P.isLB y
      have v := (hg χ).2 _ (1 : 𝟙_ (Over (Sp R')) ⟶ D₁.P.A).left y J J' hJ hJ'
      have o : (1 : 𝟙_ (Over (Sp R')) ⟶ D₁.P.A).left ≫ prj p =
          (1 : Over.mk ((𝟙_ (Over (Sp R'))).hom ≫ spMap f) ⟶ D₀.P.A).left :=
        congrArg (fun q => q.left) (map_one (pushHom gp (𝟙_ (Over (Sp R')))))
      have q := FormalPoint.prod_gtφT (1 : 𝟙_ (Over (Sp R')) ⟶ D₁.P.A) g.b χ (ConstFam.wVal p.w y J J')
      rw [hb, h₁.1, MonObj.comp_pow, Category.comp_id, one_pow, _root_.mul_one, inv_mul_cancel, _root_.one_mul,
        mul_inv_cancel, ← h₁.1, ← hb] at q
      rw [o, q, _root_.one_mul] at v
      exact v.symm.trans ((val_univ_one h₀ (Over.mk ((𝟙_ (Over (Sp R'))).hom ≫ spMap f)) _ hJ).trans
        (val_univ_one h₁ _ χ hJ').symm))
  refine ⟨fun k => hb ▸ (hg χ).1 k, fun Z r z J J' hJ hJ' => ?_⟩
  rw [← key Z r z J' hJ', ← hb]
  exact (hg χ).2 Z r z J J' hJ hJ'
end GlobalTheory.SplitBC
