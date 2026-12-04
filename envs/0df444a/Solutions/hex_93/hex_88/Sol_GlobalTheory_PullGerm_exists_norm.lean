-- Prove2me | solution 1 for GlobalTheory.PullGerm.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:21:10.625914+00:00
-- url     : https://prove2.me/submissions/1bd2498b-a0ab-4fe3-a8a0-67e6e77ef976

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_7e.hex_39.Thm_GlobalTheory_FrameGeo_exists_ratio
import Theorems.hex_1f.hex_16.Thm_GlobalTheory_FrameGeo_powGen_isGen
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_SectionRatio_exists_ratio
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB ev pt)
open GlobalTheory.FieldBaseChange (constVal gs_scal)
namespace GlobalTheory.PullGerm
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] (Lr : RigLB G) (f : G ⟶ G) [IsMonHom f] {N : ℕ}
    (hN : 1 ≤ N) (mu : LB.Gen (LB.LinComb Lr.L (K := Fin 2) ![𝟙 G.left, f.left] ![(N : ℤ), -1])) (hmu : mu.IsGen) :
    ∃ mu' : LB.Gen (LB.LinComb Lr.L (K := Fin 2) ![𝟙 G.left, f.left] ![(N : ℤ), -1]), mu'.IsGen ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ S) (z : Z) (J), Good Lr.L z J →
        val mu' (r ≫ eSec G) z J = val (GeneratorPullback.powGen Lr.L _ _ Lr.rig (N - 1)) r z J := by
  have he : eSec G ≫ f.left = eSec G := by
    simp only [eSec, ← Over.comp_left, IsMonHom.one_hom]
  obtain ⟨t, ht, vt⟩ := exists_gen Lr.isLB (K' := PUnit) (φ' := fun _ => eSec G)
    (ε' := fun _ => ((N - 1 : ℕ) : ℤ) * 1) (fun U _ g => by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, he, Finset.univ_unique,
        Finset.prod_singleton]
      rw [← zpow_add]
      congr 1
      omega)
    (LB.pullGen Lr.L _ _ mu (eSec G)) (DVR.pullGen_isGen _ _ _ _ hmu _)
  obtain ⟨c, hc, vc⟩ := FrameGeo.exists_ratio Lr.isLB (𝟙 _) (𝟙 _) (Category.comp_id _)
    (by rw [Scheme.Hom.id_appTop]; exact Function.surjective_id)
    (FrameGeo.powGen_isGen Lr.L _ _ Lr.rig Lr.rigGen (N - 1)) ht
  refine ⟨scaleGen (hc.map G.hom.appTop.hom).unit mu, scaleGen_isGen _ _ hmu, fun Z r z J hJ => Units.ext ?_⟩
  refine Eq.trans ?_ (vc Z r z J hJ).symm
  rw [vt Z r z J hJ, val_pull hJ]
  refine (congrArg Units.val ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    (gm_res (r ≫ eSec G) z le_top (hJ.mem _ (r ≫ eSec G)) _) rfl))).trans ?_
  refine congrArg₂ (· * ·) ?_ rfl
  refine (gs_unit (r ≫ eSec G) z ⊤ trivial _).symm.trans ((gs_pull (r ≫ eSec G) G.hom z ⊤ trivial c).trans ?_)
  rw [Category.assoc, show eSec G ≫ G.hom = 𝟙 _ from Over.w η[G]]
end GlobalTheory.PullGerm
