-- Prove2me | solution 1 for PositivityTheory.HtPt.Ppic.weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:47:03.012464+00:00
-- url     : https://prove2.me/submissions/665c9d4e-d129-496b-b9e6-7fd87a07b863

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_15.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicWeight
import Theorems.hex_b1.hex_db.Thm_PositivityTheory_HtPt_Ppic_appTop_chV
import Theorems.hex_df.hex_ed.Thm_PositivityTheory_HtPt_Ppic_unit_eq_char
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_b5.Thm_GlobalTheory_TrivDescentCompare_act_q
import Theorems.hex_f4.hex_7c.Thm_GlobalTheory_TrivDescentCompare_smooth_conn
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_a1.hex_95.Thm_GlobalTheory_geometricallyIntegral_of_smooth
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_dd.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ratio
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_c7.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_act_q


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ppic
open GlobalTheory.UU ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
namespace PositivityTheory.HtPt.Ppic
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : Over (Sp k)) [GrpObj G] [IsCommMonObj G] (T : GlobalTheory.UU.TQ G X) (N : LB T.B.left), N.IsLB → ∀ t : LB.Gen (N.pull T.q.left), t.IsGen → ∃ (χ : X) (t' : LB.Gen (N.pull T.q.left)), T.GenWt N t' χ := by
  intro k _ _ X _ _ _ G _ _ T N hN t ht
  have := T.q_hom
  have := T.i_hom
  let H := splitTorus (Sp k) X
  obtain ⟨_, _⟩ := GlobalTheory.TrivDescentCompare.smooth_conn T
  obtain ⟨_, _⟩ := GlobalTheory.TrivDescentCompare.smooth_conn (TQ.torus (Sp k) X)
  have : TwoUniqueSums X := inferInstance
  have : Smooth (H ⊗ G).hom := inferInstanceAs (Smooth (pullback.fst H.hom G.hom ≫ H.hom))
  have : GeometricallyConnected (pullback.fst H.hom G.hom) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) (IsPullback.of_hasPullback H.hom G.hom).flip ‹_›
  have : GeometricallyConnected (H ⊗ G).hom := GeometricallyConnected.comp (pullback.fst H.hom G.hom) H.hom
  have : GeometricallyIntegral (H ⊗ G).hom := GlobalTheory.geometricallyIntegral_of_smooth _
  have hq : ∀ (Z : Over (Sp k)) (s : Z ⟶ H) (g : Z ⟶ G), ((s ≫ T.i) * g).left ≫ T.q.left = g.left ≫ T.q.left :=
    fun Z s g => GlobalTheory.TrivDescentCompare.act_q T s g
  let a : H ⊗ G ⟶ G := (fst H G ≫ T.i) * snd H G
  obtain ⟨ρ, hρ⟩ := exists_ratio hN (φ := fun _ : PUnit => a.left ≫ T.q.left)
    (φ' := fun _ : PUnit => (snd H G).left ≫ T.q.left) (ε := fun _ => 1) (funext fun _ => hq _ _ _)
    (LB.pullGen N (fun _ : PUnit => T.q.left) (fun _ => 1) t a.left)
    (LB.pullGen N (fun _ : PUnit => T.q.left) (fun _ => 1) t (snd H G).left)
    (DVR.pullGen_isGen _ _ _ _ ht _) (DVR.pullGen_isGen _ _ _ _ ht _)
  have hv : ∀ (Z : Over (Sp k)) (s : Z ⟶ H) (g : Z ⟶ G) (z : Z.left) (J), Good N z J →
      val (L := N) (φ := fun _ : PUnit => T.q.left) (ε := fun _ => 1) t ((s ≫ T.i) * g).left z J =
        gm (lift s g).left z ⊤ ρ * val (L := N) (φ := fun _ : PUnit => T.q.left) (ε := fun _ => 1) t g.left z J := by
    intro Z s g z J hJ
    have e := hρ _ (lift s g).left z J hJ
    rw [val_pull hJ, val_pull hJ, ← Over.comp_left, ← Over.comp_left, lift_snd, MonObj.comp_mul, lift_fst_assoc,
      lift_snd] at e
    exact e
  obtain ⟨χ, hχ⟩ := unit_eq_char η[G] ρ (by
    have e : Units.map (lift (1 : G ⟶ H) (𝟙 G)).left.appTop.hom.toMonoidHom ρ = 1 := unit_ext fun z _ => by
      obtain ⟨J, hJ⟩ := exists_good_pt hN z
      have e := hv G 1 (𝟙 G) z J hJ
      rw [MonObj.one_comp, _root_.one_mul] at e
      rw [← gm_top, map_one]
      exact (right_eq_mul.1 e)
    exact congrArg Units.val e)
  refine ⟨χ, t, ht, fun j => isWt_of_gm _ χ fun Z s g z hz => ?_⟩
  obtain ⟨J, hJ, hj⟩ := exists_good N hN z (fun _ : PUnit => g.left ≫ T.q.left) j (fun _ _ _ => rfl)
    (fun _ => (mem_pull (L := N) (F := T.q.left)).1 hz)
  have e := hv Z s g z J hJ
  rw [val_of _ _ _ _ j (fun u => (congrArg J (hq Z s g)).trans (hj u)), val_of _ _ _ _ j hj] at e
  refine e.trans (congrArg (· * _) ?_)
  rw [gm_charUnit, gm_top, hχ]
  refine congrArg _ (Units.ext ?_)
  exact (appTop_chV _ _ _).trans (by rw [lift_fst])
end PositivityTheory.HtPt.Ppic
