-- Prove2me | solution 2 for GlobalTheory.ThetaExtend.exists_iso_through
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:58.86752+00:00
-- url     : https://prove2.me/submissions/bbfbf7e7-90cd-4f49-b2b3-733dbadd5540

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsTorsFrameOfSymLift
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedFibreThroughIso
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoThrough
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_6f.hex_d6.Thm_GlobalTheory_TorsFrame_eSec_hom
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_WeilMul_exists_ratio
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_dd.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ratio
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaExtend
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam GlobalTheory.GlobalLift
namespace GlobalTheory.ThetaExtend
theorem _root_.solution {S S' : Scheme.{0}} {f : S' ⟶ S} {P : PolAV S} {P' : PolAV S'} {φ : P'.A.left ⟶ P.A.left}
    (gp : IsGrpPullback P'.A P.A f φ) (lb : LBIso P'.L (P.L.pull φ)) {rig : LB.Gen (P.L.pull (eSec P.A))}
    {rig' : LB.Gen (P'.L.pull (eSec P'.A))} (hr : rig.IsGen) (hr' : rig'.IsGen) :
    ∃ w : LB.Iso P'.L (P.L.pull φ), w.IsGen ∧
      GenThrough w (fun _ : PUnit => eSec P'.A) (fun _ : PUnit => eSec P.A) (fun _ => 1) rig' rig f := by
  obtain ⟨w, hw⟩ := lb
  obtain ⟨r₁, h₁, H⟩ := exists_gen_through (K := PUnit) (φ' := fun _ => eSec P'.A) (φ := fun _ => eSec P.A)
    (ε := fun _ => 1) (h := f) hw P.isLB P'.isLB (fun _ => PolBaseChange.eSec_comm gp) rig hr
  obtain ⟨c, hc⟩ := exists_ratio P'.isLB rfl r₁ rig' h₁ hr'
  let w' : LB.Iso P'.L (P.L.pull φ) := ⟨fun p => w.s p * res le_top (pullU P'.A.hom ⊤ c)⟩
  refine ⟨w', fun i j => unit_ext fun y hy => ?_, fun Z r z J J' hJ hJ' => ?_⟩
  · have e := congrArg (gm (𝟙 _) y _) (hw i j)
    rw [map_mul, gm_res (𝟙 _) y _ hy, gm_res (𝟙 _) y _ hy] at e
    rw [gm_res (𝟙 _) y _ hy, map_mul (gm (𝟙 _) y _) (LB.g _ i j), gm_res (𝟙 _) y _ hy]
    refine (map_mul _ _ _).trans (Eq.trans ?_ (congrArg _ (map_mul _ _ _)).symm)
    rw [e, _root_.mul_assoc]
    exact congrArg (fun q => _ * (_ * q)) ((gm_res (𝟙 _) y _ hy.1 _).trans (gm_res (𝟙 _) y _ hy.2 _).symm)
  · have m : (r ≫ eSec P'.A) z ∈ (P.L.pull φ).U (fun _ => J ((r ≫ eSec P'.A) ≫ φ)) ⊓ P'.L.U (J' (r ≫ eSec P'.A)) :=
      ⟨mem_pull.2 (hJ _), hJ' _⟩
    have e : wVal w' z J J' (r ≫ eSec P'.A) = wVal w z J J' (r ≫ eSec P'.A) * gm r z ⊤ c := by
      refine (map_mul _ _ _).trans (congrArg _ ((gm_res _ _ _ m _).trans ((gm_pull _ _ z ⊤ trivial c).trans ?_)))
      rw [Category.assoc, TorsFrame.eSec_hom, Category.comp_id]
    rw [H Z r z J J' hJ hJ', hc Z r z J' hJ', Fintype.prod_unique, Fintype.prod_unique, zpow_one, zpow_one, e,
      _root_.mul_assoc]
end GlobalTheory.ThetaExtend
