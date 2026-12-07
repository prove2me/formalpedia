-- Prove2me | solution 1 for GlobalTheory.TrueGeo.InducedPull.presents_pull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:19.884869+00:00
-- url     : https://prove2.me/submissions/115f8446-41b3-4e9d-9b79-18586b6dfb68

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Theorems.hex_35.hex_65.Thm_GlobalTheory_TrueGeo_InducedPull_val_pull_g
import Theorems.hex_85.hex_8e.Thm_GlobalTheory_TrueGeo_InducedPull_inf_le
import Theorems.hex_4f.hex_0d.Thm_GlobalTheory_TrueGeo_InducedPull_chart_le
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedPull
variable {X X' Z : Scheme.{0}}
namespace GlobalTheory.TrueGeo.InducedPull
theorem _root_.solution [IsIntegral Z] {B : LB X} (hB : B.IsLB) (a : X' ⟶ X) (b : Z ⟶ X')
    {D : CartierDiv Z} {r : (B.pull (b ≫ a)).ι → Z.functionFieldˣ} (hr : Presents D (B.pull (b ≫ a)) r) :
    Presents D ((B.pull a).pull b) fun i => r fun _ => i PUnit.unit PUnit.unit := by
  refine ⟨LB.isLB_pull (LB.isLB_pull hB a) b, fun i j h => ?_,
    fun i x hx => hr.isEqn _ x (chart_le B a b i hx)⟩
  have l : ((B.pull a).pull b).U i ⊓ ((B.pull a).pull b).U j ≤
      (B.pull (b ≫ a)).U (fun _ => i PUnit.unit PUnit.unit) ⊓
        (B.pull (b ≫ a)).U fun _ => j PUnit.unit PUnit.unit :=
    inf_le_inf (chart_le B a b i) (chart_le B a b j)
  rw [hr.isRatSec _ _ (l h), ← fnOf_resG l h, val_pull_g _ b i j (inf_le _ b i j),
    val_pull_g B a _ _ (inf_le B a _ _)]
  congr 2
  refine (congrArg _ (val_pull_g B (b ≫ a) _ _ (inf_le B _ _ _))).trans ?_
  have e := (Scheme.Hom.appLE_map (b ≫ a) (inf_le B (b ≫ a) (fun _ => i PUnit.unit PUnit.unit)
    fun _ => j PUnit.unit PUnit.unit) (homOfLE l).op).trans
    (Scheme.Hom.appLE_comp_appLE b a _ _ _ (inf_le B a (i PUnit.unit) (j PUnit.unit))
      (inf_le _ b i j)).symm
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom e)
    (B.g (i PUnit.unit PUnit.unit) (j PUnit.unit PUnit.unit)).val
end GlobalTheory.TrueGeo.InducedPull
