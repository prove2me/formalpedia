-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.test_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:36:28.604734+00:00
-- url     : https://prove2.me/submissions/c68dc881-31e6-4d1f-ba34-9cc8bfff616b

import Mathlib
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_3f.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RestrictionBijectiveAboveDimension
import Theorems.hex_94.hex_40.Thm_CrystallineSemistableComparison_Pb_cls_congr
import Theorems.hex_5d.hex_81.Thm_CrystallineSemistableComparison_Pb_pull_cls_zK
import Theorems.hex_44.hex_30.Thm_CrystallineSemistableComparison_Pb_pull_restrict_comp
import Theorems.hex_05.hex_79.Thm_CrystallineSemistableComparison_Auxff_cls_congr
import Theorems.hex_bc.hex_47.Thm_CrystallineSemistableComparison_Pb_lift_exists
import Theorems.hex_2a.hex_27.Thm_CrystallineSemistableComparison_Pb_plogK_congr
import Theorems.hex_38.hex_d3.Thm_CrystallineSemistableComparison_Pb_r_sub_one_mem
import Theorems.hex_42.hex_5a.Thm_CrystallineSemistableComparison_Pb_zK_cls_eq
import Theorems.hex_83.hex_1e.Thm_CrystallineSemistableComparison_Pb_zK_cocycle
import Theorems.hex_55.hex_1f.Thm_GlobalTheory_CompanionTheory_CosieveBC_cls_congr
import Theorems.hex_8d.hex_d9.Thm_GlobalTheory_CompanionTheory_LocBC_cls_congr
import Theorems.hex_69.hex_9d.Thm_GlobalTheory_CompanionTheory_LocGrInd_cls_congr
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (D : E.LineData X) (S : ℕ) (x : HdR q 2)
    (hA : ∀ ΛS : CLiftK (KS q S (𝒱D D)).ι D, resK q (KS q S (𝒱D D)) 2 x = clsK q D S ΛS)
    {C : Type 1} [Category.{0} C] (g' : C ⥤ (KS q S (𝒱D D)).FullSubcategory) {s : ℕ} (hsS : s ≤ S)
    (hs : ∀ c, ((g' ⋙ (KS q S (𝒱D D)).ι).obj c).pdPow s = ⊥) (Λ : CLiftK (g' ⋙ (KS q S (𝒱D D)).ι) D)
    (hz : CH.d _ 2 (zK Λ s) = 0) :
    (CH.cx ((g' ⋙ (KS q S (𝒱D D)).ι) ⋙ O (smFun X q))).cls (zK Λ s) hz =
      (CH.Mor.restrict (O (smFun X q)) (g' ⋙ (KS q S (𝒱D D)).ι)).pull 2 x := by
  let ΛS := (lift_exists q D S).some
  have hz1 : CH.d _ 2 (zK (ΛS.precomp g') S) = 0 :=
    zK_cocycle (ΛS.precomp g') S (fun c => (g'.obj c).property.1.1)
  have hz2 : CH.d _ 2 (zK (ΛS.precomp g') s) = 0 := zK_cocycle (ΛS.precomp g') s hs
  rw [pull_restrict_comp (O (smFun X q)) (KS q S (𝒱D D)).ι g' 2 x]
  change _ = (CH.Mor.restrict ((KS q S (𝒱D D)).ι ⋙ O (smFun X q)) g').pull 2 (resK q (KS q S (𝒱D D)) 2 x)
  rw [hA ΛS]
  refine (zK_cls_eq Λ (ΛS.precomp g') s hs hz hz2).trans ?_
  refine (cls_congr _ (funext fun σ => plogK_congr _ hsS (hs _) (r_sub_one_mem _ σ)) hz2 hz1).trans ?_
  exact (pull_cls_zK q ΛS g' S _ hz1).symm
end CrystallineSemistableComparison.Pb
