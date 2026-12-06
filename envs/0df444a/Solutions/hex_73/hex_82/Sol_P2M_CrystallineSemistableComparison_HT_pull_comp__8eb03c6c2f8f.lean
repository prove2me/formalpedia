-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_HT_pull_comp__8eb03c6c2f8f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:28:19.319504+00:00
-- url     : https://prove2.me/submissions/d308375f-01eb-4f99-9a9f-f0a415cef03d

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Theorems.hex_56.hex_36.Thm_P2M_CrystallineSemistableComparison_HT_pt_id__0c4a2a8f1d49
import Theorems.hex_cd.hex_b2.Thm_CrystallineSemistableComparison_HT_gr_prism
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_CompanionTheory_GrForm_gr_aff
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb CH CrystallineSemistableComparison.Auxff
variable {K : Type} [CommRing K] {X Y Z : Scheme.{0}}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K)} {o : Z ⟶ Spec (CommRingCat.of K)}
    (u : X ⟶ Y) (hu : u ≫ p = q) (v : Y ⟶ Z) (hv : v ≫ o = p) (h : (u ≫ v) ≫ o = q) (a n : ℕ) (x : Hdg o a n) :
    pullH (u ≫ v) h a n x = pullH u hu a n (pullH v hv a n x) :=
  (gr_prism (pM (u ≫ v) h a) ((pM v hv a).comp (σ'' := RingHom.id K) (pM u hu a))
    (fun T => mkH (γ := dividedPowersBot K) (p := 0) (T := (smMor (u ≫ v) h).obj T) (T' := (smMor v hv).obj ((smMor u hu).obj T))
      (RingHom.id T.B) (fun _ => rfl) (DPMorphism.id T.δ).isDPMorphism le_rfl
      ((pt_id' _ _ _).trans (Subtype.ext (Prod.ext rfl (Category.assoc _ _ _).symm))))
    (fun _ _ => rfl) (fun _ _ _ => rfl) n x).trans (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id K) (pM v hv a) (pM u hu a) n x).1
end CrystallineSemistableComparison.HT
