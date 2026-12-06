-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.kForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:30:41.666432+00:00
-- url     : https://prove2.me/submissions/1f45d685-8ad1-4b93-a6ce-f3a313bad8ea

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Theorems.hex_d9.hex_62.Thm_CrystallineSemistableComparison_HT_gen_assoc
import Theorems.hex_4b.hex_cd.Thm_CrystallineSemistableComparison_HT_gen_left
import Theorems.hex_9e.hex_57.Thm_CrystallineSemistableComparison_HT_gen_right
import Theorems.hex_5f.hex_0c.Thm_CrystallineSemistableComparison_HT_pair_mk
import Theorems.hex_1d.hex_79.Thm_CrystallineSemistableComparison_HT_mk_congr
import Theorems.hex_a1.hex_a7.Thm_P2M_CrystallineSemistableComparison_HT_pull_id__8d121fe75ae9
import Theorems.hex_73.hex_82.Thm_P2M_CrystallineSemistableComparison_HT_pull_comp__8eb03c6c2f8f
import Theorems.hex_b0.hex_20.Thm_P2M_CrystallineSemistableComparison_HT_pull_cup__737310a50ad4
import Theorems.hex_7a.hex_fc.Thm_CrystallineSemistableComparison_HT_oneSec_map
import Theorems.hex_82.hex_88.Thm_CrystallineSemistableComparison_HT_oneH_eq
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_99.hex_73.Thm_CrystallineSemistableComparison_ExtensionDiagram_mk_congr
import Theorems.hex_ab.hex_54.Thm_CrystallineSemistableComparison_P_cup_bilin
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_5d.hex_5e.Thm_GlobalTheory_CatH_Mor_pull_cup
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_CompanionTheory_GrForm_gr_aff
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_LogCris_Mor_pull_cup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id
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
namespace CrystallineSemistableComparison.HT
theorem _root_.solution : KForm where
  bilin q _ _ _ _ _ _ ha h := CrystallineSemistableComparison.P.cup_bilin (grOk (smFun _ q) ha).pair h
  pull_id q u hu e a n x := by subst e; exact pull_id' q hu a n x
  pull_comp u hu v hv h a n x := pull_comp' u hu v hv h a n x
  pull_cup u hu _ _ _ _ _ _ ha h x y := pull_cup' u hu ha h x y
  pull_one u hu := rfl
  one_cup {K _ X} q a n x := by
    obtain ⟨h0, e⟩ := oneH_eq q
    rw [e]
    refine ⟨gen_left (grOk (smFun X q) (Nat.zero_add a)).pair (oneSec q) (oneSec_map q) (fun T x => ?_) h0 n x,
      gen_right (grOk (smFun X q) (Nat.add_zero a)).pair (oneSec q) (oneSec_map q) (fun T x => ?_) h0 n x⟩
    · obtain ⟨x, hx, rfl⟩ := sq_surj _ _ x
      exact (pair_mk _ _ _ _ _).trans (mk_congr _ _ (one_mul _) _ _)
    · obtain ⟨x, hx, rfl⟩ := sq_surj _ _ x
      exact (pair_mk _ _ _ _ _).trans (mk_congr _ _ (mul_one _) _ _)
  assoc {K _ X} q _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ e₁ e₂ e₃ e₄ x y z :=
    gen_assoc (grOk (smFun X q) h₁).pair (grOk (smFun X q) h₂).pair (grOk (smFun X q) h₃).pair (grOk (smFun X q) h₄).pair
      (fun T x y z => by
        obtain ⟨x, hx, rfl⟩ := sq_surj _ _ x
        obtain ⟨y, hy, rfl⟩ := sq_surj _ _ y
        obtain ⟨z, hz, rfl⟩ := sq_surj _ _ z
        rw [pair_mk, pair_mk, pair_mk, pair_mk]
        exact mk_congr _ _ (mul_assoc _ _ _) _ _) e₁ e₂ e₃ e₄ x y z
end CrystallineSemistableComparison.HT
