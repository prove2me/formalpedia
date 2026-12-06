-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.dlog_class_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:47:06.77765+00:00
-- url     : https://prove2.me/submissions/83b4d4f2-1e07-428b-9fac-89012a4d64f9

import Mathlib
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_4f.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKPull
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
import Theorems.hex_4f.hex_ee.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_rep_cz
import Theorems.hex_f6.hex_39.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_cz_eq
import Theorems.hex_d6.hex_d4.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_lift_ex
import Theorems.hex_58.hex_ef.Thm_CrystallineSemistableComparison_HT_DlogClassConstruction_restriction_open_cover_bijective
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_f7.hex_34.Thm_CrystallineSemistableComparison_HT_rep_uniq
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open GlobalTheory.CatH (face toLast)
open DlogClassConstruction
namespace CrystallineSemistableComparison.HT
theorem _root_.solution : DlogClassExistsUnique := by
  intro K _ _ X q D hD
  have hb := restriction_open_cover_bijective q 1 2 (𝒱D D) hD
  have hU : ∀ c : (Q0 q (𝒱D D)).FullSubcategory, ∃ V ∈ 𝒱D D, InU V ((Q0 q (𝒱D D)).ι.obj c) := fun c => c.property.2
  obtain ⟨Λ₀⟩ := lift_ex (Q0 q (𝒱D D)).ι D hU
  obtain ⟨x, hx⟩ := hb.2 (cz Λ₀)
  refine ⟨x, fun C _ g hg Λ => ?_, fun y hy => hb.1 ((rep_uniq (hy _ _ hU Λ₀) (rep_cz Λ₀)).trans hx.symm)⟩
  let h : C ⥤ (Q0 q (𝒱D D)).FullSubcategory := (Q0 q (𝒱D D)).lift g fun c => ⟨trivial, hg c⟩
  have e1 : (CH.Mor.restrict (grT (smFun X q) 1) g).pull 2 x =
      (CH.Mor.restrict ((Q0 q (𝒱D D)).ι ⋙ grT (smFun X q) 1) h).pull 2 ((CH.Mor.restrict (grT (smFun X q) 1) (Q0 q (𝒱D D)).ι).pull 2 x) :=
    (CrystallineSemistableComparison.P.pull_comp (CH.Mor.restrict (grT (smFun X q) 1) (Q0 q (𝒱D D)).ι)
      (CH.Mor.restrict ((Q0 q (𝒱D D)).ι ⋙ grT (smFun X q) 1) h) 2 x).1
  have e2 : (CH.Mor.restrict (grT (smFun X q) 1) g).pull 2 x = cz Λ :=
    e1.trans ((congrArg _ hx).trans (cz_eq Λ (Λ₀.precomp h)))
  rw [e2]
  exact rep_cz Λ
end CrystallineSemistableComparison.HT
