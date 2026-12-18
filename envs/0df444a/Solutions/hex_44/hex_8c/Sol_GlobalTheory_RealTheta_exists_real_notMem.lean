-- Prove2me | solution 1 for GlobalTheory.RealTheta.exists_real_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:42:10.859743+00:00
-- url     : https://prove2.me/submissions/9cfb0af0-d3db-4cfd-9c45-42533a2cbe7b

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_e1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantTraceGeneratorLocal
import Theorems.hex_a2.hex_96.Thm_GlobalTheory_RealTheta_exists_sub_bar_notMem
import Theorems.hex_69.hex_a3.Thm_GlobalTheory_RealTheta_exists_mem_notMem_mul
import Theorems.hex_73.hex_35.Thm_GlobalTheory_RealTheta_fi_add_mem
import Theorems.hex_85.hex_f4.Thm_GlobalTheory_RealTheta_fi_sub_mem
import Theorems.hex_55.hex_ee.Thm_GlobalTheory_RealTheta_fi_mul_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8e.hex_57.Thm_GlobalTheory_FamIntAt_exists_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_31.hex_1a.Thm_GlobalTheory_GeneratorLaw_exists_inv
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_59.hex_e2.Thm_GlobalTheory_HalfOnRecord_bar_eq
import Theorems.hex_92.hex_9a.Thm_GlobalTheory_HeckeTate_IsPart_exists_inv
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_71.hex_43.Thm_GlobalTheory_LowFilt_IsOpp_symm
import Theorems.hex_80.hex_34.Thm_GlobalTheory_Published_GaussBonnet_IsOrthFrame_exists_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_2e.hex_d1.Thm_GlobalTheory_SS_MaxTorus_exists_inv
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_7c.hex_86.Thm_GlobalTheory_SimAlg_exists_inv
import Theorems.hex_44.hex_3f.Thm_GlobalTheory_SimLift_exists_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_55.hex_30.Thm_GlobalTheory_ThetaAct_exists_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_08.hex_97.Thm_GlobalTheory_UU_ExpTotal_exists_inv
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_UnRep_ReflGen_exists_inv
import Theorems.hex_73.hex_07.Thm_GlobalTheory_ZH_MinorBundle_exists_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.RealTheta
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.RealTheta
theorem _root_.solution (H : Host E) {M : FractionalIdeal (𝓞 E)⁰ E} (hM : M ≠ 0)
    (hconj : ∀ x ∈ M, IsCMField.complexConj E x ∈ M) {𝔭 : Ideal (𝓞 E)} (h𝔭 : 𝔭.IsMaximal) :
    ∃ δ ∈ M, IsCMField.complexConj E δ = δ ∧ δ ∉ (𝔭 : FractionalIdeal (𝓞 E)⁰ E) * M := by
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_mul hM h𝔭.ne_top
  obtain ⟨c, hc⟩ := exists_sub_bar_notMem H h𝔭.ne_top
  have hcc : ∀ y, IsCMField.complexConj E (IsCMField.complexConj E y) = y := IsCMField.complexConj_apply_apply E
  have hbar : IsCMField.complexConj E (c : E) = (H.bar c : E) := (H.bar_eq c).symm
  by_cases h1 : x + IsCMField.complexConj E x ∈ (𝔭 : FractionalIdeal (𝓞 E)⁰ E) * M
  · refine ⟨(c : E) * x + IsCMField.complexConj E ((c : E) * x), fi_add_mem _ (fi_mul_mem M c hx)
      (hconj _ (fi_mul_mem M c hx)), by rw [map_add, hcc, add_comm], fun h2 => hx' ?_⟩
    have h3 : ((c - H.bar c : 𝓞 E) : E) * x ∈ (𝔭 : FractionalIdeal (𝓞 E)⁰ E) * M := by
      have := fi_sub_mem _ h2 (fi_mul_mem _ (H.bar c) h1)
      convert this using 1
      rw [map_mul, hbar]; push_cast; ring
    obtain ⟨y, i, hi, hyi⟩ := h𝔭.exists_inv hc
    have hyi' := congrArg (fun z : 𝓞 E => (z : E)) hyi
    push_cast at hyi'
    have : x = (y : E) * (((c - H.bar c : 𝓞 E) : E) * x) + (i : E) * x := by
      push_cast; linear_combination (-x) * hyi'
    rw [this]
    exact fi_add_mem _ (fi_mul_mem _ y h3)
      (FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨i, hi, rfl⟩) hx)
  · exact ⟨x + IsCMField.complexConj E x, fi_add_mem _ hx (hconj x hx), by rw [map_add, hcc, add_comm], h1⟩
end GlobalTheory.RealTheta
