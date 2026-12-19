-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spUniq.sup_inf_etaSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T12:58:43.28319+00:00
-- url     : https://prove2.me/submissions/3a2dac40-70c4-4b1b-9735-a9b638fe590c

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_35.hex_2b.Thm_UpperTheory_TNZ_Grp_P_spUniq_exists_U
import Theorems.hex_bf.hex_e4.Thm_UpperTheory_TNZ_Grp_P_spUniq_avg_mem
import Theorems.hex_b4.hex_8f.Thm_UpperTheory_TNZ_Grp_P_spUniq_avg_of_mem_etaSp
import Theorems.hex_45.hex_0a.Thm_UpperTheory_TNZ_Grp_P_spUniq_avg_mem_etaSp
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_24.hex_4a.Thm_Formalism_MainNotions_IntegralHeckeForms_card_ne_zero
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_CMVal_PicFin_mem_sup
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_ExportFromInputs_card_ne_zero
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
namespace UpperTheory.TNZ.Grp.P_spUniq
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (LG G) W) (hρ : IsSmooth ρ)
    (A B : Submodule ℂ W) (hA : ∀ m : LG G, ∀ w ∈ A, ρ m w ∈ A) (hB : ∀ m : LG G, ∀ w ∈ B, ρ m w ∈ B) :
    (A ⊔ B) ⊓ G.etaSp ρ = A ⊓ G.etaSp ρ ⊔ B ⊓ G.etaSp ρ := by
  refine le_antisymm ?_ (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le inf_le_right inf_le_right))
  intro v hv
  obtain ⟨hv, hvE⟩ := Submodule.mem_inf.1 hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨U, hfin, hU⟩ := exists_U G ρ hρ a b
  let _ := Fintype.ofFinite (KG G ⧸ U)
  have hN : (Fintype.card (KG G ⧸ U) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 := avg_of_mem_etaSp G U ρ hvE
  rw [map_add] at h1
  have hav : a + b = (Fintype.card (KG G ⧸ U) : ℂ)⁻¹ • (avg G U ρ a + avg G U ρ b) := by
    rw [h1, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [hav]
  refine Submodule.smul_mem _ _ (Submodule.add_mem_sup ⟨avg_mem G U ρ A hA ha, ?_⟩ ⟨avg_mem G U ρ B hB hb, ?_⟩)
  · exact avg_mem_etaSp G U ρ fun u hu => ⟨(hU u hu).1, (hU u hu).2.1⟩
  · exact avg_mem_etaSp G U ρ fun u hu => ⟨(hU u hu).1, (hU u hu).2.2⟩
end UpperTheory.TNZ.Grp.P_spUniq
