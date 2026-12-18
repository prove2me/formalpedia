-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spUniq.avg_of_mem_etaSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T11:39:45.632172+00:00
-- url     : https://prove2.me/submissions/0c94a312-2b8b-47e5-9382-b9f89a246080

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_91.hex_a4.Thm_UpperTheory_TNZ_Grp_P_spUniq_eta_ne_zero
import Theorems.hex_d0.hex_f0.Thm_UpperTheory_TNZ_Grp_P_spUniq_mem_etaSp
import Theorems.hex_fd.hex_2c.Thm_UpperTheory_TNZ_Grp_P_spUniq_avg_apply
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_9c.hex_c5.Thm_GlobalTheory_FiniteAbelianWeights_avg_apply
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg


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
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (U : Subgroup (KG G)) [Fintype (KG G ⧸ U)]
namespace UpperTheory.TNZ.Grp.P_spUniq
theorem _root_.solution (ρ : Representation ℂ (LG G) W) {w : W} (hw : w ∈ G.etaSp ρ) :
    avg G U ρ w = (Fintype.card (KG G ⧸ U) : ℂ) • w := by
  rw [avg_apply]
  have h : ∀ c : KG G ⧸ U, (G.eta (c.out : LG G))⁻¹ • ρ (c.out : LG G) w = w := fun c => by
    rw [(mem_etaSp G ρ w).1 hw _ c.out.2, smul_smul, inv_mul_cancel₀ (eta_ne_zero G _), one_smul]
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
end UpperTheory.TNZ.Grp.P_spUniq
