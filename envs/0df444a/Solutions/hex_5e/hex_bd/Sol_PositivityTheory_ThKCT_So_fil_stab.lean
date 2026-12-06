-- Prove2me | solution 1 for PositivityTheory.ThKCT.So.fil_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:15:55.714809+00:00
-- url     : https://prove2.me/submissions/20e50302-b484-492d-b011-0a28a77becb4

import Mathlib
import Definitions.hex_74.hex_85.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_PolynomialFunctionalEvalContinuous
import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
import Theorems.hex_19.hex_84.Thm_PositivityTheory_ThKCT_So_fil_step
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open PositivityTheory.ThKOwn.KPol
open scoped SchwartzMap LineDeriv
variable {S ι : Type} [AddCommGroup S] [Module ℂ S]
namespace PositivityTheory.ThKCT.So
theorem _root_.solution (P : Submodule ℂ S) (D : ι → S →ₗ[ℂ] S) (A : S →ₗ[ℂ] S) (h0 : ∀ f ∈ P, A f ∈ P)
    (h : ∀ i f, A (D i f) ∈ Submodule.span ℂ (Set.range fun j => D j (A f))) (m : ℕ) : fil P D m ≤ (fil P D m).comap A := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    refine sup_le (fun f hf => Submodule.mem_sup_left (ih hf)) (iSup_le fun i => ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact fil_step P D (ih hf) (h i f)
end PositivityTheory.ThKCT.So
