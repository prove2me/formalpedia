-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.second_chain_record_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:51:48.62262+00:00
-- url     : https://prove2.me/submissions/fd4f872e-4438-4455-85c7-ddc60fcab19c

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_56.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_local_first_layer_agreement
import Theorems.hex_24.hex_e2.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_Xp
import Theorems.hex_1c.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_Xpp
import Theorems.hex_c1.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_modified_field_eq
import Theorems.hex_b0.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_f
import Theorems.hex_85.hex_ae.Thm_Formalism_LFunctionChainParameters_LChain2_sizeConditions_of_split
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_25.hex_d6.Thm_Formalism_MainNotions_Lnk_Mod_tieGlobal
import Theorems.hex_20.hex_44.Thm_Formalism_MainNotions_Lnk_Mod_tiePts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
set_option maxHeartbeats 1600000
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : ChainRecordCompatible := by
  intro eps Fm eD eL K cHH eK CL x hx hTie
  rintro ⟨M, A, ell, C, cT, N, η, θ, etaB, eB, h1, h2, h3, hAr, hl, hη, hI⟩
  have hT : ∀ u0, LocalTie (Fm.L x (M.pt u0)) M.m (famM M A u0) := fun u0 => hTie (M.pt u0) M.m (A u0) (M.hm u0)
  have hE := modified_field_eq M A ell N C.cHH etaB eB hx hl hT
  obtain ⟨hB, hLoss⟩ := hI
  obtain ⟨l1, l7, l9, l10, l11⟩ := LChain2.sizeConditions_of_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB
  obtain ⟨-, -, -, -, -, -, hDIV, hEC, hHC, hCnt, hSl, -, -, hWin, hRest, hCost, hSize⟩ := hB
  refine ⟨M.i0, M.m, (PhiSet (H := M.e.A)).card, M.pt, M.av, M.bv, ↥M.TT,
    inferInstance, { dataK M A ell N C.cHH etaB eB with logGam := Real.log (GamL (Fm.L x M.i0)) }, C,
    LChain2.XppH M.e.A (globM M etaB eB), ell, N, M.TT, M.T2, M.a, M.w, Equiv.refl _, LChain2.ePhi, η, XpTx x eps, θ,
    ?_, ?_, ?_, hAr, rfl, rfl, h1, h2, h3, ?_, ?_, hWin, ?_,
    hRest, hCost, hSize⟩
  · intro u0
    obtain ⟨t1, t2, -, t4, t5, t6, t7⟩ := M.tiePts u0
    exact ⟨t1, t2, card_f M u0, t4, t5, t6, t7⟩
  · intro u0
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ :=
      M.tieGlobal hx N C.cHH etaB eB (etaM M A C.cHH) (eM M A) u0
    exact ⟨hE.a.symm.trans g1, hE.b.symm.trans g2, hE.b'.symm.trans g3, hE.k.symm.trans g4, hE.L.symm.trans g5,
      hE.La.symm.trans g6, hE.B0.symm.trans g7, hE.Nc.symm.trans g8, rfl, hE.LpL.symm.trans g10, hE.v.symm.trans g11,
      hE.lg.symm.trans g12, g13, (sc_Xpp M hx etaB eB).symm.trans g14, hη.trans g15, (sc_Xp M hx).symm.trans g16⟩
  · exact local_first_layer_agreement Fm x M.e M.m M.pt A (globM M etaB eB) C.cHH M.AD ell N M.TT M.T2 M.a M.w hT
  · exact ⟨fun _ => rfl, fun _ _ _ => rfl, rfl, rfl, fun _ => rfl⟩
  · exact ⟨l1, hDIV, hEC, hHC, hCnt, hSl, l7, hLoss, l9, l10, l11⟩
  · exact ⟨le_refl _, le_refl _⟩
end Formalism.L2.GlobalTheoryTheory.FamRec
