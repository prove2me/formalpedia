-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.IO_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:17:48.342159+00:00
-- url     : https://prove2.me/submissions/3948b835-5028-4154-9e18-0b1547ce22f5

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_97.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_Loss_sum_places
import Theorems.hex_f9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_Xp_le_Xpp
import Theorems.hex_68.hex_09.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Loss_ioP_eq_zero_of_not_cand__ab3997df25e0
import Theorems.hex_6b.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_mem_sAt
import Theorems.hex_6b.hex_c8.Thm_Formalism_MainNotions_Lnk_Mod_sum_places
import Theorems.hex_52.hex_ea.Thm_Formalism_MainNotions_Lnk_one_le_n


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) :
    ∑ p ∈ sAt L K, Real.log p * G.ioP X K (G.aL L) (G.bL L) p = Lnk.IOsum L := by
  have e1 : Lnk.IOsum L = ∑ w ∈ L.supp, Lnk.lE w * G.ioP X K (G.aL L) (G.bL L) (D.what₂.places.resChar w) := by
    unfold Lnk.IOsum
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [(H.fills w).2.2.2.2.2.1]
    rfl
  rw [e1]
  refine (sum_places L.supp (sAt L K) _ (fun p hp => (pa_mem_sAt K |>.1 hp).1) (fun p hp w hw => ?_)
    (fun w _ hq => ?_)).symm
  · apply H.supp_sat w
    rw [hw]
    have h1 := (pa_mem_sAt K |>.1 hp).2.1
    have h2 := pa_Xp_le_Xpp L.sc D.R.n (Lnk.one_le_n D.R)
    linarith
  · exact ioP_eq_zero_of_not_cand₂ X K _ _ _ (fun hc => hq ((pa_mem_sAt K).2 hc))
end Formalism.L2.GlobalTheoryTheory.Loss
