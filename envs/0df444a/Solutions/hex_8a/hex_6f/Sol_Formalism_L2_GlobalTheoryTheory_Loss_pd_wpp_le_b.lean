-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pd_wpp_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:44.57588+00:00
-- url     : https://prove2.me/submissions/2f67d3b4-9006-4cf3-a121-9bfaf761873f

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_d4.hex_04.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Loss_pd_one_le_X__8789cf5d4623
import Theorems.hex_d3.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_wpp_le_bx
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.LErr
variable {D : D7} {L : SizeData₂ D} {X : G.Inst D L} {K : G.Consts} {Cr C bo : ℝ} {P : Par}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (L : SizeData₂ D) : L.sc.w'' D.R.n ≤ L.sc.b := by
  obtain ⟨hx, hb, ha, hX, hb'⟩ := Lnk.sc_pos L.sc
  refine le_trans (pd_wpp_le_bx L) ?_
  rw [div_le_iff₀ hx]
  have h1 : L.sc.b' ≤ L.sc.a := by
    unfold Scale.b'
    exact div_le_self ha.le (pd_one_le_X' L.sc)
  have h2 : L.sc.a = L.sc.b * L.sc.x := by unfold Scale.a; ring
  linarith
end Formalism.L2.GlobalTheoryTheory.Loss
