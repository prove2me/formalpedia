-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.scale_sq_le_rank_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:22:35.553903+00:00
-- url     : https://prove2.me/submissions/34e02dad-b499-41e1-a6df-867af372262d

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
import Theorems.hex_00.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_one_le
import Theorems.hex_3e.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_k_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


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
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (sK : SizeK L) : L.sc.x ^ 2 ≤ (D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A) := by
  have hx := scale_pos_alt L.sc
  have h1 := pe_k_ge sK
  have h2 : (1 : ℝ) ≤ L.sc.x ^ (3 * Scale.A) := pe_one_le _ (by unfold Scale.A; norm_num)
  have h3 : (1 : ℝ) ≤ L.sc.x ^ 2 := one_le_pow₀ L.sc.one_lt_alt.le
  have h4 : (D.R.k : ℝ) ≤ (D.R.k : ℝ) ^ 2 := by nlinarith
  nlinarith
end Formalism.L2.GlobalTheoryTheory.Loss
