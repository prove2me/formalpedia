-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pd_bp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:37.526229+00:00
-- url     : https://prove2.me/submissions/13374f31-adcc-4b3f-8a7c-9b28316cb8e5

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_95.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_a
import Theorems.hex_b4.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_Xp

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
theorem _root_.solution (tie : ParTie P L K C bo Cr) : P.bp = L.sc.b' := by
  have h1 := pd_a tie
  have h2 := pd_Xp tie
  unfold Par.a at h1
  unfold Par.Xp at h2
  unfold Par.bp bpTx Scale.b'; rw [h1, h2]
end Formalism.L2.GlobalTheoryTheory.Loss
