-- Prove2me | solution 1 for Formalism.L2.S.Pv.AmpFinal.amplitude_uniform_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:46:59.684895+00:00
-- url     : https://prove2.me/submissions/3facf26c-438e-43a9-a014-3bf237133178

import Definitions.hex_0f.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpCell
import Definitions.hex_1e.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpTrans
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_6a.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpFinal
import Theorems.hex_11.hex_75.Thm_Formalism_L2_S_Pv_AmpFinal_ampUnif_of_parts
import Theorems.hex_11.hex_63.Thm_Formalism_L2_S_Pv_AmpFinal_ampOrbU_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpFinal
open Formalism.MainNotions.S.Pv.LemmaJ
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow] [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]
namespace Formalism.L2.S.Pv.AmpFinal
theorem _root_.solution (hJ : PI.BesselMapUniq.BesselMapUniq) (hKD : Formalism.MainNotions.S.Pv.AmpDD.KDense)
    (hKF : Formalism.MainNotions.S.Pv.AmpDD.AmpKF) (hRJ : RootJac) (hRH : RootHaar) (hOQ : OrbQuotEx) (hRA : RelAtPt)
    (hNZ : AmpNZ) : AmpUnif :=
  ampUnif_of_parts (ampOrbU_of hJ hKD hKF) hRJ hRH hOQ hRA hNZ
end Formalism.L2.S.Pv.AmpFinal
