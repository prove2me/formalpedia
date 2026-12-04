-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsCountBase.splits_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:23:33.006378+00:00
-- url     : https://prove2.me/submissions/c355ea1d-a512-4f81-b7d7-1ec35248fb1a

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_ec.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsCountBase
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_d0.Thm_Formalism_L2_SG_ThmSOwn_splitsCompl_of_equiv
import Theorems.hex_03.hex_93.Thm_Formalism_MainNotions_BridgeLemma_image_plOver
import Theorems.hex_37.hex_a1.Thm_Formalism_MainNotions_BridgeLemma_injOn_asIdeal
import Theorems.hex_0d.hex_0f.Thm_Formalism_MainNotions_BridgeLemma_span_isMaximal
import Theorems.hex_8c.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_span_ne_bot
import Theorems.hex_58.hex_70.Thm_Formalism_MainNotions_S_splitsCompl_of_ncard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsCountBase
open Finset Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf
variable {D : D7} (X : HidaSetting D)
open Formalism.MainNotions.BridgeLemma NumberField
namespace Formalism.L2.SG.Pf.AllRowsCountBase
theorem _root_.solution (k : Fin 2) : SplitsCompl X.B.I.E (D.host.g k) := by
  have hp := D.host.g_prime k
  have := span_isMaximal hp
  have hspl := splitsCompl_of_ncard D.host.E (D.host.g k) hp (by
    rw [← IsDedekindDomain.coe_primesOverFinset (span_ne_bot hp) (𝓞 D.host.E), ← image_plOver _ hp,
      (injOn_asIdeal _ _).ncard_image]
    exact D.nd.g_split k)
  exact Formalism.L2.SG.ThmSOwn.splitsCompl_of_equiv X.ιE hspl
end Formalism.L2.SG.Pf.AllRowsCountBase
