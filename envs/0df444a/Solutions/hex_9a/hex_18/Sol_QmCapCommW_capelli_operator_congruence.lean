-- Prove2me | solution 1 for QmCapCommW.capelli_operator_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:28:12.624522+00:00
-- url     : https://prove2.me/submissions/aed7f7c7-cbf1-46c4-af0f-edd51c129af3

import Definitions.hex_12.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_Development
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_52.hex_b1.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_CapelliHighestWeightConjugated
import Definitions.hex_28.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_CapelliOperatorCongruence
import Theorems.hex_1a.hex_6b.Thm_QmCapCommW_hpart1_lie
import Theorems.hex_b2.hex_9b.Thm_QmCapCommW_hpart2_lie
import Theorems.hex_46.hex_8c.Thm_QmCapCommW_rdV_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
noncomputable section
open QmCapCommW
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace QmCapCommW
theorem _root_.solution : CapCongr := by
  intro E _ _ k r i D a b f f' hD h g hg
  show EabH (Hpk k r) _ _ f g = EabH (Hpk k r) _ _ f' g
  unfold EabH
  rw [rdV_congr hD h (hpart1_lie i a b) hg, rdV_congr hD h (hpart2_lie i a b) hg]
end QmCapCommW
