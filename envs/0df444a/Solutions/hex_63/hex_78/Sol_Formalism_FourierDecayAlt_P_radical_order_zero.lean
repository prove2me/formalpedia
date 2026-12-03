-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.radical_order_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:46:12.450087+00:00
-- url     : https://prove2.me/submissions/e8513971-6256-4699-bf5b-e660af624ad5

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_d5.hex_24.Thm_Formalism_FourierDecayAlt_P_nf_radOrder0_of_radRed
import Theorems.hex_5c.hex_dc.Thm_Formalism_FourierDecayAlt_P_radical_reduction_injective
import Theorems.hex_d0.hex_0b.Thm_Formalism_FourierDecayAlt_P_radical_reduction_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.NF.RadOrder0 :=
  nf_radOrder0_of_radRed radical_reduction_mem radical_reduction_injective
end Formalism.FourierDecayAlt.P
