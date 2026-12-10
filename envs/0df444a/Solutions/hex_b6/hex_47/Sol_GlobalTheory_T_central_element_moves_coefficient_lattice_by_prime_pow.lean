-- Prove2me | solution 1 for GlobalTheory.T.central_element_moves_coefficient_lattice_by_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T15:18:08.692612+00:00
-- url     : https://prove2.me/submissions/fbeae30b-8ca4-4d45-99f8-10e0d1c142ea

import Mathlib
import Definitions.hex_e2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementMovesCoefficientLatticeByPrimePow
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_4e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementMovesCoefficientLatticeByPrimePowStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_2a.hex_32.Thm_GlobalTheory_CentralLattice_centLat
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CentLat := by
  first | exact @GlobalTheory.CentralLattice.centLat | exact GlobalTheory.CentralLattice.centLat | (intros; apply GlobalTheory.CentralLattice.centLat <;> assumption)
end _root_.GlobalTheory.T
