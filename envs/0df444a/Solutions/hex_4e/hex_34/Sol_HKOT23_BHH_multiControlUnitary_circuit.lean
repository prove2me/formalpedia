-- Prove2me | solution 1 for HKOT23.BHH.multiControlUnitary_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:52.068431+00:00
-- url     : https://prove2.me/submissions/95af3094-b72a-4e40-a475-9beec02154f2

import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_4b.hex_b2.Thm_HKOT23_BHH_generated_small_gate_circuit
import Theorems.hex_3d.hex_57.Thm_HKOT23_BHH_multiControlUnitary_mem_smallGate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution (n : ℕ) (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ c : Circuit QuantumLTF.Membership.gates12 (n+1),c.unitary=(HKOT23.BHH.multiControlUnitary n U).val :=
  HKOT23.BHH.generated_small_gate_circuit _ (HKOT23.BHH.multiControlUnitary_mem_smallGate n U)
