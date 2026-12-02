-- Prove2me | solution 1 for LownerHeinzCore.Spectral.operatorConvexOn_one_div_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:52.688829+00:00
-- url     : https://prove2.me/submissions/e3db0ed9-89cb-4852-968b-50f305380b9f

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_e9.hex_9d.Thm_LownerHeinzCore_Spectral_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_1d.hex_ae.Thm_LownerHeinzCore_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_d6.hex_c7.Thm_LownerHeinzCore_operatorConvexOn_one_div_Ioi

attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_one_div_le_cfcR_one_div_of_le

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33
namespace LownerHeinzCore.Spectral
theorem _root_.solution :
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ 1 / x) := by
  simpa using (LownerHeinzCore.operatorConvexOn_one_div_Ioi (𝓐 := 𝓐))
end LownerHeinzCore.Spectral
