-- Prove2me | solution 1 for LownerHeinzCore.Spectral.operatorConcaveOn_neg_rpow_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:48:00.740058+00:00
-- url     : https://prove2.me/submissions/1c4cb95a-ee0d-4f2d-9b95-cc8f32dd9a96

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_e9.hex_9d.Thm_LownerHeinzCore_Spectral_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_3b.hex_4a.Thm_LownerHeinzCore_Spectral_cfcR_one_div_add_le_cfcR_one_div_add_of_le
import Theorems.hex_cf.hex_49.Thm_LownerHeinzCore_Spectral_cfcR_ratio_add_le_cfcR_ratio_add_of_le
import Theorems.hex_4f.hex_80.Thm_LownerHeinzCore_Spectral_cfcR_rpow_le_cfcR_rpow_of_le
import Theorems.hex_80.hex_41.Thm_LownerHeinzCore_Spectral_cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
import Theorems.hex_a7.hex_f5.Thm_LownerHeinzCore_cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
import Theorems.hex_61.hex_3f.Thm_LownerHeinzCore_cfcR_one_div_add_le_cfcR_one_div_add_of_le
import Theorems.hex_1d.hex_ae.Thm_LownerHeinzCore_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_b1.hex_c8.Thm_LownerHeinzCore_cfcR_ratio_add_le_cfcR_ratio_add_of_le
import Theorems.hex_66.hex_5c.Thm_LownerHeinzCore_cfcR_rpow_le_cfcR_rpow_of_le
import Theorems.hex_fd.hex_4b.Thm_LownerHeinzCore_operatorConcaveOn_neg_rpow_Ioi

attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_one_div_le_cfcR_one_div_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_one_div_add_le_cfcR_one_div_add_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_ratio_add_le_cfcR_ratio_add_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_rpow_le_cfcR_rpow_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le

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
theorem _root_.solution : ∀ p ∈ Set.Icc (-1 : ℝ) 0,
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ -(x ^ p)) := by
  intro p hp
  simpa using (LownerHeinzCore.operatorConcaveOn_neg_rpow_Ioi (𝓐 := 𝓐) p hp)
end LownerHeinzCore.Spectral
