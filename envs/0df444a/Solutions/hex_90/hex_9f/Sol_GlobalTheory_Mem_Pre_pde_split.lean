-- Prove2me | solution 1 for GlobalTheory.Mem.Pre.pde_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:57:19.175132+00:00
-- url     : https://prove2.me/submissions/ba01eafb-0e4a-43a7-90c9-cdd2a4d3d1a3

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Theorems.hex_73.hex_d8.Thm_GlobalTheory_Mem_Pre_level_split_E
import Theorems.hex_ba.hex_5c.Thm_GlobalTheory_HostSplit_ncard_placesOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory.Mem.Pre
variable (B : Pre)
namespace GlobalTheory.Mem.Pre
theorem _root_.solution :
    (Ideal.primesOver (Ideal.span {(B.host.pde : ℤ)}) (𝓞 B.host.E)).ncard = Module.finrank ℚ B.host.E ∧
    (Ideal.primesOver (Ideal.span {(B.host.pde' : ℤ)}) (𝓞 B.host.E)).ncard = Module.finrank ℚ B.host.E := by
  constructor
  · rw [← GlobalTheory.HostSplit.ncard_placesOver _ B.host.pde_prime]
    exact B.level_split_E _ B.host.pde_level.1
  · rw [← GlobalTheory.HostSplit.ncard_placesOver _ B.host.pde'_prime]
    exact B.level_split_E _ B.host.pde_level.2
end GlobalTheory.Mem.Pre
