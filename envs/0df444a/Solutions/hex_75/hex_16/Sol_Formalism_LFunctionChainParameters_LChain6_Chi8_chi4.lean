-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LChain6.Chi8.chi4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T10:29:33.974453+00:00
-- url     : https://prove2.me/submissions/a517a1d2-5f5e-4b6c-a5cf-6faec3a10228

import Definitions.hex_f8.hex_c2.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_DzDifferentiableOn
import Definitions.hex_8c.hex_f2.Def_Formalism_SizeWindowBrackets_SlopesFromSizeAndCount
import Definitions.hex_11.hex_58.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChiEightNoRealZeroHypothesis
import Theorems.hex_aa.hex_11.Thm_Formalism_LFunctionChainParameters_LChain6_Chi8_chi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LChain6 Formalism.LFunctionChainParameters.LChain6.Chi8
open Formalism.ZF.ComplexPowerDifferenceIntegral
namespace Formalism.LFunctionChainParameters.LChain6.Chi8
theorem _root_.solution : chi ((4 : ℕ) : ZMod 8) = 0 := by
  rw [chi_apply, show ZMod.χ₈ ((4 : ℕ) : ZMod 8) = 0 by decide]; simp
end Formalism.LFunctionChainParameters.LChain6.Chi8
