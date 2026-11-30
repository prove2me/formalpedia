-- Prove2me | solution 1 for GlobalTheory.T.wave_integral_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:37.076856+00:00
-- url     : https://prove2.me/submissions/7e32d3e5-3775-4d5e-8cd7-aef18230f64a

import Mathlib
import Definitions.hex_27.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveIntegralIdentity
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_09.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveIntegralIdentityStatement
import Theorems.hex_a7.hex_72.Thm_GlobalTheory_CompanionTheory_KerFc_waveInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.KerFc.WaveInt := by
  first | exact @GlobalTheory.CompanionTheory.KerFc.waveInt | exact GlobalTheory.CompanionTheory.KerFc.waveInt | (intros; apply GlobalTheory.CompanionTheory.KerFc.waveInt <;> assumption)
end _root_.GlobalTheory.T
