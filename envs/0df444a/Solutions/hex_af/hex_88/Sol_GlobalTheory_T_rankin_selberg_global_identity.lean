-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_global_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:12:39.595084+00:00
-- url     : https://prove2.me/submissions/9face4a9-e0e1-4d59-b637-fdaa56c267b7

import Mathlib
import Definitions.hex_54.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGlobalIdentity
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGlobalIdentityStatement
import Theorems.hex_9f.hex_7c.Thm_GlobalTheory_CompanionTheory_RankinSelberg_globalIdentity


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.A1 → Ad3.R.G0 → Ad3.R.G2a → Ad3.R.G4 → Ad3.R.G5 → Ad3.R.GS → Ad3.R.FT → Ad3.R.F2 → Ad3.R.F5 → Ad3.R.F6 → Ad3.R.ConstantTermVanishingAlt → Ad3.R.E6 → Ad3.R.G6 → Ad3.R.X0 := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelberg.globalIdentity | exact GlobalTheory.CompanionTheory.RankinSelberg.globalIdentity | (intros; apply GlobalTheory.CompanionTheory.RankinSelberg.globalIdentity <;> assumption)
end _root_.GlobalTheory.T
