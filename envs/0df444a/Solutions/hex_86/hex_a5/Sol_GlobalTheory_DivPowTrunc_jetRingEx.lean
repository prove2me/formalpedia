-- Prove2me | solution 1 for GlobalTheory.DivPowTrunc.jetRingEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:51.494513+00:00
-- url     : https://prove2.me/submissions/bd2e7555-5a1d-457e-a777-ccbfb09838eb

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_43.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpowMemPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.Cris GlobalTheory.LatJet
open scoped Classical
namespace GlobalTheory.DivPowTrunc
theorem _root_.solution : GlobalTheory.LatJet.JetRingEx :=
  fun R _ _ _ I _ n => ⟨GlobalTheory.DivPowTrunc.jetRing R I n⟩
end GlobalTheory.DivPowTrunc
