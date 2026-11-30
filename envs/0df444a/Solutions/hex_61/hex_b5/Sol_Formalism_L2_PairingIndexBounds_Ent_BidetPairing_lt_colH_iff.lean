-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.lt_colH_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:53:22.970178+00:00
-- url     : https://prove2.me/submissions/c4039d2b-4385-4306-99af-bc1652b44225

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_a5.hex_c3.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_colH_ge
import Theorems.hex_06.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_colH_le_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {n : ℕ} {ν : Fin n → ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent.BidetPairing
theorem _root_.solution (hν : Antitone ν) (k : ℕ) (t : Fin n) : t.val < colH ν k ↔ k < ν t := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have := colH_le_of hν t h'
    omega
  · intro h
    have := colH_ge hν t h
    omega
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
