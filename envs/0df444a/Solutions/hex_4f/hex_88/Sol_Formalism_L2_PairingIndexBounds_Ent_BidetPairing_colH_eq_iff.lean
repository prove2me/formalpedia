-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.colH_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:22.666741+00:00
-- url     : https://prove2.me/submissions/c52e1129-2b0c-4c23-95f8-4a4ccea109d9

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_61.hex_b5.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_lt_colH_iff
import Theorems.hex_f1.hex_f5.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_succ_lt_colH_iff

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
theorem _root_.solution (hν : Antitone ν) (k : ℕ) (s : Fin n) : colH ν k = s.val + 1 ↔ nuNext ν s ≤ k ∧ k < ν s := by
  have h1 := lt_colH_iff hν k s
  have h2 := succ_lt_colH_iff hν k s
  constructor
  · intro h
    refine ⟨?_, h1.1 (by omega)⟩
    by_contra h'
    push Not at h'
    have := h2.2 h'
    omega
  · rintro ⟨ha, hb⟩
    have := h1.2 hb
    have : ¬ (s.val + 1 < colH ν k) := fun h' => by have := h2.1 h'; omega
    omega
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
