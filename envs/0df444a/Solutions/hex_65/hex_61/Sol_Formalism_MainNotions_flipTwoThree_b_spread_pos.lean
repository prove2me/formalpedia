-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_spread_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:32.382969+00:00
-- url     : https://prove2.me/submissions/fc101c0d-176a-49ae-97a8-f12e6ff580e0

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {N : ℕ} (hN : 0 < N) (lt : DomWeight N) : (1 : ℝ) ≤ (lt.spread : ℝ) := by
  have hs : (1 : ℤ) ≤ lt.spread := by
    unfold Formalism.BasicNotions.DomWeight.spread
    rw [dif_pos hN]
    have h0 := lt.2 (show (⟨0, hN⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ from Fin.mk_le_mk.2 (Nat.zero_le _))
    omega
  exact_mod_cast hs
end Formalism.MainNotions.flipTwoThree
