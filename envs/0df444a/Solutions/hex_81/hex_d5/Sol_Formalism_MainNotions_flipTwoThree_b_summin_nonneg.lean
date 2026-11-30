-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_summin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:34.234058+00:00
-- url     : https://prove2.me/submissions/27a2220b-e627-44da-9702-1fa24f62c980

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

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
open Formalism.HermitianLattices.TraceIntegrality Formalism.LogVandermondeBounds.flipTwoThree
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {n : ℕ} (lam : Fin (n + 1) → ℤ) (nu : Fin n → ℤ) (h : Formalism.LogVandermondeBounds.flipTwoThree.Interlace lam nu) :
    (0 : ℝ) ≤ ∑ i, ((min (len lam i) (B0 lam nu) : ℤ) : ℝ) := by
  have hB : 0 ≤ B0 lam nu := Finset.sum_nonneg fun i _ => by have := (h.2 i).1; omega
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : 0 ≤ len lam i := by have := h.2 i; unfold len; omega
  exact_mod_cast le_min h1 hB
end Formalism.MainNotions.flipTwoThree
