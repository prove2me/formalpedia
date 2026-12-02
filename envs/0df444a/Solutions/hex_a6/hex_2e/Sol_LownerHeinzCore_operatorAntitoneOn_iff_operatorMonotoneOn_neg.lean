-- Prove2me | solution 1 for LownerHeinzCore.operatorAntitoneOn_iff_operatorMonotoneOn_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:58.874813+00:00
-- url     : https://prove2.me/submissions/ea8ad8db-ffd1-4152-a9da-d35806314981

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit [Nontrivial 𝓐]
namespace LownerHeinzCore
theorem _root_.solution (s : Set ℝ) (f : ℝ → ℝ) :
    OperatorAntitoneOn (𝓐 := 𝓐) s f ↔ OperatorMonotoneOn (𝓐 := 𝓐) s (fun x ↦ -f x) := by
  constructor
  · intro h A B hA0 hB0 hBA hsA hsB
    simpa [cfcR, cfc_neg] using neg_le_neg (h hA0 hB0 hBA hsA hsB)
  · intro h A B hA0 hB0 hBA hsA hsB
    have h' : -cfcR f B ≤ -cfcR f A := by
      simpa [cfcR, cfc_neg] using h hA0 hB0 hBA hsA hsB
    exact neg_le_neg_iff.mp h'
end LownerHeinzCore
