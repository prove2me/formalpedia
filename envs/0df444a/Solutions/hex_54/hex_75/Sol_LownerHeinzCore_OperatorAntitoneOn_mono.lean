-- Prove2me | solution 1 for LownerHeinzCore.OperatorAntitoneOn.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:15.761366+00:00
-- url     : https://prove2.me/submissions/7eb4f56b-985e-404c-8e6d-13bda29906b2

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
omit [StarOrderedRing 𝓐] [Nontrivial 𝓐]
namespace LownerHeinzCore
namespace OperatorAntitoneOn
theorem _root_.solution {s t : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorAntitoneOn (𝓐 := 𝓐) t f) (hst : s ⊆ t) :
    OperatorAntitoneOn (𝓐 := 𝓐) s f :=
  fun _ _ hA0 hB0 hBA hsA hsB ↦ h hA0 hB0 hBA (hsA.trans hst) (hsB.trans hst)
end OperatorAntitoneOn
end LownerHeinzCore
