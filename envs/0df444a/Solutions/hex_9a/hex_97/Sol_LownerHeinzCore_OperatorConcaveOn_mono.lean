-- Prove2me | solution 1 for LownerHeinzCore.OperatorConcaveOn.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:42.092372+00:00
-- url     : https://prove2.me/submissions/89cf08bc-208a-4a8f-ac1d-68645137bd1c

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit [StarOrderedRing 𝓐] [Nontrivial 𝓐]
namespace LownerHeinzCore
namespace OperatorConcaveOn
theorem _root_.solution {s t : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorConcaveOn (𝓐 := 𝓐) t f) (hst : s ⊆ t) :
    OperatorConcaveOn (𝓐 := 𝓐) s f :=
  OperatorConvexOn.mono h hst
end OperatorConcaveOn
end LownerHeinzCore
