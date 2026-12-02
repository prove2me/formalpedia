-- Prove2me | solution 1 for LownerHeinzCore.operatorConcave_iff_operatorConvex_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:37.120018+00:00
-- url     : https://prove2.me/submissions/469d2785-2b23-43e9-ad9d-05b0bebeb0df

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
theorem _root_.solution (f : ℝ → ℝ) :
    OperatorConcave (𝓐 := 𝓐) f ↔ OperatorConvex (𝓐 := 𝓐) (fun x ↦ -f x) :=
  Iff.rfl
end LownerHeinzCore
