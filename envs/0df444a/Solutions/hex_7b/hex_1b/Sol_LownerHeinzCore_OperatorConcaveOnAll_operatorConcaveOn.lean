-- Prove2me | solution 1 for LownerHeinzCore.OperatorConcaveOnAll.operatorConcaveOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:41:21.339154+00:00
-- url     : https://prove2.me/submissions/8b59e63b-05d3-49a0-8cb4-c0dbe894ea0f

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
omit 𝓐 [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐]
namespace LownerHeinzCore
namespace OperatorConcaveOnAll
theorem _root_.solution {s : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorConcaveOnAll.{u} s f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorConcaveOn (𝓐 := 𝓑) s f := h
end OperatorConcaveOnAll
end LownerHeinzCore
