-- Prove2me | solution 1 for LownerHeinzCore.OperatorAntitoneOnAll.operatorAntitoneOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:56.802477+00:00
-- url     : https://prove2.me/submissions/6c524b0d-a3a5-429b-9758-6a27231104ce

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
namespace OperatorAntitoneOnAll
theorem _root_.solution {s : Set ℝ} {f : ℝ → ℝ}
    (h : OperatorAntitoneOnAll.{u} s f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorAntitoneOn (𝓐 := 𝓑) s f := h
end OperatorAntitoneOnAll
end LownerHeinzCore
