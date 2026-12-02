-- Prove2me | solution 1 for LownerHeinzCore.OperatorConvex.zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:37.957203+00:00
-- url     : https://prove2.me/submissions/1f1fde10-ea5d-44f3-b4c2-c1eb7c6cd233

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy

set_option autoImplicit true
open CFC
open LownerHeinzCore
universe u
open scoped ComplexOrder
namespace LownerHeinzCore
namespace OperatorConvex
theorem _root_.solution
    {𝓐 : Type u} [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] :
    OperatorConvex (𝓐 := 𝓐) (0 : ℝ → ℝ) := by
  intro A B t _ _
  simp [cfcR]
end OperatorConvex
end LownerHeinzCore
