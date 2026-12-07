-- Prove2me | solution 2 for LownerHeinzCore.operatorConcave_iff_operatorConvex_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:57.684515+00:00
-- url     : https://prove2.me/submissions/4a1ba40a-09d6-421c-a30a-6caef872eb62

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
theorem solution (f : ℝ → ℝ) :
    OperatorConcave (𝓐 := 𝓐) f ↔ OperatorConvex (𝓐 := 𝓐) (fun x ↦ -f x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
