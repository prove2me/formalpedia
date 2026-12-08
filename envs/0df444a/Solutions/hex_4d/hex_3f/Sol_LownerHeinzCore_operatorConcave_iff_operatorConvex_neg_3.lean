-- Prove2me | solution 3 for LownerHeinzCore.operatorConcave_iff_operatorConvex_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:05.673934+00:00
-- url     : https://prove2.me/submissions/f34acef6-b2d9-4360-a993-65f01035a6fb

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
