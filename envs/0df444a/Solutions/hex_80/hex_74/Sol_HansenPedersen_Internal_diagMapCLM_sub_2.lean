-- Prove2me | solution 2 for HansenPedersen.Internal.diagMapCLM_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:47:34.117381+00:00
-- url     : https://prove2.me/submissions/292df85d-9de7-4aac-98a6-4bef69454597

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open HansenPedersen.Internal
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
omit [CompleteSpace K] [CompleteSpace L']
theorem solution (a₁ a₂ : K →L[ℂ] K) (b₁ b₂ : L' →L[ℂ] L') :
    diagMapCLM a₁ b₁ - diagMapCLM a₂ b₂ = diagMapCLM (a₁ - a₂) (b₁ - b₂) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
