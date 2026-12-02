-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.unitaryConjStarAlgHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:49.221373+00:00
-- url     : https://prove2.me/submissions/2003f606-fb96-40a3-8603-e0555ba2dc80

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero



set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
variable {K : Type*}
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
omit [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution (U : unitary (L K)) (A : L K) :
    unitaryConjStarAlgHom U A = star (↑U : L K) * A * (↑U : L K) := by
  simp [unitaryConjStarAlgHom]
end HansenPedersen.ConvexityCharacterization
