-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRk1Bound.vecMul_vecMul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:59:38.791331+00:00
-- url     : https://prove2.me/submissions/b701e506-bb17-4dfa-acb8-2d891074f606

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Bound
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.EisRk1Bound
theorem _root_.solution (x : Fin 2 → 𝔸[K]) (h : GL (Fin 2) 𝔸[K]) :
    (x ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[K])) ᵥ*
      ((h⁻¹ : GL (Fin 2) 𝔸[K]) : Matrix (Fin 2) (Fin 2) 𝔸[K]) = x := by
  rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
end GlobalTheory.CompanionTheory.EisRk1Bound
