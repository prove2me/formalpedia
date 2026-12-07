-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_TorusCh_exists_idem__150759c38955
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:31:40.28495+00:00
-- url     : https://prove2.me/submissions/9ba790d0-d650-4750-a5a2-f410282c6c72

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_b5.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSdot
import Definitions.hex_5d.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparableStatement
import Definitions.hex_d3.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteOfCommuteCyclicMatrixStatement
import Definitions.hex_94.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutePolynomialOfMemCentralizerStatement
import Definitions.hex_0e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolynomialProjectionInvariantStatement
import Definitions.hex_74.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveIdempotentsSeparatingStatement
import Definitions.hex_bc.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLatticeDecompositionStatement
import Definitions.hex_f7.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvolutionAdjoinNormStatement
import Definitions.hex_ea.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeIsotropicIffInvolutionMulZeroStatement
import Definitions.hex_86.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LambdaInvolutionNegStatement
import Definitions.hex_70.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeMulIdempotentRangeStatement
import Definitions.hex_10.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsEqLogIdeleModuleStatement
import Definitions.hex_2b.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnLambdaSubgroupStatement
import Definitions.hex_57.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBoundStatement
import Definitions.hex_b2.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReductionStatement
import Definitions.hex_ba.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AevalTranspose
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7c.hex_03.Thm_GlobalTheory_T_exists_cyclic_vector_of_separable
import Theorems.hex_7f.hex_a0.Thm_GlobalTheory_T_exists_polynomial_projection_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TorusCh
theorem _root_.solution {K : Type} [Field K] {n : ℕ} (γ : Matrix (Fin n) (Fin n) K) (hγ : γ.charpoly.Separable)
    (W : Submodule K (Fin n → K)) (hW : W.map (Matrix.toLin' γ) ≤ W) :
    ∃ π, IsPol γ π ∧ π * π = π ∧ LinearMap.range (Matrix.toLin' π) = W := by
  obtain ⟨v, hv⟩ := GlobalTheory.T.exists_cyclic_vector_of_separable K n γ hγ
  exact GlobalTheory.T.exists_polynomial_projection_invariant K n γ v hγ hv W hW
end GlobalTheory.CompanionTheory.TorusCh
