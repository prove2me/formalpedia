-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.height_lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:53.256146+00:00
-- url     : https://prove2.me/submissions/f22b8758-d949-4506-8385-fda784295a03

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
import Theorems.hex_57.hex_31.Thm_GlobalTheory_CompanionTheory_TorusCh_aeval_transpose
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7c.hex_03.Thm_GlobalTheory_T_exists_cyclic_vector_of_separable
import Theorems.hex_78.hex_07.Thm_GlobalTheory_T_exists_epsilon_centralizer_bound
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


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
theorem _root_.solution {K : Type} [Field K] [NumberField K] {n : ℕ} (γ : Matrix (Fin n) (Fin n) K) (hγ : γ.charpoly.Separable)
    (e : Matrix (Fin n) (Fin n) K) (he : IsPrim γ e) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : GroundTheory.Automorphic.AdelicGLn.AdelicGL K n,
      g.val * γ.map (algebraMap K (AdeleRing (𝓞 K) K)) = γ.map (algebraMap K (AdeleRing (𝓞 K) K)) * g.val →
      ∀ s : (AdeleRing (𝓞 K) K)ˣ, (s : AdeleRing (𝓞 K) K) = (1 + e.map (algebraMap K (AdeleRing (𝓞 K) K)) * (g.val - 1)).det →
      c ≤ (GroundTheory.Global.IdeleGroup.ideleModule K s : ℝ) → ∀ x : Fin n → K, x ᵥ* e ≠ 0 →
        ε ≤ GroundTheory.Automorphic.Reduction.height g x := by
  obtain ⟨v, hv⟩ := GlobalTheory.T.exists_cyclic_vector_of_separable K n γᵀ (by rwa [Matrix.charpoly_transpose])
  refine GlobalTheory.T.exists_epsilon_centralizer_bound K n γ v (fun y => ?_) e he c hc
  obtain ⟨h, hh⟩ := hv y
  exact ⟨h, by rw [hh, aeval_transpose, Matrix.mulVec_transpose]⟩
end GlobalTheory.CompanionTheory.TorusCh
