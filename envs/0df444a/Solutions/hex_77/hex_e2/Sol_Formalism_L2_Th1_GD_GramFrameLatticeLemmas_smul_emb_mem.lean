-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramFrameLatticeLemmas.smul_emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:19.06914+00:00
-- url     : https://prove2.me/submissions/8ae23391-b706-4451-b53b-b2a889e72beb

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_05.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_QuadraticSemicharactersOfProductThetaMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom slice)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le normZ_one)
open Formalism.L2.Th1.GD.GramFrameLatticeLemmas
namespace Formalism.L2.Th1.GD.GramFrameLatticeLemmas
theorem _root_.solution {L : PeriodPair} {n : Type} {Λ : AddSubgroup (n → ℂ)} {v : n → ℂ} (hv : InMul L Λ v) (b : Fin 4)
    {ω : ℂ} (hω : ω ∈ L.lattice) : ω • emb b v ∈ pow4 Λ := by
  show ∀ a, slice a (ω • emb b v) ∈ Λ
  intro a
  by_cases hab : a = b
  · subst hab
    have h1 : slice a (ω • emb a v) = ω • v := by
      ext i
      simp [slice, emb]
    rw [h1]
    exact hv ω hω
  · have h1 : slice a (ω • emb b v) = 0 := by
      ext i
      simp [slice, emb, hab]
    rw [h1]
    exact Λ.zero_mem
end Formalism.L2.Th1.GD.GramFrameLatticeLemmas
