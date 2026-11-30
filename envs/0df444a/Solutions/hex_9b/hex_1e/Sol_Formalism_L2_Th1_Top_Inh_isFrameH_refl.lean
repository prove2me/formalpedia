-- Prove2me | solution 1 for Formalism.L2.Th1.Top.Inh.isFrameH_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:57:59.249635+00:00
-- url     : https://prove2.me/submissions/9a90ceb5-0603-4e53-8df1-8dc1099ec78b

import Definitions.hex_a3.hex_85.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelConditionEquivalent
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_d3.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_FourthPowerStandardLattice
import Theorems.hex_d2.hex_75.Thm_Formalism_L2_Th1_Top_Inh_unitary_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.Inh
open Formalism.L2.Th1.D
open Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual)
namespace Formalism.L2.Th1.Top.Inh
theorem _root_.solution {l : ℕ} [Fact l.Prime] (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (ι : ℂ ≃+* ℂ_[l]) {n : Type} [Fintype n]
    [DecidableEq n] :
    IsFrameH σ ι (LinearEquiv.refl ℂ (Fin 4 × n → ℂ)) (1 : Matrix (Fin 4 × n) (Fin 4 × n) (MaximalUnramifiedExtension l))
      (1 : Matrix n n ℂ_[l]) := by
  refine ⟨unitary_one σ, fun i' i w => ?_⟩
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.one_apply_eq, one_mul, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    by_cases hw : w = (i', i)
    · subst hw; simp
    · rw [Matrix.one_apply_ne (Ne.symm hw), Pi.single_eq_of_ne (Ne.symm hw)]
      simp
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h
end Formalism.L2.Th1.Top.Inh
