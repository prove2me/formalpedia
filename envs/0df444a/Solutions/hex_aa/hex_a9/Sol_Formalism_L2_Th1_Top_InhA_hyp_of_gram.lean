-- Prove2me | solution 1 for Formalism.L2.Th1.Top.InhA.hyp_of_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:11:37.25676+00:00
-- url     : https://prove2.me/submissions/91ab042a-de5e-443b-b83c-324ff299d980

import Definitions.hex_e1.hex_4b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementB
import Definitions.hex_63.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelCondition
import Definitions.hex_e8.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SecondLevelOfNorm
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_c0.hex_92.Thm_Formalism_L2_Th1_D_gramExists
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.InhA
open Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
namespace Formalism.L2.Th1.Top.InhA
theorem _root_.solution (l : ℕ) [Fact l.Prime] (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (hU : UnrOK (MaximalUnramifiedExtension l) l σ)
    (hζ : ∃ ζ : MaximalUnramifiedExtension l, IsPrimitiveRoot ζ (l ^ 2 - 1)) (E : Type) [Fintype E] [DecidableEq E] :
    ∃ f f' : E → (Bool × E) → MaximalUnramifiedExtension l, IsHypPair σ f f' := by
  obtain ⟨c, hc, hG⟩ := gramExists (MaximalUnramifiedExtension l) l σ hU hζ E
  refine ⟨fun e i => c i (false, e), fun e i => c i (true, e), fun e i => hc _ _, fun e i => hc _ _,
    ?_, ?_, ?_⟩
  · intro e e'
    have := hG (false, e') (false, e)
    simp only [ne_eq, not_true_eq_false, false_and, if_false] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro e e'
    have := hG (true, e') (true, e)
    simp only [ne_eq, not_true_eq_false, false_and, if_false] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro e e'
    have := hG (true, e') (false, e)
    have h2 : (∑ i, σ (c i (false, e)) * c i (true, e')) = ∑ k, c k (true, e') * σ (c k (false, e)) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h2, this]
    by_cases h : e = e'
    · subst h; simp
    · have h' : ¬ e' = e := fun q => h q.symm
      simp [h, h']
end Formalism.L2.Th1.Top.InhA
