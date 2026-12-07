-- Prove2me | solution 1 for GlobalTheory.T.relIndex_ideal_smul_fractionalIdeal_eq_absNorm_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:59:50.625999+00:00
-- url     : https://prove2.me/submissions/18d67bd0-d629-4f19-b46e-e4cbf31277bc

import Mathlib
import Definitions.hex_21.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexIdealSmulFractionalIdealEqAbsNormNumberF
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexIdealSmulFractionalIdealEqAbsNormNumberFStatement
import Theorems.hex_06.hex_a9.Thm_GlobalTheory_FracIdealIndex_relIndex_smul_eq_absNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (I : Submodule (𝓞 F) F) (p : Ideal (𝓞 F)), p ≠ ⊥ → I ≠ ⊥ → (∃ c : 𝓞 F, c ≠ 0 ∧ ∀ y ∈ I, c • y ∈ (1 : Submodule (𝓞 F) F)) → (p • I).toAddSubgroup.relIndex I.toAddSubgroup = Ideal.absNorm p := by
  first | exact @GlobalTheory.FracIdealIndex.relIndex_smul_eq_absNorm | exact GlobalTheory.FracIdealIndex.relIndex_smul_eq_absNorm | (intros; apply GlobalTheory.FracIdealIndex.relIndex_smul_eq_absNorm <;> assumption)
end _root_.GlobalTheory.T
