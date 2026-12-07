-- Prove2me | solution 1 for GlobalTheory.T.finsum_log_gaussAbs_le_fractionalIdeal_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:04:59.144272+00:00
-- url     : https://prove2.me/submissions/042c3522-1fd1-4275-aee8-983ae1dfdf53

import Mathlib
import Definitions.hex_98.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogGaussAbsLeFractionalIdealIndex
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_17.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLogGaussAbsLeFractionalIdealIndexStatement
import Theorems.hex_ab.hex_a1.Thm_GlobalTheory_GaussFrac_finsum_log_gaussAbs_le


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
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (τ : Type) (g : MvPolynomial τ F), g ≠ 0 → ∀ (I : Submodule (𝓞 F) F) (δ : F), δ ≠ 0 → 1 ≤ I → (∃ c : 𝓞 F, c ≠ 0 ∧ ∀ y ∈ I, c • y ∈ (1 : Submodule (𝓞 F) F)) → (∀ m, coeff m g / δ ∈ I) → ∑ᶠ q : FinitePlace F, Real.log (gaussAbs q g) ≤ Real.log ((1 : Submodule (𝓞 F) F).toAddSubgroup.relIndex I.toAddSubgroup) + ∑ᶠ q : FinitePlace F, Real.log (q δ) := by
  first | exact @GlobalTheory.GaussFrac.finsum_log_gaussAbs_le | exact GlobalTheory.GaussFrac.finsum_log_gaussAbs_le | (intros; apply GlobalTheory.GaussFrac.finsum_log_gaussAbs_le <;> assumption)
end _root_.GlobalTheory.T
