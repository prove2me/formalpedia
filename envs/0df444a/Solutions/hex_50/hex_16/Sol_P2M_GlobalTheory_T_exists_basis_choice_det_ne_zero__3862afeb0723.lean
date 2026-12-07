-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_basis_choice_det_ne_zero__3862afeb0723
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:59:58.815154+00:00
-- url     : https://prove2.me/submissions/152a4b8e-2404-418b-a854-3dd0f1fa13c9

import Mathlib
import Definitions.hex_31.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisChoiceDetNeZero
import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_86.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisChoiceDetNeZeroStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_ad.hex_99.Thm_GlobalTheory_exists_basis_choice_det_ne_zero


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
theorem _root_.solution : ∀ (F E A A' : Type) [Field F] [Field E] [Algebra F E] [AddCommGroup A] [Module F A] [AddCommGroup A'] [Module E A'] (ι : A →ₛₗ[algebraMap F E] A') (V : Submodule F A) (r δ : ℕ) (bb : Module.Basis (Fin r) F V) (res : A' →ₗ[E] (Fin δ → E)), (Submodule.span E (ι '' (V : Set A))).map res = ⊤ → ∃ σ : Fin δ → Fin r, (Matrix.of fun p' p => res (ι (bb (σ p))) p').det ≠ 0 := by
  first | exact @GlobalTheory.exists_basis_choice_det_ne_zero | exact GlobalTheory.exists_basis_choice_det_ne_zero | (intros; apply GlobalTheory.exists_basis_choice_det_ne_zero <;> assumption)
end _root_.GlobalTheory.T
