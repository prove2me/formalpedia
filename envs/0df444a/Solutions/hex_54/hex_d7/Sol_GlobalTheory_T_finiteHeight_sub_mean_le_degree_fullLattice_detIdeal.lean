-- Prove2me | solution 1 for GlobalTheory.T.finiteHeight_sub_mean_le_degree_fullLattice_detIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:13:52.351051+00:00
-- url     : https://prove2.me/submissions/10b5dcc6-e7b8-4694-8c62-b5a90c6c9e33

import Mathlib
import Definitions.hex_fc.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHeightSubMeanLeDegreeFullLatticeDetIdeal
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_9c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHeightSubMeanLeDegreeFullLatticeDetIdealStatement
import Theorems.hex_6e.hex_ce.Thm_GlobalTheory_HSShort_DetIdeal_finPart_sub_mean_le_deg
import Theorems.hex_34.hex_17.Thm_GlobalTheory_HilbertSamuel_Data_ShortFamily_mean
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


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
theorem _root_.solution : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (nm : HermFam F V) (M : Submodule (𝓞 F) V) (d : ℕ) (b : Module.Basis (Fin d) F V), IsFull M → ∀ (τ : Type) (g : MvPolynomial τ F), g ≠ 0 → (∀ m, coeff m g ∈ Submodule.span (𝓞 F) {y | ∃ v : Fin d → V, (∀ i, v i ∈ M) ∧ y = b.det v}) → finPart g - mean F (fun σ => Real.log (nm.gram σ b).det.re) / 2 ≤ deg nm M := by
  first | exact @GlobalTheory.HSShort.DetIdeal.finPart_sub_mean_le_deg | exact GlobalTheory.HSShort.DetIdeal.finPart_sub_mean_le_deg | (intros; apply GlobalTheory.HSShort.DetIdeal.finPart_sub_mean_le_deg <;> assumption)
end _root_.GlobalTheory.T
