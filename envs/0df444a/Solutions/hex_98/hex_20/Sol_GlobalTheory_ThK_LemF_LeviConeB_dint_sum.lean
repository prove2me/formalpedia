-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.LeviConeB.dint_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:39:45.142743+00:00
-- url     : https://prove2.me/submissions/701b230e-ed36-4c68-9c4a-e0774290a870

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_7f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsECAUnits
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarMemIdelesAtOfIsLevi
import Definitions.hex_6f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEmbeddingCharacterInverse
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_2f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLocalPartTripleIdentityStatement
import Definitions.hex_4a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentity
import Theorems.hex_ce.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul_const
import Theorems.hex_d6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul_const
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_53.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.LeviConeB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.LemF.LeviConeB
theorem _root_.solution {A C : Type} [MeasurableSpace A] [MeasurableSpace C] (μK : Measure A) (μ : Measure C) {N : ℕ}
    (cf : Fin N → A → C → ℂ) (w : Fin N → ℂ) (hc1 : ∀ i k, Integrable (cf i k) μ)
    (hc2 : ∀ i, Integrable (fun k => ∫ l, cf i k l ∂μ) μK) :
    ∫ k, ∫ l, ∑ i, cf i k l * w i ∂μ ∂μK = ∑ i, (∫ k, ∫ l, cf i k l ∂μ ∂μK) * w i := by
  have e : ∀ k, ∫ l, ∑ i, cf i k l * w i ∂μ = ∑ i, (∫ l, cf i k l ∂μ) * w i := fun k => by
    rw [integral_finset_sum _ (fun i _ => (hc1 i k).mul_const _)]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => (hc2 i).mul_const _)]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
end GlobalTheory.ThK.LemF.LeviConeB
