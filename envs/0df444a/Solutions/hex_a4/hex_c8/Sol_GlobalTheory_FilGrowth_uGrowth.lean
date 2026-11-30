-- Prove2me | solution 1 for GlobalTheory.FilGrowth.uGrowth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:53:00.787643+00:00
-- url     : https://prove2.me/submissions/c6b49d00-4015-4d49-8ef2-7f1ce734a0d3

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_e8.hex_00.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SumOfSquaresIdentityHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Theorems.hex_f8.hex_7b.Thm_GlobalTheory_FilGrowth_weight_le_of_mem_wtSpan
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_FilGrowth_pfil_le_wtSpan
import Theorems.hex_92.hex_24.Thm_Formalism_REAL_casOnCyc
import Theorems.hex_2f.hex_b6.Thm_Formalism_REAL_glRel_kRel
import Theorems.hex_34.hex_fa.Thm_Formalism_REAL_isUnitary_kUnit
import Theorems.hex_34.hex_dd.Thm_Formalism_REAL_kCasBound
import Theorems.hex_11.hex_e6.Thm_Formalism_REAL_pfilFacts
import Theorems.hex_19.hex_25.Thm_Formalism_REAL_sumOfSquaresIdentity_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FilGrowth
namespace GlobalTheory.FilGrowth
theorem _root_.solution : UGrowth := by
  intro V _ _ n ε E μ c u hE hU hu hc hfd j x hx
  have hK := isUnitary_kUnit ε E hU
  obtain ⟨-, -, hst, -, hcyc, -, hfin⟩ := pfilFacts V n ε E u hE
  have hb := kCasBound V n ε E (pfil ε E u j) (Real.sqrt (ckv ε μ) + j) (hfin hfd j)
    (glRel_kRel ε E hE) hK (hst j) (by positivity)
    (fun ν y hy hy0 hν a => weight_le_of_mem_wtSpan hK (pfil_le_wtSpan hE hK hu j hy) hy0 hν a) x hx
  have hcas := casOnCyc V n E c u hE hc x (hcyc j hx)
  have hs := congrArg Complex.re (sumOfSquaresIdentity_holds V n ε E x hU)
  rw [Complex.ofReal_re, LinearMap.sub_apply, hcas, two_smul, LinearMap.add_apply, inner_sub_right,
    inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at hs
  have h2 : ((c : ℂ) * ((‖x‖ : ℂ)) ^ 2).re = c * ‖x‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.sub_re, Complex.add_re] at hs
  have h3 : ((c : ℂ) * (RCLike.ofReal ‖x‖ : ℂ) ^ 2).re = c * ‖x‖ ^ 2 := h2
  rw [h3] at hs
  rw [hs]
  have h4 : -c * ‖x‖ ^ 2 ≤ |c| * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le_abs c) (by positivity)
  linarith
end GlobalTheory.FilGrowth
