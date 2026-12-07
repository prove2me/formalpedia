-- Prove2me | solution 1 for GlobalTheory.IterBochner.integral_eq_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:19.13964+00:00
-- url     : https://prove2.me/submissions/d07de3b7-9836-40c0-96c6-e952c6f8aa14

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner
namespace GlobalTheory.IterBochner
theorem _root_.solution {Z : Type} [MeasurableSpace Z] (ν : Measure Z) (q : Z → ℂ) (hq : Measurable q)
    (hfin : ∫⁻ z, ‖q z‖ₑ ∂ν < ⊤) :
    ∫ z, q z ∂ν = (((∫⁻ z, ENNReal.ofReal (q z).re ∂ν).toReal - (∫⁻ z, ENNReal.ofReal (-(q z).re) ∂ν).toReal : ℝ) : ℂ) +
      (((∫⁻ z, ENNReal.ofReal (q z).im ∂ν).toReal - (∫⁻ z, ENNReal.ofReal (-(q z).im) ∂ν).toReal : ℝ) : ℂ) * Complex.I := by
  have hi : Integrable q ν := ⟨hq.aestronglyMeasurable, hfin⟩
  rw [← integral_re_add_im hi, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.re,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.im]
  rfl
end GlobalTheory.IterBochner
