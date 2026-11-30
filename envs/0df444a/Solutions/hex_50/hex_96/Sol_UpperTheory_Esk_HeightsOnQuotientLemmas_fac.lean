-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:33:39.457795+00:00
-- url     : https://prove2.me/submissions/67da7042-8bb0-4403-bb99-21d15fcdd5bf

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_f4.hex_ca.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_im_smul
import Theorems.hex_05.hex_b5.Thm_UpperTheory_Esk_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (g : GL (Fin 2) ℝ) (z : P) (a b : ℝ) :
    |(g • z).1.im| / ‖(a : ℂ) * (g • z).1 + b‖ ^ 2 =
      |g.val.det| * (|z.1.im| / ‖((a * g 0 0 + b * g 1 0 : ℝ) : ℂ) * z.1 + ((a * g 0 1 + b * g 1 1 : ℝ) : ℂ)‖ ^ 2) := by
  have h0 := den_ne g z.2
  have e : (a : ℂ) * (g • z).1 + b =
      (((a * g 0 0 + b * g 1 0 : ℝ) : ℂ) * z.1 + ((a * g 0 1 + b * g 1 1 : ℝ) : ℂ)) / den g z.1 := by
    rw [coe_smul, eq_div_iff h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0]
    simp only [num, den]
    push_cast
    ring
  have hn : 0 < ‖den g z.1‖ ^ 2 := by positivity
  rw [e, im_smul, norm_div, div_pow, abs_div, abs_mul, Complex.normSq_eq_norm_sq,
    abs_of_nonneg (sq_nonneg ‖den g z.1‖), div_div_div_cancel_right₀ hn.ne', mul_div_assoc]
end UpperTheory.Esk.HeightsOnQuotientLemmas
