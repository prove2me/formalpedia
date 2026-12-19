-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Pp.norm_Wf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:53:24.726316+00:00
-- url     : https://prove2.me/submissions/832910da-ae7f-4560-be6c-f6bcd47b9c68

import Definitions.hex_d8.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_IsotypQuot
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_91.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_IsotypicQuotients_NormWfLe
import Theorems.hex_f1.hex_48.Thm_P2M_UpperTheory_ConvolutionTheory_R2_Pp_norm___59085e7bbd24
import Theorems.hex_a3.hex_3b.Thm_GroundTheory_Global_adeleMeasure_fundamentalSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Pp
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Pp
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2.Pp
theorem _root_.solution {f : GL (Fin 2) (A F) → ℂ} {g : GL (Fin 2) (A F)} {B : ℝ} (h : ∀ b, ‖f (gl (nU b) * g)‖ ≤ B) :
    ‖Wf f g‖ ≤ B := by
  have := norm_setIntegral_le_of_norm_le_const (μ := adeleMeasure F) (s := fundamentalSet F)
    (f := fun b => f (gl (nU b) * g) * ψ b) (C := B) (by rw [adeleMeasure_fundamentalSet]; exact ENNReal.one_lt_top)
    fun b _ => by rw [norm_mul, norm_ψ, mul_one]; exact h b
  rwa [measureReal_def, adeleMeasure_fundamentalSet, ENNReal.toReal_one, mul_one] at this
end UpperTheory.ConvolutionTheory.R2.Pp
