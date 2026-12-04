-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.exists_nf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:38:01.793935+00:00
-- url     : https://prove2.me/submissions/bf9284f3-0e28-4191-b5ae-a2e33baaf4f7

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
open Formalism.L2.KerInert.AlgP
variable {W : Type} [Fintype W] [DecidableEq W]
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (T : Finset ℂ) (h : ∀ x ∈ T, x ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ ∀ x ∈ T, x ∈ M := by
  refine ⟨IntermediateField.adjoin ℚ (T : Set ℂ), ?_, fun x hx => IntermediateField.subset_adjoin ℚ _ hx⟩
  exact IntermediateField.finiteDimensional_adjoin fun x hx => (mem_algebraicClosure_iff.1 (h x hx)).isIntegral
end Formalism.L2.KerInert.AlgP
