-- Prove2me | solution 2 for Formalism.L2.KerInert.AlgP.prodFn_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:11.098785+00:00
-- url     : https://prove2.me/submissions/3acfda70-d133-4295-b340-b7387692409c

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_85.hex_f4.Thm_Formalism_L2_KerInert_AlgP_coefInMv_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
theorem _root_.solution (f : W → ℂ → ℂ) (hf : ∀ w, Differentiable ℂ (f w)) :
    AnalyticOnNhd ℂ (Formalism.L2.Th1.H.prodFn f) Set.univ := by
  have h := coefInMv_prod (fun (b : W) (z : W → ℂ) => f b (z b))
    (fun b z _ => AnalyticAt.comp (g := f b) (f := fun y : W → ℂ => y b) ((hf b).analyticAt (z b))
      ((ContinuousLinearMap.proj b : (W → ℂ) →L[ℂ] ℂ).analyticAt z)) ⊤
    (fun b ν => IntermediateField.mem_top)
  exact h.2
end Formalism.L2.KerInert.AlgP
