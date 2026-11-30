-- Prove2me | solution 1 for GlobalTheory.DoublingVanish.integrable_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:39:50.069214+00:00
-- url     : https://prove2.me/submissions/045f6c04-5399-49c4-9b1c-af0ad7403407

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishes
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_34.hex_d0.Thm_GlobalTheory_HolDS_InU_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
open GlobalTheory GlobalTheory.DoublingVanish
variable {p q : ℕ} {T : GrpData p q}
namespace GlobalTheory.DoublingVanish
theorem _root_.solution (σ : URep T) (a b : σ.H) {f : T.G → ℂ} (hf : Integrable f T.haar) :
    Integrable (fun g => inner ℂ a (σ.π g b) * star (f g)) T.haar := by
  refine Integrable.mono' (hf.norm.const_mul (‖a‖ * ‖b‖)) ?_ ?_
  · exact ((continuous_const.inner (σ.cont b)).aestronglyMeasurable).mul
      (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  · refine ae_of_all _ fun g => ?_
    rw [norm_mul, norm_star]
    have h1 : ‖inner ℂ a (σ.π g b)‖ ≤ ‖a‖ * ‖b‖ := by
      calc ‖inner ℂ a (σ.π g b)‖ ≤ ‖a‖ * ‖σ.π g b‖ := norm_inner_le_norm _ _
        _ = ‖a‖ * ‖b‖ := by rw [σ.isom]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
end GlobalTheory.DoublingVanish
