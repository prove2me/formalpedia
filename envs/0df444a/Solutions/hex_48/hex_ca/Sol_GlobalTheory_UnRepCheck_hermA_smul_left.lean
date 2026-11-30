-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.hermA_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:04.577027+00:00
-- url     : https://prove2.me/submissions/e914f131-935b-4df8-a665-74787ad9be76

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl
import Theorems.hex_9d.hex_a1.Thm_GlobalTheory_UnRepCheck_hermA_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]
namespace GlobalTheory.UnRepCheck
theorem _root_.solution (c : E ≃ₐ[F] E) {n : ℕ} (G : Matrix (Fin n) (Fin n) E) (a : RA F E)
    (x y : Fin n → RA F E) : hermA c G (a • x) y = a * hermA c G x y := by
  simp only [hermA_eq, smul_dotProduct, smul_eq_mul]
end GlobalTheory.UnRepCheck
