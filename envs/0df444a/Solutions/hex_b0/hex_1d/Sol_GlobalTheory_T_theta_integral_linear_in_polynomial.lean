-- Prove2me | solution 1 for GlobalTheory.T.theta_integral_linear_in_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:23:23.295577+00:00
-- url     : https://prove2.me/submissions/43bb0b93-a5fb-4356-8399-58caddf6a13b

import Mathlib
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomial
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_9a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomialStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ed.hex_1b.Thm_GlobalTheory_ThK_LinMapV_exists_linearMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    GlobalTheory.ThK.KP → IsTriple B G X om om' →
      ∃ L : GlobalTheory.ThK.PolData B G.M →ₗ[ℂ] (UA σ G.W.J → ℂ), ∀ Φ : GlobalTheory.ThK.PolData B G.M, L Φ = G.M.I om Φ := by
  first | exact @GlobalTheory.ThK.LinMapV.exists_linearMap | exact GlobalTheory.ThK.LinMapV.exists_linearMap | (intros; apply GlobalTheory.ThK.LinMapV.exists_linearMap <;> assumption)
end _root_.GlobalTheory.T
