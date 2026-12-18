-- Prove2me | solution 1 for GlobalTheory.T.theta_integral_linear_in_polynomial_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:19:12.263746+00:00
-- url     : https://prove2.me/submissions/9f5f14d6-223e-4182-9d79-25e56f429ca1

import Mathlib
import Definitions.hex_64.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomialDatum
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomialDatumStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_91.hex_f2.Thm_GlobalTheory_ThK_ThetaLin_I_lin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, ∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, ∀ r : ℂ,
      G.M.I om (r • Φ + Ψ) = r • G.M.I om Φ + G.M.I om Ψ := by
  first | exact @GlobalTheory.ThK.ThetaLin.I_lin | exact GlobalTheory.ThK.ThetaLin.I_lin | (intros; apply GlobalTheory.ThK.ThetaLin.I_lin <;> assumption)
end _root_.GlobalTheory.T
