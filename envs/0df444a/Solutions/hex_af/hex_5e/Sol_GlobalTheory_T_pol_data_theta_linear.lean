-- Prove2me | solution 1 for GlobalTheory.T.pol_data_theta_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:39:33.842092+00:00
-- url     : https://prove2.me/submissions/f663cfea-f827-488b-a0e8-56e2f526630d

import Mathlib
import Definitions.hex_52.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinear
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_e1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaLinearStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_5c.hex_aa.Thm_GlobalTheory_ThKLinT_thetaIntegral_linear_of_triple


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
      ∃ L : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) →ₗ[ℂ] (UA σ G.W.J → ℂ),
        ∀ Φ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), L Φ = G.M'.I om' Φ := by
  first | exact @GlobalTheory.ThKLinT.thetaIntegral_linear_of_triple | exact GlobalTheory.ThKLinT.thetaIntegral_linear_of_triple | (intros; apply GlobalTheory.ThKLinT.thetaIntegral_linear_of_triple <;> assumption)
end _root_.GlobalTheory.T
