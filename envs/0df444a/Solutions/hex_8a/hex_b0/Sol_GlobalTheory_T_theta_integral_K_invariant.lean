-- Prove2me | solution 1 for GlobalTheory.T.theta_integral_K_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:14:41.464236+00:00
-- url     : https://prove2.me/submissions/ca6a1307-3065-4487-8f58-f9925b38c6de

import Mathlib
import Definitions.hex_87.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralKInvariant
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_2f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralKInvariantStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_96.hex_ac.Thm_GlobalTheory_ThetaIntegralInv_thetaIntegral_small_translate_kinf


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
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ g ∈ KInf σ G.V' B.emb, ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, G.M'.I om' (om' (g, 1) Φ) = G.M'.I om' Φ := by
  first | exact @GlobalTheory.ThetaIntegralInv.thetaIntegral_small_translate_kinf | exact GlobalTheory.ThetaIntegralInv.thetaIntegral_small_translate_kinf | (intros; apply GlobalTheory.ThetaIntegralInv.thetaIntegral_small_translate_kinf <;> assumption)
end _root_.GlobalTheory.T
