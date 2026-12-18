-- Prove2me | solution 1 for GlobalTheory.ThK.thetaIntegral_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:50:18.09314+00:00
-- url     : https://prove2.me/submissions/abef996d-eaa9-4022-92b4-5b8fd4257445

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_38.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralsContinuousAutomorphicStatement
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataThetaIntegralContinuous
import Theorems.hex_a1.hex_01.Thm_GlobalTheory_T_theta_integrals_continuous_automorphic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK
namespace GlobalTheory.ThK
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    (∀ Φ ∈ PolData B G.M, Continuous (G.M.I om Φ)) ∧ ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, Continuous (G.M'.I om' Φ') := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' hT
  have h := GlobalTheory.T.theta_integrals_continuous_automorphic hK F E σ B a a' G X om om' hT
  exact ⟨fun Φ hΦ => (h.1 Φ hΦ).1, fun Φ' hΦ' => (h.2 Φ' hΦ').1⟩
end GlobalTheory.ThK
