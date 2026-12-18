-- Prove2me | solution 1 for GlobalTheory.T.continuous_left_invariant_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:24:23.013485+00:00
-- url     : https://prove2.me/submissions/9e25de1c-3d22-40b0-b0a3-b7a1d114cd7f

import Mathlib
import Definitions.hex_63.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantTheta
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantThetaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fa.hex_0a.Thm_GlobalTheory_ThetaIntCont_continuous_and_invariant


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ Φ ∈ PolData B G.M,
      Continuous (G.M.I om Φ) ∧ ∀ γ ∈ ratU σ G.W.J, ∀ h, G.M.I om Φ (γ * h) = G.M.I om Φ h := by
  first | exact @GlobalTheory.ThetaIntCont.continuous_and_invariant | exact GlobalTheory.ThetaIntCont.continuous_and_invariant | (intros; apply GlobalTheory.ThetaIntCont.continuous_and_invariant <;> assumption)
end _root_.GlobalTheory.T
