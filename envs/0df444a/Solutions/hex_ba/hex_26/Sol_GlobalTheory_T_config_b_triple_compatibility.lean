-- Prove2me | solution 1 for GlobalTheory.T.config_b_triple_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T18:43:13.675981+00:00
-- url     : https://prove2.me/submissions/da8101ce-019c-40c6-8438-25a150cdec0e

import Mathlib
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibility
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompatibilityStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b3.hex_64.Thm_GlobalTheory_ThK_stepB_anisotropic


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
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)) (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), CfgB B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → G.p = 0 →
    ∀ e, IsEv B G.M G₁.M 1 H'.ι (iso0 a H') e → ∀ Φ ∈ PolData B G.M, G.M.I om Φ = 0 → G₁.M.I om₁ (e Φ) = 0 := by
  first | exact @GlobalTheory.ThK.stepB_anisotropic | exact GlobalTheory.ThK.stepB_anisotropic | (intros; apply GlobalTheory.ThK.stepB_anisotropic <;> assumption)
end _root_.GlobalTheory.T
