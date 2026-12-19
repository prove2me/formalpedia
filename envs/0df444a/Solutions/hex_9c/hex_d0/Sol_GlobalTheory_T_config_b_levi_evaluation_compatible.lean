-- Prove2me | solution 1 for GlobalTheory.T.config_b_levi_evaluation_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T13:28:48.696777+00:00
-- url     : https://prove2.me/submissions/e1b36f06-dbe2-4b3b-916d-a19e21224be7

import Mathlib
import Definitions.hex_04.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviEvaluationCompatible
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_60.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviEvaluationCompatibleStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ec.hex_70.Thm_GlobalTheory_ThK_LeviEqvB_levi_eqv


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
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
      ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
      ∀ h₁ m, IsLevi H' 1 h₁ m → ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))),
        e' (om' (1, m) Ψ) = om₁' (1, h₁) (e' Ψ) := by
  first | exact @GlobalTheory.ThK.LeviEqvB.levi_eqv | exact GlobalTheory.ThK.LeviEqvB.levi_eqv | (intros; apply GlobalTheory.ThK.LeviEqvB.levi_eqv <;> assumption)
end _root_.GlobalTheory.T
