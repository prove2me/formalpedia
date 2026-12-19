-- Prove2me | solution 1 for GlobalTheory.T.theta_triple_period_identity_case_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:27:39.863747+00:00
-- url     : https://prove2.me/submissions/c8961f51-1bb2-4195-965b-be94f2eecc62

import Mathlib
import Definitions.hex_0b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTriplePeriodIdentityCaseB
import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTriplePeriodIdentityCaseBStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d2.hex_be.Thm_GlobalTheory_ThK_InfB_levi_cone_law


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ t g₀ m, IsLevi (W₁ := G₁.V') H t g₀ m → m ∈ UAt σ G.V' (evI F) → g₀ ∈ UAt σ G₁.V' (evI F) →
    ∀ (s : (AE F E)ˣ) (f : SInf F (Fin (b + 2) × Fin (a + (b + 2)))),
      ei' (locOpInf (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' s))) (locOpInf (om' (m, 1)) f)) =
        fac X.ν (((a + (b + 2) : ℕ) : ℝ) / 2) t •
          locOpInf (om₁' (g₀, 1)) (ei' (locOpInf (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' (t * s)))) f)) := by
  first | exact @GlobalTheory.ThK.InfB.levi_cone_law | exact GlobalTheory.ThK.InfB.levi_cone_law | (intros; apply GlobalTheory.ThK.InfB.levi_cone_law <;> assumption)
end _root_.GlobalTheory.T
