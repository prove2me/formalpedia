-- Prove2me | solution 1 for GlobalTheory.T.config_a_triple_seesaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:34.703118+00:00
-- url     : https://prove2.me/submissions/23d7c812-daa9-420e-ae1d-4e95c489a5c0

import Mathlib
import Definitions.hex_b3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleSeesaw
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleSeesawStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_71.Thm_GlobalTheory_MixedLagrA_lagrangian_isoA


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
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∃ L : Submodule F ((Fin (b + 2) × Fin (b + 2 + a') → F) × (Fin (b + 2) × Fin (b + 2 + a') → F)), (∀ p ∈ L, ∀ q ∈ L, p.1 ⬝ᵥ q.2 = q.1 ⬝ᵥ p.2) ∧
      Module.finrank F L = Fintype.card (Fin (b + 2) × Fin (b + 2 + a')) ∧
      ∀ (t : AF F), ∀ w ∈ L, ∃ u₁ ∈ iso0 (F := F) (b + 2) H', ∃ u₂ ∈ {u : Matrix (Fin (b + 2)) (Fin (b + 2 + a')) (AE F E) | ∃ y, u = Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ y)},
        ∃ z : Matrix (Fin b) (Fin (b + a')) (AE F E), (G₁.M.co.e z).1 = 0 ∧ ∀ φ : Fn F (b + 2) (b + 2 + a'),
          schr B.ψ (t • ((fun i => algebraMap F (AF F) (w.1 i)), (fun i => algebraMap F (AF F) (w.2 i)))) φ =
            G.M.co.rho B.ψ u₁ (G.M.co.rho B.ψ u₂ (G.M.co.rho B.ψ (incM F H.ι * z * (incM F H'.ι)ᵀ) φ)) := by
  first | exact @GlobalTheory.MixedLagrA.lagrangian_isoA | exact GlobalTheory.MixedLagrA.lagrangian_isoA | (intros; apply GlobalTheory.MixedLagrA.lagrangian_isoA <;> assumption)
end _root_.GlobalTheory.T
