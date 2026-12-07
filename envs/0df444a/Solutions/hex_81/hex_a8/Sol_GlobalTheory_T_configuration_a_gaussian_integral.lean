-- Prove2me | solution 1 for GlobalTheory.T.configuration_a_gaussian_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:06.76861+00:00
-- url     : https://prove2.me/submissions/916488fd-e782-43bb-b207-00eea7454aeb

import Mathlib
import Definitions.hex_06.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGaussianIntegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGaussianIntegralStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f9.hex_57.Thm_GlobalTheory_ThK_VacDualPart_dOp_dual_vac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.ThK.EvAt0.PolD GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), CfgA B G G₁ H H' → IsTriple B G X om om' →
    ∀ g, GaussD G.M B.emb g → ∀ (y : Fin (b + 2) → AE F E) (z : Fin (b + a') → AE F E),
      ∃ (y₁ : Fin (b + 2) → AE F E) (z₁ : Fin (b + a') → AE F E),
        dOp (coordI G.M (Matrix.vecMulVec y (incV F H'.y) + Matrix.vecMulVec (incV F H.y) (incM F H'.ι *ᵥ z))).1
          (coordI G.M (Matrix.vecMulVec y (incV F H'.y) + Matrix.vecMulVec (incV F H.y) (incM F H'.ι *ᵥ z))).2 g =
        (-Complex.I) • dOp (coordI G.M (Matrix.vecMulVec y₁ (incV F H'.x) + Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₁))).1
          (coordI G.M (Matrix.vecMulVec y₁ (incV F H'.x) + Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₁))).2 g := by
  first | exact @GlobalTheory.ThK.VacDualPart.dOp_dual_vac | exact GlobalTheory.ThK.VacDualPart.dOp_dual_vac | (intros; apply GlobalTheory.ThK.VacDualPart.dOp_dual_vac <;> assumption)
end _root_.GlobalTheory.T
