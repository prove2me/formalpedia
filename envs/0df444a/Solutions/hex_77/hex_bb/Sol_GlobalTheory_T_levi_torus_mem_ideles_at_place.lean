-- Prove2me | solution 1 for GlobalTheory.T.levi_torus_mem_ideles_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:17:18.284784+00:00
-- url     : https://prove2.me/submissions/f319b5dd-5160-47f6-9858-d6e37a28384e

import Mathlib
import Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusMemIdelesAtPlace
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_f0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusMemIdelesAtPlaceStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_84.hex_78.Thm_GlobalTheory_LeviScalarConjAt_scalar_and_conj_mem_idelesAt_of_isLevi
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (v : Pl F) t (h₁ : UA σ G₁.W.J) m, IsLevi H' t h₁ m → m ∈ UAt σ G.W (evFin F v) →
      t ∈ idelesAt E (evFin F v) ∧ Units.map (cA σ : AE F E →* AE F E) t ∈ idelesAt E (evFin F v) := by
  first | exact @GlobalTheory.LeviScalarConjAt.scalar_and_conj_mem_idelesAt_of_isLevi | exact GlobalTheory.LeviScalarConjAt.scalar_and_conj_mem_idelesAt_of_isLevi | (intros; apply GlobalTheory.LeviScalarConjAt.scalar_and_conj_mem_idelesAt_of_isLevi <;> assumption)
end _root_.GlobalTheory.T
