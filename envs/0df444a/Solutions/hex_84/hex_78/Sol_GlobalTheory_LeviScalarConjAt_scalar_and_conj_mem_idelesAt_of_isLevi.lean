-- Prove2me | solution 1 for GlobalTheory.LeviScalarConjAt.scalar_and_conj_mem_idelesAt_of_isLevi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:42.912145+00:00
-- url     : https://prove2.me/submissions/9c76dc60-3037-416b-90b7-ac293dd32a57

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarMemIdelesAtOfIsLevi
import Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusMemIdelesAtPlace
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_ee.Thm_GlobalTheory_LeviScalarAt_scalar_mem_idelesAt_of_isLevi
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3d.hex_f2.Thm_GlobalTheory_ThK_mem_idelesAt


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
open GlobalTheory GlobalTheory.LeviScalarConjAt
namespace GlobalTheory.LeviScalarConjAt
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ (v : Pl F) t (h₁ : UA σ G₁.W.J) m, IsLevi H' t h₁ m → m ∈ UAt σ G.W (evFin F v) →
      t ∈ idelesAt E (evFin F v) ∧ Units.map (cA σ : AE F E →* AE F E) t ∈ idelesAt E (evFin F v) := by
  intro F E _ _ _ _ _ σ B b a' G G₁ H H' hC v t h₁ m hL hm
  have ht : t ∈ idelesAt E (evFin F v) :=
    GlobalTheory.LeviScalarAt.scalar_mem_idelesAt_of_isLevi B H' 0 (b + 1) hC.hH' v t h₁ m hL hm
  refine ⟨ht, ?_⟩
  rw [mem_idelesAt] at ht ⊢
  intro u hu
  have e : ((Units.map (cA σ : AE F E →* AE F E) t : (AE F E)ˣ) : AE F E) - 1 = cA σ ((t : AE F E) - 1) := by
    rw [Units.coe_map, map_sub, map_one]
    rfl
  rw [e, ← map_smul, ht u hu, map_zero]
end GlobalTheory.LeviScalarConjAt
