-- Prove2me | solution 1 for GlobalTheory.PlaneLeviHermAt.exists_isLevi_herm_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:51.150978+00:00
-- url     : https://prove2.me/submissions/0bafdcbb-9dc1-4b71-a490-70220fa2bb9b

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_61.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementLocalIdeleExists
import Theorems.hex_1d.hex_43.Thm_GlobalTheory_PlaneLeviHermAt_eq_conj
import Theorems.hex_c5.hex_c5.Thm_GlobalTheory_PlaneLeviHermAt_frame_inv
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_e8.hex_54.Thm_GlobalTheory_AdelicLatMove_frame_inv
import Theorems.hex_40.hex_d0.Thm_GlobalTheory_LeviElem_levi_exists
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_d5.hex_1d.Thm_GlobalTheory_PlaneLeviAt_at_blkT
import Theorems.hex_0a.hex_2c.Thm_GlobalTheory_PlaneLeviAt_at_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one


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
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviHermAt
open GlobalTheory.LeviElem
namespace GlobalTheory.PlaneLeviHermAt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ v : Pl F,
    ∃ m : (AE F E)ˣ → UA σ G.V.J, ∀ t ∈ idelesAt E (evFin F v),
      IsLevi H t (1 : UA σ G₁.V.J) (m t) ∧ m t ∈ UAt σ G.V (evFin F v) := by
  intro F E _ _ _ _ _ σ B b a' G G₁ H H' hC X om om' om₁ om₁' hT hT₁ v
  obtain ⟨m0, hm0⟩ := levi_exists F E σ B b a' G G₁ H H' hC hT.base hT.geo hT₁.geo
  obtain ⟨Q, hPQ⟩ := frame_inv σ B G G₁ H hT.base hT.geo hT₁.geo hC.hH
  refine ⟨fun t => m0 t 1, fun t ht => ⟨hm0 t 1, ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := hm0 t 1
  have h3' : mat (m0 t 1) * incM F H.ι = incM F H.ι := by
    rw [h3, GlobalTheory.StabHaar.mat_one, Matrix.mul_one]
  have e := eq_conj (incM F H.ι) (incV F H.x) (incV F H.y) _ rfl Q hPQ (mat (m0 t 1)) t.1 (cA σ (t⁻¹).1) h1 h2 h3'
  show At (evFin F v) (mat (m0 t 1) - 1)
  have e' : mat (m0 t 1) - 1 = (Matrix.fromCols (incM F H.ι) (cols2 (incV F H.x) (incV F H.y)) :
      Matrix (Fin (b + 2)) (Fin b ⊕ Fin 2) (AE F E)) *
      (GlobalTheory.PlaneLeviAt.blkT σ t (1 : Matrix (Fin b) (Fin b) (AE F E)) - 1) * Q := by
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ]; rfl
  rw [e']
  refine GlobalTheory.PlaneLeviAt.at_mul _ _ _ _ (GlobalTheory.PlaneLeviAt.at_blkT _ σ t _ ht ?_)
  intro u _
  rw [sub_self, smul_zero]
end GlobalTheory.PlaneLeviHermAt
