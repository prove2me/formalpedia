-- Prove2me | solution 2 for GlobalTheory.HeisLineF.symplOF_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:15:35.530865+00:00
-- url     : https://prove2.me/submissions/c5cd54c4-65d1-4549-9471-f9fb5ec291cf

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_61.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCMRealLineAddNoPhase
import Theorems.hex_9c.hex_13.Thm_GlobalTheory_HeisLineF_cAF_incAF
import Theorems.hex_c3.hex_c9.Thm_GlobalTheory_HeisLineF_trace_cAF
import Theorems.hex_e7.hex_74.Thm_GlobalTheory_HeisLineF_hOF_herm
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HeisLineF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E)
namespace GlobalTheory.HeisLineF
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hS : IsHermND σ JS) (hT : IsHermND σ JT) (ξ₀ : E) (hξ : σ ξ₀ = -ξ₀)
    (x y : WOF F E nS nT) : symplOF σ JS JT ξ₀ y x = -symplOF σ JS JT ξ₀ x y := by
  unfold symplOF
  rw [← trace_cAF σ hσ (incAF F E ξ₀ * hOF σ JS JT x y), map_mul (cAF σ), cAF_incAF, hξ, hOF_herm σ JS JT hσ hS hT,
    map_neg, neg_mul, map_neg, neg_neg]
end GlobalTheory.HeisLineF
