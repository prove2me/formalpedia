-- Prove2me | solution 1 for GlobalTheory.T.levi_action_local_good_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:52:55.843675+00:00
-- url     : https://prove2.me/submissions/94f8b69a-bd4e-4765-b58b-0948f9f5a4b7

import Mathlib
import Definitions.hex_34.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviActionLocalGoodPlace
import Mathlib
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_20.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviActionLocalGoodPlaceStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e7.hex_81.Thm_GlobalTheory_JacquetLevi_transport
import Theorems.hex_c8.hex_31.Thm_GlobalTheory_StepData_HasTypes_transport
import Theorems.hex_28.hex_b3.Thm_GlobalTheory_VolTransport_transport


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
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ v, X.Good v → ∀ (t : (AE F E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' t 1 m → m ∈ UAt σ G.W (evFin F v) → ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ ψ ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ ψ' ∈ SB (Fin a × Fin (a + a') → Fv F v), φ - ψ - ψ' ∈ GlobalTheory.JacquetLine.jacKer om H' v → ∀ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v), Acts (evFin F v) (om (1, m)) φ φ₁ → ∃ ψ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v), ∃ ψ₁' ∈ SB (Fin a × Fin (a + a') → Fv F v), Acts (evFin F v) (om (1, m)) ψ ψ₁ ∧ Acts (evFin F v) (om (1, m)) ψ' ψ₁' ∧ φ₁ - ψ₁ - ψ₁' ∈ GlobalTheory.JacquetLine.jacKer om H' v := by
  first | exact @GlobalTheory.JacquetLevi.transport | exact GlobalTheory.JacquetLevi.transport | (intros; apply GlobalTheory.JacquetLevi.transport <;> assumption)
end _root_.GlobalTheory.T
