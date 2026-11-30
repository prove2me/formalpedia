-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:22.591129+00:00
-- url     : https://prove2.me/submissions/aac3130b-60f0-40f7-bc8b-b54e8f674d89

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_4b.hex_89.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_eq
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_86.hex_00.Thm_Formalism_L2_Th1_H_Tri_tripleSum_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution (σ : V →+ V) (hσσ : ∀ x, σ (σ x) = x) (hσH : ∀ x y, H (σ x) (σ y) = H x y)
    (hσα : ∀ x, α (σ x) = α x) (hσ1 : ∀ x ∈ Λ₁, σ x ∈ Λ₁) (A₂ A₃ : Finset V) :
    tripleSum H α Λ₁ (A₂.image σ) (A₃.image σ) = tripleSum H α Λ₁ A₂ A₃ := by
  have hinj : ∀ A : Finset V, Set.InjOn σ ↑A := fun A x _ y _ h => by rw [← hσσ x, h, hσσ]
  rw [tripleSum_eq, tripleSum_eq, Finset.sum_image (hinj A₃)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_image (hinj A₂)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hc : σ z + σ y ∈ Λ₁ ↔ z + y ∈ Λ₁ := by
    rw [← map_add]
    exact ⟨fun h => by have := hσ1 _ h; rwa [hσσ] at this, fun h => hσ1 _ h⟩
  unfold tf
  by_cases h : z + y ∈ Λ₁
  · rw [if_pos (hc.2 h), if_pos h]
    unfold psiT altE
    rw [← map_add, hσα, hσα, hσα, hσH]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]
end Formalism.L2.PairingIndexBounds.Eq.Mu
