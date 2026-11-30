-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_card_quotient_succ_d2869e8a72dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:26:32.058067+00:00
-- url     : https://prove2.me/submissions/1a19606d-9024-4c1a-9641-2669e7d2baed

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Theorems.hex_48.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_range_consZero_aaeb56001bd8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {r : ℕ} (E : Submodule (𝓞 K) (Fin (r + 1) → 𝓞 K)) :
    Nat.card ((Fin (r + 1) → 𝓞 K) ⧸ E) =
      Nat.card ((Fin r → 𝓞 K) ⧸ E.comap (consZero r)) *
        Nat.card (𝓞 K ⧸ E.map (LinearMap.proj 0)) := by
  set π : (Fin (r + 1) → 𝓞 K) →ₗ[𝓞 K] 𝓞 K := LinearMap.proj 0
  set S := E ⊔ LinearMap.ker π
  rw [← Submodule.card_quotient_mul_card_quotient S E le_sup_left]
  congr 1
  · have hS : S.map E.mkQ = LinearMap.range (E.mkQ ∘ₗ consZero r) := by
      rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, LinearMap.range_comp,
        range_consZero]
    have hker : LinearMap.ker (E.mkQ ∘ₗ consZero r) = E.comap (consZero r) := by
      ext y
      simp [Submodule.Quotient.mk_eq_zero]
    rw [hS, ← hker]
    exact Nat.card_congr (LinearMap.quotKerEquivRange _).toEquiv.symm
  · set φ := (E.map π).mkQ ∘ₗ π
    have hπ : Function.Surjective π := fun a ↦ ⟨fun _ ↦ a, rfl⟩
    have hφ : Function.Surjective φ := (Submodule.mkQ_surjective _).comp hπ
    have hker : LinearMap.ker φ = S := by
      ext x
      simp only [φ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_map, S,
        Submodule.mem_sup]
      constructor
      · rintro ⟨e, he, hex⟩
        refine ⟨e, he, x - e, ?_, add_sub_cancel _ _⟩
        show π (x - e) = 0
        rw [map_sub, hex, sub_self]
      · rintro ⟨e, he, k, hk, rfl⟩
        refine ⟨e, he, ?_⟩
        rw [map_add, LinearMap.mem_ker.mp hk, add_zero]
    rw [← hker]
    exact Nat.card_congr (φ.quotKerEquivOfSurjective hφ).toEquiv
end GroundTheory.Heights₂.Heights
