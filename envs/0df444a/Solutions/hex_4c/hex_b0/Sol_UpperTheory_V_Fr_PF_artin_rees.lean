-- Prove2me | solution 1 for UpperTheory.V.Fr.PF.artin_rees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:37:38.273463+00:00
-- url     : https://prove2.me/submissions/2f9d04c7-a03f-4846-8a38-3d4ee7a9aae0

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
namespace UpperTheory.V.Fr.PF
theorem _root_.solution {G C K : Type} [TopologicalSpace G] [CommRing C] [IsNoetherianRing C] [Field K] [Algebra C K]
    (I : Ideal C) (N : Submodule C K) {y : K} (hy : y ≠ 0)
    (hN : ∀ x ∈ N, ∃ c, algebraMap C K c = y * x) (f : G → K) (hf : ∀ g, f g ∈ N) (c : G → C) (hc : AdicCont I c)
    (hcf : ∀ g, algebraMap C K (c g) = y * f g) :
    N.FG ∧ ∀ m : ℕ, IsLocallyConstant fun g => (I ^ m • N).mkQ (f g) := by
  let θ : C →ₗ[C] K := (LinearMap.mulLeft C y⁻¹).comp (Algebra.linearMap C K)
  have hθ : ∀ a x, algebraMap C K a = y * x → θ a = x := fun a x h => by
    show y⁻¹ * algebraMap C K a = x
    rw [h, inv_mul_cancel_left₀ hy]
  let J : Submodule C C := N.comap θ
  have hJ : J.map θ = N := Submodule.map_comap_eq_self fun x hx => by
    obtain ⟨a, ha⟩ := hN x hx
    exact ⟨a, hθ a x ha⟩
  refine ⟨hJ ▸ (IsNoetherian.noetherian J).map θ, fun m => ?_⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I J
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (hc (m + k)) g] with h hh
  have h1 : c h - c g ∈ I ^ (m + k) := Ideal.Quotient.eq.1 hh
  have h2 : θ (c h - c g) = f h - f g := by rw [map_sub, hθ _ _ (hcf h), hθ _ _ (hcf g)]
  have h3 : c h - c g ∈ (I ^ (m + k) • ⊤ : Submodule C C) ⊓ J :=
    ⟨by simpa using h1, show θ _ ∈ N from h2 ▸ sub_mem (hf h) (hf g)⟩
  rw [hk _ (Nat.le_add_left k m), Nat.add_sub_cancel] at h3
  have h4 := Submodule.mem_map_of_mem (f := θ) (Submodule.smul_mono (le_refl (I ^ m)) inf_le_right h3)
  rw [Submodule.map_smul'', hJ, h2] at h4
  exact (Submodule.Quotient.eq _).2 h4
end UpperTheory.V.Fr.PF
