-- Prove2me | solution 1 for KStar.Ram.mem_condDvd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:42.519958+00:00
-- url     : https://prove2.me/submissions/f30964c8-4ff7-4f40-8bb3-63f22a5e605a

import Definitions.hex_de.hex_e0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_90.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_CondDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
private theorem mem_conductorDvd_iff (m : ℕ) (ψ : DirichletCharacter ℂ N) :
    ψ ∈ condDvd N m ↔ ψ.conductor ∣ m := by
  have h1 : ψ ∈ condDvd N m ↔ ψ.FactorsThrough (Nat.gcd N m) := by
    rw [factorsThrough_iff_ker_unitsMap (Nat.gcd_dvd_left N m), condDvd, mem_annihilator_iff]
    refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
      exact h x hx
    · have := h hx
      rwa [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one] at this
  rw [h1, ← mem_conductorSet_iff, mem_conductorSet_iff_conductor_dvd _ (Nat.gcd_dvd_left N m),
    Nat.dvd_gcd_iff]
  exact ⟨fun h => h.2, fun h => ⟨ψ.conductor_dvd_level, h⟩⟩
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
namespace KStar.Ram
theorem _root_.solution (m : ℕ) (ψ : DirichletCharacter ℂ N) :
    (ψ ∈ condDvd N m ↔ ψ.conductor ∣ m) ∧ (m ∣ N → Nat.card (condDvd N m) = Nat.totient m) := by
  refine ⟨mem_conductorDvd_iff m ψ, fun hm => ?_⟩
  have : NeZero m := ⟨fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hm))⟩
  have h : condDvd N m = (changeLevel (R := ℂ) hm).range := by
    ext χ
    rw [mem_conductorDvd_iff, ← mem_conductorSet_iff_conductor_dvd _ hm, mem_conductorSet_iff,
      MonoidHom.mem_range]
    refine ⟨fun ⟨_, χ₀, h⟩ => ⟨χ₀, h.symm⟩, fun ⟨χ₀, h⟩ => ⟨hm, χ₀, h.symm⟩⟩
  rw [h, ← card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]
  exact (Nat.card_congr (MonoidHom.ofInjective (changeLevel_injective hm)).toEquiv).symm
end KStar.Ram
