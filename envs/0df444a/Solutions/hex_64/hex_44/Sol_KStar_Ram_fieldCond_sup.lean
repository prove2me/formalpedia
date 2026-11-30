-- Prove2me | solution 1 for KStar.Ram.fieldCond_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:35:20.252324+00:00
-- url     : https://prove2.me/submissions/7f164967-8d22-4829-9fed-8808305ecbcf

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
private theorem fieldConductor_dvd_iff (X : Subgroup (DirichletCharacter ℂ N)) (m : ℕ) :
    fieldCond X ∣ m ↔ X ≤ condDvd N m := by
  rw [fieldCond, Finset.lcm_dvd_iff]
  refine ⟨fun h ψ hψ => (mem_conductorDvd_iff m ψ).2 (h ψ ?_), fun h ψ hψ =>
    (mem_conductorDvd_iff m ψ).1 (h ?_)⟩
  · simpa using hψ
  · simpa using hψ
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N]
namespace KStar.Ram
theorem _root_.solution (X Y : Subgroup (DirichletCharacter ℂ N)) (χ : DirichletCharacter ℂ N) :
    fieldCond (X ⊔ Y) = Nat.lcm (fieldCond X) (fieldCond Y) ∧
      fieldCond (Subgroup.zpowers χ) = χ.conductor ∧
      ∀ m, fieldCond X ∣ m ↔ X ≤ condDvd N m := by
  refine ⟨?_, ?_, fieldConductor_dvd_iff X⟩
  · refine Nat.dvd_antisymm ?_ ?_
    · rw [fieldConductor_dvd_iff, sup_le_iff, ← fieldConductor_dvd_iff, ← fieldConductor_dvd_iff]
      exact ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
    · rw [Nat.lcm_dvd_iff, fieldConductor_dvd_iff, fieldConductor_dvd_iff, ← sup_le_iff,
        ← fieldConductor_dvd_iff]
  · refine Nat.dvd_antisymm ?_ ?_
    · rw [fieldConductor_dvd_iff, Subgroup.zpowers_le, mem_conductorDvd_iff]
    · rw [← mem_conductorDvd_iff, ← Subgroup.zpowers_le, ← fieldConductor_dvd_iff]
end KStar.Ram
