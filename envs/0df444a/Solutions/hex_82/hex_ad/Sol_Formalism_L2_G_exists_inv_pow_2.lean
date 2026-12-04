-- Prove2me | solution 2 for Formalism.L2.G.exists_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:43.176663+00:00
-- url     : https://prove2.me/submissions/b0ff0145-bc48-48dd-b0e1-eb5a1efd627d

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable (n : ℕ)
variable {p n}
namespace Formalism.L2.G
theorem _root_.solution {B L : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field L] [Algebra B L]
    [IsFractionRing B L] {π : B} (hπ : π ≠ 0) {x : L} (hx : x ∉ Set.range (algebraMap B L)) :
    ∃ (e : ℕ) (d : B), x⁻¹ ^ e = algebraMap B L (π * d) := by
  have hx0 : x ≠ 0 := fun h => hx ⟨0, by rw [h, map_zero]⟩
  obtain ⟨y, hy⟩ : ∃ y : B, algebraMap B L y = x⁻¹ := by
    rcases ValuationRing.isInteger_or_isInteger B x with h | h
    · obtain ⟨z, hz⟩ := RingHom.mem_rangeS.1 h
      exact absurd ⟨z, hz⟩ hx
    · exact RingHom.mem_rangeS.1 h
  have hyu : ¬ IsUnit y := by
    rintro ⟨u, rfl⟩
    apply hx
    refine ⟨↑u⁻¹, ?_⟩
    rw [← inv_inv x, ← hy]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact inv_ne_zero hx0 hy.symm
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hϖ
  obtain ⟨m, u', hu'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ hϖ
  have hk : k ≠ 0 := by
    rintro rfl
    apply hyu
    rw [hu, pow_zero, mul_one]
    exact u.isUnit
  have hdvd : π ∣ y ^ m := by
    rw [hu', hu, mul_pow]
    refine (Units.mul_left_dvd).2 (Dvd.dvd.mul_left ?_ _)
    rw [← pow_mul]
    exact pow_dvd_pow ϖ (by nlinarith [Nat.pos_of_ne_zero hk])
  obtain ⟨d, hd⟩ := hdvd
  exact ⟨m, d, by rw [← hd, map_pow, hy]⟩
end Formalism.L2.G
