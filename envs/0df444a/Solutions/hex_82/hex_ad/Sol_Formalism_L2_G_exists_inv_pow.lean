-- Prove2me | solution 1 for Formalism.L2.G.exists_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:08:55.172071+00:00
-- url     : https://prove2.me/submissions/ed00f20a-7727-42e9-9c80-0a5434fcabbb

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
theorem solution {B L : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field L] [Algebra B L]
    [IsFractionRing B L] {π : B} (hπ : π ≠ 0) {x : L} (hx : x ∉ Set.range (algebraMap B L)) :
    ∃ (e : ℕ) (d : B), x⁻¹ ^ e = algebraMap B L (π * d) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx ⟨0, by simp⟩
  have hbL : algebraMap B L b ≠ 0 := by simpa using hb'
  have haL : algebraMap B L a ≠ 0 := by simpa using ha
  obtain ⟨c, hc⟩ : ∃ c, b = a * c := by
    rcases ValuationRing.dvd_total a b with h | h
    · exact h
    · obtain ⟨c, hc⟩ := h
      exact absurd ⟨c, by
        rw [eq_div_iff hbL, ← map_mul, mul_comm, ← hc]⟩ hx
  have hinv : (algebraMap B L a / algebraMap B L b)⁻¹ = algebraMap B L c := by
    rw [inv_div, hc, map_mul]
    field_simp
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    exact hb' hc
  have hcnu : ¬ IsUnit c := by
    intro hu
    apply hx
    refine ⟨↑hu.unit⁻¹, ?_⟩
    have h1 : algebraMap B L c * algebraMap B L (↑hu.unit⁻¹) = 1 := by
      rw [← map_mul]
      have : c * ↑hu.unit⁻¹ = 1 := hu.mul_val_inv
      rw [this, map_one]
    have h2 : algebraMap B L (↑hu.unit⁻¹) = (algebraMap B L c)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, ← hinv, inv_inv]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, u, hπ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ hϖ
  obtain ⟨m, v, hcv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
  have hm : m ≠ 0 := by
    rintro rfl
    apply hcnu
    rw [hcv]
    simp
  refine ⟨n, ↑u⁻¹ * ↑v ^ n * ϖ ^ (m * n - n), ?_⟩
  rw [hinv, ← map_pow]
  congr 1
  have hle : n ≤ m * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm)
  have hp : ϖ ^ (m * n) = ϖ ^ n * ϖ ^ (m * n - n) := by rw [← pow_add]; congr 1; omega
  rw [hcv, hπ, mul_pow, ← pow_mul, hp]
  have : ((u⁻¹ : Bˣ) : B) * u = 1 := by simp
  calc (v : B) ^ n * (ϖ ^ n * ϖ ^ (m * n - n))
      = (↑u * ϖ ^ n) * (↑u⁻¹ * ↑v ^ n * ϖ ^ (m * n - n)) := by
        calc _ = (1 * ((v : B) ^ n * (ϖ ^ n * ϖ ^ (m * n - n)))) := by ring
          _ = _ := by rw [← this]; ring
