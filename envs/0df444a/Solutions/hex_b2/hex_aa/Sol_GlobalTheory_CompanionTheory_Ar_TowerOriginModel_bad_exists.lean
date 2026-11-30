-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOriginModel.bad_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:14.049986+00:00
-- url     : https://prove2.me/submissions/43f0423c-d760-4526-8e2e-683c6e7bf8d6

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_21.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BadExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOriginModel
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.TowerOriginModel
theorem _root_.solution (l : Tor.Level H) : ∃ bad : Finset ℕ, 2 ∈ bad ∧
    ∀ r : ℕ, r ∈ bad ↔ r.Prime ∧ (r : ℤ) ∣ 2 * discr E * l.M' := by
  have hM : l.M' ≠ 0 := Nat.lcm_ne_zero (by have := l.three_le; omega) l.A_pos.ne'
  have hne : (2 * discr E * (l.M' : ℤ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (NumberField.discr_ne_zero E)) (by exact_mod_cast hM)
  refine ⟨(2 * discr E * (l.M' : ℤ)).natAbs.primeFactors, ?_, ?_⟩
  · rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, Int.natAbs_ne_zero.mpr hne⟩
    rw [← Int.natCast_dvd]
    exact ⟨discr E * (l.M' : ℤ), by push_cast; ring⟩
  · intro r
    rw [Nat.mem_primeFactors, Int.natCast_dvd]
    constructor
    · rintro ⟨hp, hd, -⟩
      exact ⟨hp, hd⟩
    · rintro ⟨hp, hd⟩
      exact ⟨hp, hd, Int.natAbs_ne_zero.mpr hne⟩
end GlobalTheory.CompanionTheory.Ar.TowerOriginModel
