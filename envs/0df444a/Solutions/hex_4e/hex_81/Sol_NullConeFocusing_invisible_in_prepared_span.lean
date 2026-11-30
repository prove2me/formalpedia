-- Prove2me | solution 1 for NullConeFocusing.invisible_in_prepared_span
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:00:14.37606+00:00
-- url     : https://prove2.me/submissions/96c870f0-6c1a-488c-bc62-0545b7975c45

import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter
open scoped Topology

namespace NullConeFocusing
open Filter
open scoped Topology
noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- For a finite output, an invisible vector in the physical space implies
an exactly invisible vector already in the dense linear span of open sources. -/
theorem checked_invisible_in_prepared_span (sources : Submodule ℂ H) (dense : Dense (sources : Set H))
    (L : H →ₗ[ℂ] V) (witness : ∃ x, x ≠ 0 ∧ L x = 0) :
    ∃ x ∈ sources, x ≠ 0 ∧ L x = 0 := by
  classical
  by_contra miss
  have inj : Function.Injective (L.comp sources.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    exact miss ⟨x.val, x.property, fun h => hn (Subtype.ext h), hx⟩
  let : FiniteDimensional ℂ sources := FiniteDimensional.of_injective (L.comp sources.subtype) inj
  obtain ⟨x, hn, hx⟩ := witness
  have mem : x ∈ closure (sources : Set H) := dense x
  rw [sources.closed_of_finiteDimensional.closure_eq] at mem
  exact miss ⟨x, mem, hn, hx⟩

end
end NullConeFocusing

theorem solution {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]  (sources : Submodule ℂ H) (dense : Dense (sources : Set H))
    (L : H →ₗ[ℂ] V) (witness : ∃ x, x ≠ 0 ∧ L x = 0) :
    ∃ x ∈ sources, x ≠ 0 ∧ L x = 0 := by
  exact NullConeFocusing.checked_invisible_in_prepared_span sources dense L witness
