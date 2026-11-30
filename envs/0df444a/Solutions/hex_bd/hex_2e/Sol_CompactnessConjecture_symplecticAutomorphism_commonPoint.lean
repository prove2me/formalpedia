-- Prove2me | solution 1 for CompactnessConjecture.symplecticAutomorphism_commonPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:02.568649+00:00
-- url     : https://prove2.me/submissions/cb6635d3-c5d6-4b05-9968-1334e0f908d0

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
import Theorems.hex_f1.hex_70.Thm_CompactnessConjecture_symplecticAutomorphism_incidence_iff

set_option autoImplicit true
open CompactnessConjecture
noncomputable section
open SimpleGraph
variable (K : Type*) [Field K] [CharP K 2] [Finite K]
omit [CharP K 2] [Finite K]
namespace CompactnessConjecture
theorem _root_.solution
    (e : SymplecticAutomorphism K)
    (L M : SymplecticLine K)
    (hpoint : ∃ p : SymplecticPoint K,
      p.1 ≤ L.1 ∧ p.1 ≤ M.1) :
    ∃ p : SymplecticPoint K,
      p.1 ≤ (symplecticAutomorphismLine K e L).1 ∧
        p.1 ≤ (symplecticAutomorphismLine K e M).1 := by
  obtain ⟨p, hpL, hpM⟩ := hpoint
  exact ⟨symplecticAutomorphismPoint K e p,
    (symplecticAutomorphism_incidence_iff K e p L).mpr hpL,
    (symplecticAutomorphism_incidence_iff K e p M).mpr hpM⟩
end CompactnessConjecture
