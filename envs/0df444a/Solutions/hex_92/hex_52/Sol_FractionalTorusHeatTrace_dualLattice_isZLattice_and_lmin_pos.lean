-- Prove2me | solution 1 for FractionalTorusHeatTrace.dualLattice_isZLattice_and_lmin_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-01T09:33:47.599458+00:00
-- url     : https://prove2.me/submissions/383aee4a-2e7e-4484-81ae-c438021dc64b

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Theorems.hex_06.hex_f4.Thm_FractionalTorusHeatTrace_dualLattice_isZLattice_and_covolume_inv
import Theorems.hex_f5.hex_1c.Thm_FractionalTorusHeatTrace_shortestNonzeroLength_pos_and_le

set_option autoImplicit false

open FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    DiscreteTopology (dualLattice Λ) ∧
    (∀ [DiscreteTopology (dualLattice Λ)], IsZLattice ℝ (dualLattice Λ)) ∧
    torusCovolume (dualLattice Λ) = (torusCovolume Λ)⁻¹ ∧
    0 < shortestNonzeroLength Λ ∧
    0 < shortestNonzeroLength (dualLattice Λ) ∧
    (∀ v ∈ Λ, v ≠ 0 → shortestNonzeroLength Λ ≤ ‖v‖) ∧
    (∀ k ∈ dualLattice Λ, k ≠ 0 → shortestNonzeroLength (dualLattice Λ) ≤ ‖k‖) := by
  obtain ⟨hdisc, hlat, hcov⟩ := dualLattice_isZLattice_and_covolume_inv d hd Λ
  have : DiscreteTopology (dualLattice Λ) := hdisc
  have : IsZLattice ℝ (dualLattice Λ) := hlat
  obtain ⟨hposΛ, hleΛ⟩ := shortestNonzeroLength_pos_and_le d hd Λ
  obtain ⟨hposDual, hleDual⟩ := shortestNonzeroLength_pos_and_le d hd (dualLattice Λ)
  exact ⟨hdisc, hlat, hcov, hposΛ, hposDual, hleΛ, hleDual⟩
