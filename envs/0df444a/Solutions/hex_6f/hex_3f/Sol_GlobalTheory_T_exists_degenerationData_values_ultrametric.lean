-- Prove2me | solution 1 for GlobalTheory.T.exists_degenerationData_values_ultrametric
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T18:03:55.372726+00:00
-- url     : https://prove2.me/submissions/73a1dbf5-2dc9-4b13-a110-543e4d66bc37

import Mathlib.Topology.Algebra.Valued.NormedValued
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_T_exists_integral_degeneration_values
import Theorems.hex_82.hex_3d.Thm_GlobalTheory_T_all_uniformization_laws_hold

set_option autoImplicit false

open GlobalTheory GlobalTheory.Ex
open ReciprocityTheory.ChartRestriction.G.Out

theorem solution :
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V],
      IsAdicComplete (IsLocalRing.maximalIdeal V) V →
      ∀ (D : DegData V (IsLocalRing.maximalIdeal V)),
        ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
          [IsAlgClosed C] [CharZero C] [Algebra (FractionRing V) C],
          CExt V (IsLocalRing.maximalIdeal V) C → ∃ (N : NumD C) (ν : NumOf D.toPre C N), ν.IntN := by
  intro V _ _ _ _ _ D C _ _ _ _ _ _ hC
  let S : ValuationSubring C := NormedField.valuation.valuationSubring
  have hS (x : C) : x ∈ S ↔ ‖x‖ ≤ 1 := Iff.rfl
  obtain ⟨N, ν, hν⟩ := GlobalTheory.T.exists_integral_degeneration_values
    GlobalTheory.T.all_uniformization_laws_hold.1 V D.toPre D.psi_even D.tau_bimult
    C S (fun r => (hS _).2 (hC.1 r))
  exact ⟨N, ν, S, hS, hν⟩
