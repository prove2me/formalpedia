-- Prove2me | solution 1 for CVQKD.Discrete.compatible_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:54.200203+00:00
-- url     : https://prove2.me/submissions/74fa90cc-fc7b-4639-a6e1-56cde8a3bd03

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Energy
variable {x y d : HermitianTC H}

theorem solution {ρ : HermitianTC H} (hp : Positive ρ)
    (A B : H →L[ℂ] G) :
    Compatible (sandwichMap A ρ) (sandwichMap B ρ) (sandwichMap (A-B) ρ) := by
  intro a b
  have ha (t : ℝ) (M : H →L[ℂ] G) : (t • M).adjoint = t • M.adjoint := by
    change ((t : ℂ) • M).adjoint = (t : ℂ) • M.adjoint
    rw [map_smulₛₗ]
    simp
  have he : pairForm (sandwichMap A ρ) (sandwichMap B ρ) (sandwichMap (A-B) ρ) a b =
      sandwichMap (a • A - b • B) ρ := by
    apply operator_injective
    simp only [pairForm,map_add,map_smul,sandwichMap_operator,sandwich,map_sub,ha,
      sub_comp,comp_sub,smul_comp,comp_smul]
    module
  rw [he]
  exact sandwichMap_positive _ hp
