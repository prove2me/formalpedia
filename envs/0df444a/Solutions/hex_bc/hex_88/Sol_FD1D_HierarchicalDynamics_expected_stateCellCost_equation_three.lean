-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.expected_stateCellCost_equation_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:06:04.070054+00:00
-- url     : https://prove2.me/submissions/28f036a3-6cbb-4b32-9a44-60518fe79c4b

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Theorems.hex_a1.hex_7d.Thm_FD1D_HierarchicalDynamics_stateCellCost_pointwise
import Theorems.hex_12.hex_17.Thm_FD1D_HierarchicalDynamics_concrete_transport_equation_three

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω)
    (state : Ω → InventoryState (DyadicNode L) m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hsym : ∀ i j : CompleteHaarNode L, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun ω =>
          stateHaarCoefficient a (state ω) i *
            stateHaarCoefficient a (state ω) j)) :
    μ.expect (fun ω => stateCellCost a ha hm (state ω)) ≤
      1 / ((2 ^ L : ℕ) : ℝ) +
        a / Real.sqrt 6 *
          Real.sqrt
            (μ.expect (fun ω => stateHazardEnergy a (state ω) L) -
              1 / (m : ℝ) ^ 2) := by
  apply concrete_transport_equation_three μ state
    (fun ω => stateCellCost a ha hm (state ω)) a ha hm
  · exact fun ω => stateCellCost_pointwise a ha hm (state ω)
  · exact hsym
end FD1D.HierarchicalDynamics
