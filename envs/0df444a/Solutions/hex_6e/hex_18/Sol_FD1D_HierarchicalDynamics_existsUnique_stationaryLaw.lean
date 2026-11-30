-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.existsUnique_stationaryLaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:04:36.239594+00:00
-- url     : https://prove2.me/submissions/ca6c8386-0e95-4d7d-b96f-bce64b5af96d

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Theorems.hex_be.hex_27.Thm_FD1D_FiniteKernel_exists_stationary
import Theorems.hex_ca.hex_ae.Thm_FD1D_FiniteKernel_stationary_unique
import Theorems.hex_9d.hex_7d.Thm_FD1D_HierarchicalDynamics_kernel_irreducible


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    ∃! μ : FiniteLaw (InventoryState (DyadicNode L) m),
      (kernel a ha hm).IsStationary μ := by
  obtain ⟨μ, hμ⟩ :=
    (kernel (L := L) a ha hm).exists_stationary
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  exact FiniteKernel.stationary_unique
    (kernel_irreducible (L := L) a ha hm) hν hμ
end FD1D.HierarchicalDynamics
