-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.exists_positive_norm_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:11:41.476824+00:00
-- url     : https://prove2.me/submissions/f9a5f606-9776-461d-8a39-9c1fab6d265d

import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
theorem _root_.solution
    (F : ContinuousCoordinateMap p)
    (hF : ∀ x : Realization p, F x ≠ 0) :
    ∃ m : Real, 0 < m ∧ ∀ x : Realization p, m ≤ ‖F x‖ := by
  have hcont : Continuous (fun x : Realization p => ‖F x‖) := F.continuous.norm
  obtain ⟨x0, hx0⟩ :=
    IsCompact.exists_isMinOn (isCompact_univ : IsCompact (Set.univ : Set (Realization p)))
      ⟨Classical.choice inferInstance, Set.mem_univ _⟩ hcont.continuousOn
  refine ⟨‖F x0‖, norm_pos_iff.mpr (hF x0), ?_⟩
  intro x
  exact hx0.2 (Set.mem_univ x)
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
