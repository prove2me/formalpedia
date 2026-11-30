-- Prove2me | solution 1 for MarkovScattering.wordTraceReturn_eq
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:19:38.129059+00:00
-- url     : https://prove2.me/submissions/9908c566-62b5-4fac-ab00-ef2b7e214e63

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_cb.hex_68.Def_MarkovScatteringPlanar_PlanarTrace
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel
import Definitions.hex_02.hex_fa.Def_MarkovScatteringPlanar_WordChain
import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
import Definitions.hex_45.hex_af.Def_MarkovScatteringPlanar_WordPlanarTrees
import Theorems.hex_46.hex_f5.Thm_MarkovScattering_FiniteReturn_RootedChain_trace_expectedFirstReturn

/-!
# The planar cubic tree formula from first-return probabilities

There are `m = n - 2` gap labels for `n` external legs. The left side of the main
theorem takes the first moment of the first-return distribution of the traced word
kernel. The right side enumerates independently defined planar binary trees, with
one reciprocal interval slack for each internal channel.
-/

namespace MarkovScattering

open WordChain WordGeometry FiniteReturn

noncomputable section

variable {m : ℕ}

end
end MarkovScattering

set_option autoImplicit false

open MarkovScattering
open MarkovScattering
open WordChain WordGeometry FiniteReturn
noncomputable section
variable {m : ℕ}
theorem solution (hm : 2 ≤ m) (D : Finset (Fin m) → ℝ) (C : ℝ) (hp : PositiveSlacks D C)
    (hu : ∀ S, S.Nonempty → S ≠ Finset.univ → D S ≤ C) :
    wordTraceReturn (by omega) D C hp hu = 1 + C ^ (m-1) * rootOrderSum D Finset.univ := by
  have hm' : 0 < m := by omega
  have h := (wordModel hm' D C hp hu).trace_expectedFirstReturn (window hm') (root_mem_window hm')
  simpa only [wordTraceReturn, wordModel, mass_root, div_one, sum_window_mass D C hm' hm] using h
