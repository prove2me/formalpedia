-- Prove2me | solution 1 for GroundTheory.Automorphic.stdLattice_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:34.934159+00:00
-- url     : https://prove2.me/submissions/92ad8193-ba89-43fc-9c97-60902d33892b

import Mathlib
import Definitions.hex_2c.hex_11.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Places
import Definitions.hex_c2.hex_5d.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_LatticeCompact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
omit [Algebra.IsQuadraticExtension K E] [DecidableEq ι] [Fintype ι] [Fintype κ]
namespace GroundTheory.Automorphic
theorem _root_.solution {s : Finset (ι × κ)} {x : ι × κ → ι → FinAdele K ⊗[K] E}
    (hx : ∀ a ∈ s, x a ∈ stdLattice ι (FinAdele K) b (intAdeles K)) :
    ∑ a ∈ s, x a ∈ stdLattice ι (FinAdele K) b (intAdeles K) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, mem_stdLattice_iff]
    intro a
    rw [vecCoords_zero]
    exact zero_mem _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact stdLattice_add b (hx a (Finset.mem_insert_self a s))
      (ih fun c hc => hx c (Finset.mem_insert_of_mem hc))
end GroundTheory.Automorphic
