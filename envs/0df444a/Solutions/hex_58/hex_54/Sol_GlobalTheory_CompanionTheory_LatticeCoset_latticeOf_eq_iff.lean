-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeCoset.latticeOf_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:33:00.042808+00:00
-- url     : https://prove2.me/submissions/20a43dfe-25c9-4ecd-8265-4c3ab0d1eb19

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_d1.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFirstProperty
import Theorems.hex_d4.hex_b9.Thm_GlobalTheory_CompanionTheory_LatticeCoset_mem_unitGL_iff
import Theorems.hex_57.hex_c4.Thm_GlobalTheory_CompanionTheory_LatticeCoset_latticeOf_subset_of_integral
import Theorems.hex_6f.hex_98.Thm_GlobalTheory_CompanionTheory_LatticeCoset_integral_of_latticeOf_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeCoset
variable {F : Type} [Field F] [ValuativeRel F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.LatticeCoset
theorem _root_.solution : PositivityTheory.Rg.Tf.Loc.L1 := by
  intro F _ _ _ _ n g g'
  constructor
  · intro h
    rw [mem_unitGL_iff]
    refine ⟨integral_of_latticeOf_subset g g' h.symm.subset, ?_⟩
    rw [mul_inv_rev, inv_inv]
    exact integral_of_latticeOf_subset g' g h.subset
  · intro hm
    rw [mem_unitGL_iff] at hm
    obtain ⟨h1, h2⟩ := hm
    rw [mul_inv_rev, inv_inv] at h2
    exact Set.Subset.antisymm (latticeOf_subset_of_integral g' g h2) (latticeOf_subset_of_integral g g' h1)
end GlobalTheory.CompanionTheory.LatticeCoset
