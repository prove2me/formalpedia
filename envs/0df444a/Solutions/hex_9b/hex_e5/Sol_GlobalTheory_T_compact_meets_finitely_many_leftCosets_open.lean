-- Prove2me | solution 1 for GlobalTheory.T.compact_meets_finitely_many_leftCosets_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:32:07.01405+00:00
-- url     : https://prove2.me/submissions/965ea777-c2cb-4a5b-85f2-c05955824b08

import Mathlib
import Definitions.hex_0e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompactMeetsFinitelyManyLeftCosetsOpen
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_af.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompactMeetsFinitelyManyLeftCosetsOpenStatement
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_ClassFin_compact_subset_finite_leftCosets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G) (K : Set G), IsOpen (U : Set G) → IsCompact K → ∃ T : Finset G, ∀ k ∈ K, ∃ t ∈ T, ∃ u ∈ U, k = t * u := by
  first | exact @GlobalTheory.ClassFin.compact_subset_finite_leftCosets | exact GlobalTheory.ClassFin.compact_subset_finite_leftCosets | (intros; apply GlobalTheory.ClassFin.compact_subset_finite_leftCosets <;> assumption)
end _root_.GlobalTheory.T
