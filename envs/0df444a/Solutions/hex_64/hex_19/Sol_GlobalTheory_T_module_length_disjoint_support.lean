-- Prove2me | solution 1 for GlobalTheory.T.module_length_disjoint_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:06:34.355972+00:00
-- url     : https://prove2.me/submissions/bdb5b5eb-2033-4676-a439-0ad691216d7b

import Mathlib
import Definitions.hex_07.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleLengthDisjointSupport
import Mathlib
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_8d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleLengthDisjointSupportStatement
import Theorems.hex_cf.hex_14.Thm_GlobalTheory_length_sectionsOn_top_eq_sum_of_separating


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open GlobalTheory GlobalTheory.QCoh
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} (F : X.Modules) [IsFiniteQC F] (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)] {ι : Type} [Fintype ι] (W : ι → X.Opens), support F ⊆ ⋃ i, (W i : Set X) → (∀ i j, i ≠ j → ∀ x ∈ support F, x ∈ W i → x ∉ W j) → Module.length R (sectionsOn F ⊤) = ∑ i, Module.length R (sectionsOn F (W i)) := by
  first | exact @GlobalTheory.length_sectionsOn_top_eq_sum_of_separating | exact GlobalTheory.length_sectionsOn_top_eq_sum_of_separating | (intros; apply GlobalTheory.length_sectionsOn_top_eq_sum_of_separating <;> assumption)
end _root_.GlobalTheory.T
