-- Prove2me | solution 1 for GlobalTheory.T.fixed_vector_zero_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:49:09.28629+00:00
-- url     : https://prove2.me/submissions/dddb490b-8d39-4115-9e38-6e3cc9e5e20a

import Mathlib
import Definitions.hex_c4.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedVectorZeroOfDual
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_70.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedVectorZeroOfDualStatement
import Theorems.hex_4c.hex_5f.Thm_GlobalTheory_CompanionTheory_CompactAvg_invariant_forms_separate_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G), IsCompact (J : Set G) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ u ∈ fixed π J, (∀ l : Module.Dual ℂ V, (∀ x ∈ J, l ∘ₗ π x = l) → l u = 0) → u = 0 := by
  first | exact @GlobalTheory.CompanionTheory.CompactAvg.invariant_forms_separate_fixed | exact GlobalTheory.CompanionTheory.CompactAvg.invariant_forms_separate_fixed | (intros; apply GlobalTheory.CompanionTheory.CompactAvg.invariant_forms_separate_fixed <;> assumption)
end _root_.GlobalTheory.T
