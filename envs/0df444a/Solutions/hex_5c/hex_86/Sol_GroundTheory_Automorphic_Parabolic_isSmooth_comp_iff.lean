-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isSmooth_comp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:30.758359+00:00
-- url     : https://prove2.me/submissions/5008e2dd-72d5-4b2c-b0bc-50274e49127b

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Theorems.hex_a6.hex_a9.Thm_GroundTheory_Automorphic_Parabolic_stabilizerOf_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H V)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution : IsSmooth (σ.comp e.toMulEquiv.toMonoidHom) ↔ IsSmooth σ := by
  refine forall_congr' fun v => ?_
  rw [stabilizerOf_comp]
  exact e.toHomeomorph.isOpen_preimage
end GroundTheory.Automorphic.Parabolic
