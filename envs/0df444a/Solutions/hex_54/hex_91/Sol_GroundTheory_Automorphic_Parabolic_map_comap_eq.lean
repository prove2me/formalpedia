-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.map_comap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:07.03613+00:00
-- url     : https://prove2.me/submissions/d6d109a9-5e8d-4647-b08d-695e8c322983

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct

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
theorem _root_.solution (K : Subgroup H) :
    (K.comap e.toMulEquiv.toMonoidHom).map e.toMulEquiv.toMonoidHom = K :=
  Subgroup.map_comap_eq_self_of_surjective e.toMulEquiv.surjective K
end GroundTheory.Automorphic.Parabolic
