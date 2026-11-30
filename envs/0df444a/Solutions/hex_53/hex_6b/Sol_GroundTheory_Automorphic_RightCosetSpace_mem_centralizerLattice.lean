-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.mem_centralizerLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:35:18.553822+00:00
-- url     : https://prove2.me/submissions/676a5b53-0c81-4c27-b82e-5221d941b0d6

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution {Γ : Subgroup G} {γ : G} {h : Subgroup.centralizer {γ}} :
    h ∈ centralizerLattice Γ γ ↔ (h : G) ∈ Γ :=
  Iff.rfl
end GroundTheory.Automorphic.RightCosetSpace
