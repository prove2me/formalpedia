-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isSmooth_comp_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:18:52.822617+00:00
-- url     : https://prove2.me/submissions/51a92ee6-5f31-496a-8596-0a43e0c2378d

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock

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
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {ρ : Representation ℂ H V} (hρ : IsSmooth ρ) (f : G →* H)
    (hf : Continuous f) : IsSmooth (ρ.comp f) := by
  intro v
  have : (stabilizerOf (ρ.comp f) v : Set G) = f ⁻¹' (stabilizerOf ρ v : Set H) := by
    ext g
    rfl
  rw [this]
  exact (hρ v).preimage hf
end GroundTheory.Automorphic.Parabolic
