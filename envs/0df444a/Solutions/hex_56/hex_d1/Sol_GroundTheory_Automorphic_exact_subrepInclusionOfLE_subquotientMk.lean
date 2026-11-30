-- Prove2me | solution 1 for GroundTheory.Automorphic.exact_subrepInclusionOfLE_subquotientMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:17.258929+00:00
-- url     : https://prove2.me/submissions/b7455c1b-a384-44bd-b32c-a631b8dae2b5

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Theorems.hex_5b.hex_19.Thm_GroundTheory_Automorphic_subquotientMk_eq_zero_iff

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
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}
namespace GroundTheory.Automorphic
theorem _root_.solution {A B : Subrepresentation ρ} (h : A ≤ B) :
    Exact (subrepInclusionOfLE h) (subquotientMk A B) := by
  intro b
  rw [subquotientMk_eq_zero_iff]
  exact ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
end GroundTheory.Automorphic
