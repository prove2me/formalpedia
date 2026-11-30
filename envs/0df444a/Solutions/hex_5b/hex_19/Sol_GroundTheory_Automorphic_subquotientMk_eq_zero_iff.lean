-- Prove2me | solution 1 for GroundTheory.Automorphic.subquotientMk_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:21.486906+00:00
-- url     : https://prove2.me/submissions/4df8517c-f0fc-4d92-8edf-82d295858b81

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries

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
theorem _root_.solution (A B : Subrepresentation ρ) (b : B.toSubmodule) :
    subquotientMk A B b = 0 ↔ (b : V) ∈ A :=
  Submodule.Quotient.mk_eq_zero _
end GroundTheory.Automorphic
