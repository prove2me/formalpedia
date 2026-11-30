-- Prove2me | solution 1 for LateralTheory.E.AICExtPf.step_has_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:46.427498+00:00
-- url     : https://prove2.me/submissions/733752da-ffbb-4a1a-8ced-ef1d38578e08

import Mathlib
import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
import Theorems.hex_2b.hex_9b.Thm_LateralTheory_E_AICExtPf_step_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
universe u
variable (R : Type u) [CommRing R]
namespace LateralTheory.E.AICExtPf
theorem _root_.solution (p : R[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    ∃ a : StepRing R, (p.map (stepHom R)).eval a = 0 :=
  ⟨_, step_root R ⟨p, hp, hd⟩⟩
end LateralTheory.E.AICExtPf
