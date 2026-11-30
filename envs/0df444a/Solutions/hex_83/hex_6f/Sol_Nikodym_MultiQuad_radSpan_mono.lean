-- Prove2me | solution 1 for Nikodym.MultiQuad.radSpan_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:59.672217+00:00
-- url     : https://prove2.me/submissions/8411254d-1ccb-4482-a05c-f58dc28be184

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution {s t : Finset ℕ} (hts : t ⊆ s) : radSpan t ≤ radSpan s :=
  Submodule.span_mono (Set.image_mono (coe_subset.2 (powerset_mono.2 hts)))
end Nikodym.MultiQuad
