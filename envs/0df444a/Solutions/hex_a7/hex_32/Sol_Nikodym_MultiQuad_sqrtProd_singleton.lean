-- Prove2me | solution 1 for Nikodym.MultiQuad.sqrtProd_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:47.439+00:00
-- url     : https://prove2.me/submissions/c45e9200-e114-45ea-9cd9-15135a26961f

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution (p : ℕ) : sqrtProd {p} = Real.sqrt p := by simp [sqrtProd]
end Nikodym.MultiQuad
