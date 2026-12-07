-- Prove2me | solution 3 for ChromaticReconstruction.psum_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:44.450744+00:00
-- url     : https://prove2.me/submissions/229e061c-7e7b-42d4-a70d-e45fdbf88892

import Definitions.hex_ba.hex_e4.Def_RequestProject_CompStructure
import Definitions.hex_5c.hex_71.Def_RequestProject_RecoverP
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
theorem solution (j a : ℕ) : psum j {a} = (a : ℤ) ^ j := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
