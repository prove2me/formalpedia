-- Prove2me | solution 2 for ChromaticReconstruction.psum_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:43:10.41997+00:00
-- url     : https://prove2.me/submissions/09261d8f-3fbe-4fe6-acae-2918c4e5173e

import Definitions.hex_ba.hex_e4.Def_RequestProject_CompStructure
import Definitions.hex_5c.hex_71.Def_RequestProject_RecoverP
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
theorem solution (j a : ℕ) : psum j {a} = (a : ℤ) ^ j := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
