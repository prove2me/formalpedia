-- Prove2me | solution 3 for Scott1982.InfoSys.vUnfold_pairL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:33.643895+00:00
-- url     : https://prove2.me/submissions/0ffe927b-8c8a-4b15-b11b-7f7827664041

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
theorem solution (x : VToken) :
    vUnfold (.pairL x) = ⟨(x, .bot), Or.inr rfl⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
