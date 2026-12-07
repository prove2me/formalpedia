-- Prove2me | solution 2 for QEC.Coding.ReedMuller.card_booleanPoint
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:21.036001+00:00
-- url     : https://prove2.me/submissions/4fec7984-3116-4247-ae42-f2c8217f602d

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_0d.hex_22.Def_QEC_Coding_ReedMuller_Base
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open QEC.Coding.ReedMuller
open scoped BigOperators
theorem solution (m : Nat) :
    Fintype.card (BooleanPoint m) = 2 ^ m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
