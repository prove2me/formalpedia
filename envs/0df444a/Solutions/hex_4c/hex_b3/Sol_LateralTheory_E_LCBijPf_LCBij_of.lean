-- Prove2me | solution 1 for LateralTheory.E.LCBijPf.LCBij_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:08:23.612211+00:00
-- url     : https://prove2.me/submissions/abbbc524-a7b2-4a46-89a6-4dc2c4311b62

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_88.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_LCBijPf
import Theorems.hex_64.hex_fa.Thm_LateralTheory_E_LCBijPf_twGenNZ_of
import Theorems.hex_93.hex_11.Thm_LateralTheory_E_LCBijPf_lcInj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LCBijPf
namespace LateralTheory.E.LCBijPf
theorem _root_.solution (hT : TwGenNZAC) (hS : LCSurj) : LateralTheory.E.LocallyConstantH0.LCBij :=
  fun q _ i m hm B _ ζ => ⟨lcInj (twGenNZ_of hT) q i m hm B ζ, hS q i m hm B ζ⟩
end LateralTheory.E.LCBijPf
