-- Prove2me | solution 1 for ThreeSum.TernaryCodeSemantics.bitPosition_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:52:04.743066+00:00
-- url     : https://prove2.me/submissions/195cef3d-cc6e-477a-aa80-7e8ac5784c6a

import Definitions.hex_5c.hex_72.Def_Submission_ThreeSum_TernaryBankEnumeration
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Theorems.hex_ec.hex_ec.Thm_ThreeSum_SubsetAddress_IsMask_low


set_option autoImplicit false
open ThreeSum ThreeSum.TernaryCodeSemantics
open Finset ThreeSum.TernaryJointType ThreeSum.TernaryAddresses
open ThreeSum.TernaryBankEnumeration ThreeSum.SubsetAddress ThreeSum.MaskErase
set_option maxHeartbeats 2000000
namespace ThreeSum.TernaryCodeSemantics
theorem _root_.solution {N : ℕ} (p : Fin N × Fin 2) : bitPosition p<2*N := by
  have hi := p.1.isLt
  have hb := p.2.isLt
  unfold bitPosition low
  omega
end ThreeSum.TernaryCodeSemantics
