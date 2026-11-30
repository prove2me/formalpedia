-- Prove2me | solution 1 for CollatzEndpointTransport.FixedTotal.oddCount_sourceShellStart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:28:43.775429+00:00
-- url     : https://prove2.me/submissions/4ac0060d-b222-4093-98f4-d3cb91692a8e

import Definitions.hex_69.hex_e1.Def_CollatzEndpointTransport_Linear_FixedTotalSourceCoding
import Definitions.hex_cc.hex_12.Def_CollatzEndpointTransport_Linear_FixedTotalEndpointBridge
import Theorems.hex_5f.hex_58.Thm_CollatzEndpointTransport_FixedTotal_parityVec_sourceShellStart
import Theorems.hex_15.hex_66.Thm_CollatzEndpointTransport_FixedTotal_listOddCount_ofFn
import Theorems.hex_4a.hex_99.Thm_CollatzEndpointTransport_FixedTotal_listOddCount_sourceCodeList
import Theorems.hex_d3.hex_35.Thm_CollatzEndpointTransport_Terras_oddCount_eq_wordWeight


set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
noncomputable section
namespace CollatzEndpointTransport.FixedTotal
theorem _root_.solution
    {M : ℕ} (x : SourceCode M) :
    Terras.oddCount M (sourceShellStart x) =
      sourceCodeOddCount x := by
  rw [Terras.oddCount_eq_wordWeight, parityVec_sourceShellStart]
  rw [← listOddCount_ofFn, ofFn_sourceCodeWord,
    listOddCount_sourceCodeList]
end CollatzEndpointTransport.FixedTotal
