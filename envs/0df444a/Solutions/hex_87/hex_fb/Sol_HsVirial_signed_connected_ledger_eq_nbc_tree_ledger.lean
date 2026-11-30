-- Prove2me | solution 1 for HsVirial.signed_connected_ledger_eq_nbc_tree_ledger
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:25.513729+00:00
-- url     : https://prove2.me/submissions/27e47111-da98-4918-8d42-698552983b66

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
import Theorems.hex_63.hex_82.Thm_HsVirial_signed_sum_of_nbc_pairing

set_option autoImplicit true
open HsVirial
namespace HsVirial
theorem _root_.solution {A : Type}
    (P : NBCPairing A) :
    signedConnectedLedger P.all P.size =
      nbcTreeLedger P.good P.size := by
  exact signed_sum_of_nbc_pairing P
end HsVirial
