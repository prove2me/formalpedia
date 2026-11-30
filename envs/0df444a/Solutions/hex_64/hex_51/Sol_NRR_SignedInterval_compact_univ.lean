-- Prove2me | solution 1 for NRR.SignedInterval.compact_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:45.125958+00:00
-- url     : https://prove2.me/submissions/d1da3f82-c575-4bbe-8cb5-199b04621991

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : IsCompact (Set.univ : Set SignedInterval) :=
  isCompact_univ
end NRR.SignedInterval
