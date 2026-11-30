-- Prove2me | solution 1 for NRR.SignedInterval.continuous_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:53:29.860885+00:00
-- url     : https://prove2.me/submissions/de2e1b1e-35f0-4a43-89a5-6844d513ba8c

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval

set_option autoImplicit true
open NRR
open NRR.SignedInterval
namespace NRR.SignedInterval
theorem _root_.solution : Continuous (coord : SignedInterval → ℝ) :=
  continuous_subtype_val
end NRR.SignedInterval
