-- Prove2me | solution 1 for AME125.certs0_ok
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:14:48.172541+00:00
-- url     : https://prove2.me/submissions/fdc7f656-6c1f-429d-a09b-f780e1caf74f

module
public import Definitions.hex_e9.hex_03.Def_AME125_Data
public import Definitions.hex_e6.hex_88.Def_AME125_GraphState
public import Definitions.hex_a7.hex_2b.Def_AME125_Certificate

set_option autoImplicit false
@[expose] public section
public section
open AME125
open scoped Matrix
namespace AME125
theorem _root_.solution : certs0.all certOK = true := by
  decide +kernel
end AME125
