-- Prove2me | solution 1 for FairSelling.RelaxEx.o_valid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:18:07.044397+00:00
-- url     : https://prove2.me/submissions/00151d05-9459-47d7-a921-1a1150ddfa7e

import Mathlib
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_80.hex_27.Def_RequestProject_LemmaTen
import Definitions.hex_8f.hex_1c.Def_RequestProject_EnvyRelaxation
import Theorems.hex_13.hex_b6.Thm_FairSelling_RelaxEx_o_full

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.RelaxEx
namespace FairSelling.RelaxEx
theorem _root_.solution : o.Valid p := o_full.1
end FairSelling.RelaxEx
