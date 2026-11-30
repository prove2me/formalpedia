-- Prove2me | solution 1 for FairSelling.RelaxEx.o_SEF1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:51:22.841305+00:00
-- url     : https://prove2.me/submissions/19572014-e997-43b6-8fb6-1d12f54b207b

import Mathlib
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_80.hex_27.Def_RequestProject_LemmaTen
import Definitions.hex_8f.hex_1c.Def_RequestProject_EnvyRelaxation
import Theorems.hex_f7.hex_e3.Thm_FairSelling_RelaxEx_o_EF
import Theorems.hex_39.hex_d1.Thm_FairSelling_SEF1_of_EF


set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.RelaxEx
namespace FairSelling.RelaxEx
theorem _root_.solution : SEF1 v p o := SEF1_of_EF o_EF
end FairSelling.RelaxEx
