-- Prove2me | solution 1 for FairSelling.RelaxEx.o_SEFX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:50:43.39313+00:00
-- url     : https://prove2.me/submissions/04f9d408-2a95-4f7c-a58b-8105eef24b1c

import Mathlib
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_80.hex_27.Def_RequestProject_LemmaTen
import Definitions.hex_8f.hex_1c.Def_RequestProject_EnvyRelaxation
import Theorems.hex_f7.hex_e3.Thm_FairSelling_RelaxEx_o_EF
import Theorems.hex_36.hex_9d.Thm_FairSelling_SEFX_of_EF


set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.RelaxEx
namespace FairSelling.RelaxEx
theorem _root_.solution : SEFX v p o := SEFX_of_EF o_EF
end FairSelling.RelaxEx
