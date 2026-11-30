-- Prove2me | solution 1 for Comp.ModelData.LF_eq_coe_lfRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:40:49.163191+00:00
-- url     : https://prove2.me/submissions/6a64fb8b-d603-4205-b5de-bb676517a2e7

import Definitions.hex_60.hex_52.Def_Comp_ModelData
import Definitions.hex_6b.hex_ef.Def_Comp_FixLoop
import Definitions.hex_d9.hex_25.Def_Comp_ModelDataQualitative
import Theorems.hex_62.hex_a5.Thm_Comp_ModelData_coe_lfInnerOf_outer
import Theorems.hex_ef.hex_43.Thm_Comp_ModelData_wellFormed
import Theorems.hex_96.hex_93.Thm_Comp_gfp_eq_coe_fixFrom_univ


set_option autoImplicit true
open Comp
open Comp.ModelData
variable (d : ModelData)
namespace Comp.ModelData
theorem _root_.solution [NeZero d.nAct1] [NeZero d.nAct2] (hs : d.Shape) (h2 : d.Stochastic)
    (hnz : d.Nonzero) (b : Finset (Fin d.nStates)) :
    (d.toCsgQ.toCSG (d.wellFormed hs h2)).LF ↑b
      = (↑(d.lfRegion hs b) : Set (Fin d.nStates)) :=
  gfp_eq_coe_fixFrom_univ _ _ (d.coe_lfInnerOf_outer hs h2 hnz b)
end Comp.ModelData
