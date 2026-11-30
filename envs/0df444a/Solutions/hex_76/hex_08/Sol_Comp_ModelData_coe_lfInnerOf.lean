-- Prove2me | solution 1 for Comp.ModelData.coe_lfInnerOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T00:32:59.006835+00:00
-- url     : https://prove2.me/submissions/5a9944f5-3c0e-47f2-866d-53e8961da93c

import Definitions.hex_60.hex_52.Def_Comp_ModelData
import Definitions.hex_6b.hex_ef.Def_Comp_FixLoop
import Definitions.hex_d9.hex_25.Def_Comp_ModelDataQualitative
import Theorems.hex_90.hex_26.Thm_Comp_ModelData_coe_lmidOf
import Theorems.hex_ef.hex_43.Thm_Comp_ModelData_wellFormed
import Theorems.hex_65.hex_4d.Thm_Comp_lfp_eq_coe_fixFrom_empty


set_option autoImplicit true
open Comp
open Comp.ModelData
variable (d : ModelData)
namespace Comp.ModelData
theorem _root_.solution [NeZero d.nAct1] [NeZero d.nAct2] (hs : d.Shape) (h2 : d.Stochastic)
    (hnz : d.Nonzero) (b y : Finset (Fin d.nStates)) :
    (↑(d.lfInnerOf hs b y) : Set (Fin d.nStates))
      = ((d.toCsgQ.toCSG (d.wellFormed hs h2)).LFInner ↑b ↑y).lfp :=
  (lfp_eq_coe_fixFrom_empty _ _ (d.coe_lmidOf hs h2 hnz b y)).symm
end Comp.ModelData
