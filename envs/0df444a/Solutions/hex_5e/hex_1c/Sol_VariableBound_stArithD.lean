-- Prove2me | solution 1 for VariableBound.stArithD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:06:16.732256+00:00
-- url     : https://prove2.me/submissions/1e31eff5-b76f-48de-b0ac-a60f714f8d41

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_50.hex_a3.Def_VariableBound_Top_ArithDefs
import Definitions.hex_63.hex_44.Def_VariableBound_Top_ArithNat
import Definitions.hex_3a.hex_9c.Def_VariableBound_Top_ArithNeed
import Definitions.hex_22.hex_5d.Def_VariableBound_Top_ArithPlan
import Definitions.hex_a0.hex_01.Def_VariableBound_Top_ArithTop
import Definitions.hex_03.hex_0b.Def_UniformInK_Top_ArithNat
import Definitions.hex_ea.hex_0a.Def_UniformInK_Top_ArithMaster
import Definitions.hex_4a.hex_54.Def_VariableBound_Top_Arith
import Theorems.hex_8c.hex_7c.Thm_UniformInK_stBetaU
import Theorems.hex_b1.hex_96.Thm_UniformInK_stDLogU
import Theorems.hex_80.hex_ca.Thm_UniformInK_stMasterU
import Theorems.hex_6a.hex_36.Thm_UniformInK_stSixU
import Theorems.hex_f9.hex_f6.Thm_VariableBound_Arith_stArithD_of
import Theorems.hex_9a.hex_b5.Thm_VariableBound_stArgD
import Theorems.hex_d5.hex_70.Thm_VariableBound_stLowerD
import Theorems.hex_fb.hex_aa.Thm_VariableBound_stNeedD
import Theorems.hex_8a.hex_14.Thm_VariableBound_stPlanLeD
import Theorems.hex_3f.hex_8d.Thm_VariableBound_stPlanNeedD
import Theorems.hex_a9.hex_ae.Thm_VariableBound_stUbD


set_option autoImplicit false
section
open VariableBound
open UniformInK
namespace VariableBound
theorem _root_.solution (hB : Net.StBounds) : StArithD :=
  Arith.stArithD_of (stNeedD (stUbD hB) (stArgD hB) (stLowerD hB) stBetaU) stPlanLeD stPlanNeedD stMasterU stDLogU stSixU stBetaU
end VariableBound
