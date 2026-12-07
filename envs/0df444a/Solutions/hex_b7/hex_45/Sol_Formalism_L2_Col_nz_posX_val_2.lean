-- Prove2me | solution 2 for Formalism.L2.Col.nz_posX_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:20.472105+00:00
-- url     : https://prove2.me/submissions/36b2c246-b0c6-4283-a810-3036210af9d7

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
variable (R : Ranks)
theorem solution (i : Fin (R.N R.m - 1)) : (posX R i).1 = posXn R i.1 := by 
  rfl
