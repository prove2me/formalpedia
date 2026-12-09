-- Prove2me | solution 1 for Formalism.L2.DIV.sg_fin_sgD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:48.804776+00:00
-- url     : https://prove2.me/submissions/939f0c9c-b5f5-48f7-9374-063a60a5a859

import Mathlib
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_a8.hex_94.Def_Formalism_LocalToGlobal_GlobalTheory_FamRowsP
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Theorems.hex_a5.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_FamRows_flD_support_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type}
namespace Formalism.L2.DIV
theorem _root_.solution (C : Formalism.L2.Col.ColObj K I) (u : I) :
    (Function.support (shiftZ (Formalism.L2.GlobalTheoryTheory.FamRows.sgD C u))).Finite := Formalism.L2.GlobalTheoryTheory.FamRows.flD_support_finite C u
end Formalism.L2.DIV
