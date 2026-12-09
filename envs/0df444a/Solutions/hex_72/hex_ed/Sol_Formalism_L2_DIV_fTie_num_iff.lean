-- Prove2me | solution 1 for Formalism.L2.DIV.fTie_num_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:39.371741+00:00
-- url     : https://prove2.me/submissions/448ac754-db33-472e-a135-9ced02392b91

import Mathlib
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_a8.hex_94.Def_Formalism_LocalToGlobal_GlobalTheory_FamRowsP
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm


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
variable {D : D7} {Bs : DefBase D.what₂.LL} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {N : IndefNum Bs}
namespace Formalism.L2.DIV
theorem _root_.solution (L : SizeData₂ D) (Z : IndefScale Bs) (C CH : ℝ) (eJ : Bs.J ≃ Fin D.R.m) :
    FTie L (Z.num C CH) eJ ↔ ∀ y j, Z.F0 y j = L.F ((eJ j).1 + 1) (D.plEq.symm y) := Iff.rfl
end Formalism.L2.DIV
