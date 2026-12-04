-- Prove2me | solution 1 for GlobalTheory.GamLoss.vw_mk_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:22:33.856809+00:00
-- url     : https://prove2.me/submissions/573ac288-c42c-4482-ad64-3589b03f880d

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_90.hex_bb.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NotLossLeOne
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Definitions.hex_0a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGammaBound
import Theorems.hex_c9.hex_3e.Thm_GlobalTheory_GamLoss_mk_pos
import Theorems.hex_01.hex_90.Thm_Formalism_DivisionValues_ReductionFirst_vw_one
import Theorems.hex_9e.hex_9e.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_one
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_72.hex_8b.Thm_Formalism_L2_Indef_vw_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.GamLoss
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
variable {D : D7}
namespace GlobalTheory.GamLoss
theorem _root_.solution (w : PlL D) : (0 : ℝ) ≤ vw w (mk D : D.what₂.LL) := by
  have := Formalism.L2.DIV.vw_nat_le_of_dvd (K := D.what₂.LL) w (mk_pos D) (one_dvd _)
  rw [Nat.cast_one, Formalism.DivisionValues.ValuationRepresentative.vw_one] at this
  exact_mod_cast this
end GlobalTheory.GamLoss
