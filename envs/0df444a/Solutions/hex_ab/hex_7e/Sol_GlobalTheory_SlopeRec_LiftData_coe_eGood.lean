-- Prove2me | solution 1 for GlobalTheory.SlopeRec.LiftData.coe_eGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:18:18.48453+00:00
-- url     : https://prove2.me/submissions/e1dbed3c-18d7-42cb-b676-53728cfbcc9c

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_f4.hex_ca.Thm_GlobalTheory_SlopeRec_coe_restrictOr
import Theorems.hex_65.hex_20.Thm_GlobalTheory_SlopeRec_typeOp_mem_cuspW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
open GlobalTheory.SlopeRec.LiftData
variable {T : CoreJ D} {i : Fin D.R.m} (Y : LiftData T i)
namespace GlobalTheory.SlopeRec.LiftData
theorem _root_.solution (hK : KeepsCusp Y.U (gKap T.Q ((i : ℕ) + 1))) (f : Y.V (gKap T.Q ((i : ℕ) + 1))) :
    (Y.eGood f : Rul Y.Xo Y.c) = goodOp Y.Xo Y.c Y.typeLevel Y.fr Y.om i f :=
  coe_restrictOr (fun _ hx => typeOp_mem_cuspW hK _ _ _ hx) f
end GlobalTheory.SlopeRec.LiftData
