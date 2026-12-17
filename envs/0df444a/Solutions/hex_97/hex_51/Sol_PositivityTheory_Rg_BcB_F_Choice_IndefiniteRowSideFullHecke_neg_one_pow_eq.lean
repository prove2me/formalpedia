-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.neg_one_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:28:16.733776+00:00
-- url     : https://prove2.me/submissions/a756f2cc-b5f9-47f7-9098-4ac1b51aac32

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_76.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_SumPairSignEqRho
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
namespace PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
theorem _root_.solution (N : ℕ) (d t : ℤ) (h : d = N + 2 * t) : ((-1 : ℂˣ) ^ N) = (-1) ^ d := by
  subst h
  rw [_root_.zpow_add, _root_.zpow_mul, zpow_natCast]
  have h2 : ((-1 : ℂˣ) ^ (2 : ℤ)) = 1 := by rw [zpow_two, neg_one_mul, neg_neg]
  rw [h2, _root_.one_zpow, mul_one]
end PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke
