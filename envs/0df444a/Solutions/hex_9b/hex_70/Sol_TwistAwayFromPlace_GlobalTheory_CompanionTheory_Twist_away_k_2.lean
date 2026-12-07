-- Prove2me | solution 2 for TwistAwayFromPlace.GlobalTheory.CompanionTheory.Twist.away_k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:22:36.972113+00:00
-- url     : https://prove2.me/submissions/bd6be0be-2ae3-43f5-9f88-f3aa4744ce08

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayFromPlacesBound
import Theorems.hex_9c.hex_ac.Thm_GlobalTheory_SumSize_Model_awayK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TwistAwayFromPlace
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.DivisionValues (vw lw)
open GlobalTheory.SumSize
open TwistAwayFromPlace.GlobalTheory TwistAwayFromPlace.GlobalTheory.CompanionTheory TwistAwayFromPlace.GlobalTheory.CompanionTheory.Twist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Host
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → AwayK := by
  first
  | exact (fun hh1 => GlobalTheory.SumSize.Model.awayK)
  | (intros; exact (fun hh1 => GlobalTheory.SumSize.Model.awayK))
  | (apply GlobalTheory.SumSize.Model.awayK <;> first | assumption | infer_instance)
