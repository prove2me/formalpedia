-- Prove2me | solution 1 for GlobalTheory.T.gridLiftsFixedByCongruenceDepth_of_depthData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:02:38.16521+00:00
-- url     : https://prove2.me/submissions/a22ed571-7452-4445-9806-b2c21a4da1f1

import Mathlib
import Definitions.hex_a4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLiftsFixedByCongruenceDepthOfDepthData
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLiftsFixedByCongruenceDepthOfDepthDataStatement
import Theorems.hex_7c.hex_8a.Thm_GlobalTheory_Asc_partFixed_of_depFixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : DepFixed → DatumDep → PartFixed := by
  first | exact @GlobalTheory.Asc.partFixed_of_depFixed | exact GlobalTheory.Asc.partFixed_of_depFixed | (intros; apply GlobalTheory.Asc.partFixed_of_depFixed <;> assumption)
end _root_.GlobalTheory.T
