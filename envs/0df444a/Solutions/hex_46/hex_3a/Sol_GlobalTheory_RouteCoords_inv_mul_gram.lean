-- Prove2me | solution 1 for GlobalTheory.RouteCoords.inv_mul_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:47:54.668477+00:00
-- url     : https://prove2.me/submissions/094f393b-5415-4347-ac3b-ea7e769d3fc6

import Mathlib
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_RouteCoords_gram_det_ne
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_21.hex_3b.Thm_GlobalTheory_SmoothAutCheck_gram_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.WeilM
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.RouteCoords
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.RouteCoords
theorem _root_.solution (V : HSp D) : (V.gram⁻¹).map (incA D) * V.gram.map (incA D) = 1 := by
  rw [← Matrix.map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (gram_det_ne V)), Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.RouteCoords
