-- Prove2me | solution 1 for GlobalTheory.TwFour.hO_isoPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:28:12.652268+00:00
-- url     : https://prove2.me/submissions/523829ee-ecbe-4292-b1d7-e4c262a8eeaf

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesSummableOnCovolumeDomain
import Theorems.hex_29.hex_12.Thm_GlobalTheory_TwFour_cT_mul_rect
import Theorems.hex_f8.hex_11.Thm_GlobalTheory_TwFour_trace_rearr
import Theorems.hex_ac.hex_9f.Thm_GlobalTheory_TwFour_cT_map_incA
import Theorems.hex_7b.hex_80.Thm_GlobalTheory_TwFour_adj_mul_gram
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit
import Theorems.hex_6f.hex_14.Thm_GlobalTheory_SplitHecke_hO_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.OrientedHeis GlobalTheory.FockCompare
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwFour
variable {D : D7}
namespace GlobalTheory.TwFour
theorem _root_.solution (V W : HSp D) {r : ℕ} (C₁ C₂ : Matrix (Fin V.rank) (Fin r) D.host.E) (a b : Mx D W.rank r) :
    hO V W (isoPart V W C₁ a) (isoPart V W C₂ b) =
      Matrix.trace (Formalism.UG.cT (cA D) b * W.gram.map (incA D) * a * (adj D C₁ * V.gram * C₂).map (incA D)) := by
  rw [GlobalTheory.SplitHecke.hO_trace]
  show Matrix.trace ((V.gram⁻¹).map (incA D) * Formalism.UG.cT (cA D) (b * (adj D C₂ * V.gram).map (incA D)) *
    W.gram.map (incA D) * (a * (adj D C₁ * V.gram).map (incA D))) = _
  rw [cT_mul_rect, cT_map_incA, adj_mul_gram]
  rw [Matrix.map_mul (L := adj D C₁ * V.gram) (M := C₂)]
  refine trace_rearr _ _ (C₂.map (incA D)) _ _ _ _ ?_
  rw [← Matrix.map_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (GlobalTheory.LatVac.gram_det_isUnit V), Matrix.one_mul]
end GlobalTheory.TwFour
