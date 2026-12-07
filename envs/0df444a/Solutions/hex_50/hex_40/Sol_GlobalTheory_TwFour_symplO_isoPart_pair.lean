-- Prove2me | solution 1 for GlobalTheory.TwFour.symplO_isoPart_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:50:07.344483+00:00
-- url     : https://prove2.me/submissions/fb01d3aa-94d6-45d2-aa99-8fb0d8b63e95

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
import Theorems.hex_ac.hex_26.Thm_GlobalTheory_TwFour_hO_isoPart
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
theorem _root_.solution (V W S : HSp D) (hS : S.gram = 1) (C₁ C₂ : Matrix (Fin V.rank) (Fin S.rank) D.host.E)
    (h : adj D C₁ * V.gram * C₂ = 1) (a b : Mx D W.rank S.rank) :
    symplO V W (isoPart V W C₁ a) (isoPart V W C₂ b) = symplO S W a b := by
  unfold symplO
  rw [hO_isoPart, GlobalTheory.SplitHecke.hO_trace, h, hS, inv_one]
  have e : ((1 : Matrix (Fin S.rank) (Fin S.rank) D.host.E)).map (incA D) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [e, Matrix.mul_one, Matrix.one_mul]
end GlobalTheory.TwFour
