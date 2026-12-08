-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DerOneBH.absThetaInt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:08:29.478577+00:00
-- url     : https://prove2.me/submissions/cfec12ea-557f-41db-b601-98d1d12e154e

import Definitions.hex_2c.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneSt
import Definitions.hex_18.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneAbs
import Definitions.hex_15.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondOnCommonRangeOfSecond
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaIntegralTranslateSmul
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanPairingLieDerivativeAntisymm
import Definitions.hex_bf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableStandardPairThetaWeilRangeStatement
import Definitions.hex_14.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOneB
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DerOneBH
variable {D : D7} {n : ℕ}
variable (V : HSp D) (ν : Measure (GA D V)) [ν.IsHaarMeasure]
namespace PositivityTheory.Rg.Sw.Glob.DerOneBH
theorem _root_.solution (φ : Mx D V.rank n → ℂ) :
    GlobalTheory.SiegelFormula.absThetaInt V ν φ = ∫⁻ q, descend (GQ V) (GlobalTheory.SiegelFormula.absTheta V φ) q ∂autMeasure V ν := rfl
end PositivityTheory.Rg.Sw.Glob.DerOneBH
