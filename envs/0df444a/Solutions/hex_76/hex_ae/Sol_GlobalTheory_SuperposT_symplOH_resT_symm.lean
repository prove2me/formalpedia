-- Prove2me | solution 1 for GlobalTheory.SuperposT.symplOH_resT_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:02:44.051577+00:00
-- url     : https://prove2.me/submissions/7dc9b9ab-d1d4-41f7-a39e-e1bff1855e1d

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_42.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContDiffHeisenbergSuperpositionThetaFunctionReal
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunSuperpositionTargetOrthSummand
import Theorems.hex_2e.hex_4c.Thm_GlobalTheory_MixModel_OrthDec_symplOH_resT
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.SuperposT
namespace GlobalTheory.SuperposT
theorem _root_.solution {D : D7} {T A B : HSp D} (o : OrthDec T A B) (S : HSp D) (u u' : WO S A) (v v' : WO S B) :
    symplOH S T ((o.resT S).symm (u, v)) ((o.resT S).symm (u', v')) = symplOH S A u u' + symplOH S B v v' := by
  rw [o.symplOH_resT, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
end GlobalTheory.SuperposT
