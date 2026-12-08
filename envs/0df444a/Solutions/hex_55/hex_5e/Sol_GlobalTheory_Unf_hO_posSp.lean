-- Prove2me | solution 1 for GlobalTheory.Unf.hO_posSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:57:41.86207+00:00
-- url     : https://prove2.me/submissions/f07611de-9642-48fd-bcee-ace6ce5a5c67

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_45.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDerivAtMixedModelSourceDualLineLinearFormStatement
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_bc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualDirectionDerivativeMixedCoordinateBound
import Theorems.hex_d6.hex_e2.Thm_GlobalTheory_Unf_giA_posSp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_b1.Thm_GlobalTheory_MixModel_hO_eq_trace
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_TowerForm_hO_eq_trace
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Unf
namespace GlobalTheory.Unf
theorem _root_.solution (D : D7) (T : HSp D) (ρ : ℕ) (x y : Mx D T.rank ρ) :
    hO (GlobalTheory.Size.posSp D ρ) T x y = pairS T x y := by
  refine (hO_eq_trace (GlobalTheory.Size.posSp D ρ) T x y).trans ?_
  have h1 := giA_posSp D ρ
  unfold pairS
  erw [h1, Matrix.one_mul]
  rfl
end GlobalTheory.Unf
