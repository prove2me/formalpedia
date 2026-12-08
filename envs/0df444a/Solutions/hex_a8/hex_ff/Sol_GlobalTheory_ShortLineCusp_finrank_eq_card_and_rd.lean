-- Prove2me | solution 1 for GlobalTheory.ShortLineCusp.finrank_eq_card_and_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:02:29.537609+00:00
-- url     : https://prove2.me/submissions/58bc62ba-0edd-490f-8f27-62dbc58e0a8f

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormLeOfCuspidalVariationUnipotentRadical
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_ce.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicPointExistsIsotropicReductionOfSmallSStatement
import Definitions.hex_ff.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeastSizePowMulSqrtAbsNormLeProdNormsStatement
import Definitions.hex_36.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInstanceFramesOfDiagonalFrameSelfDualStatement
import Definitions.hex_ae.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicPointRationalLatticeUnitaryModelIsoEqStatement
import Definitions.hex_b1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalVectorNormAdelicPointTwoModelsEqStatement
import Definitions.hex_fa.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalCongruenceMemLatticeCongruenceLevelStatement
import Definitions.hex_ea.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LipschitzBoundRealUnipotentActionStatement
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormCuspFormLeOfShortLine
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ShortLineCusp
namespace GlobalTheory.ShortLineCusp
theorem _root_.solution : ∀ D : D7, Module.finrank ℚ D.host.F = Fintype.card D.what₂.Tau ∧ |(discr D.host.E : ℝ)| ^ ((1 : ℝ) / (2 * (Module.finrank ℚ D.host.F : ℝ))) = rdisc D := by
  intro D
  haveI := D.sp.cm.totReal
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_congr (Formalism.L2.Host.tauPl D), ← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, add_zero,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  · unfold rdisc
    rw [← Module.finrank_mul_finrank ℚ D.host.F D.host.E, D.sp.cm.deg2]
    congr 1
    push_cast
    ring
end GlobalTheory.ShortLineCusp
