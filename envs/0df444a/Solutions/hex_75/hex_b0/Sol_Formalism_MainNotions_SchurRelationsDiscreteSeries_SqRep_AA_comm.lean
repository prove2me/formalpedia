-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep.AA_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:50:25.000918+00:00
-- url     : https://prove2.me/submissions/d1aa6847-c8da-414d-91be-0ec576fbc351

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_fa.hex_70.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_mul_inv_apply
import Theorems.hex_d8.hex_bb.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_inner_inv
import Theorems.hex_f5.hex_cf.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_II_right
import Theorems.hex_ba.hex_96.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_inner_AA
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure G} {σ : G → (H →L[ℂ] H)}
open Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
theorem _root_.solution [μ.IsMulRightInvariant] (h : SqRep μ σ) (w w' : H) (a : G) : Commute (h.AA w w') (σ a) := by
  show h.AA w w' * σ a = σ a * h.AA w w'
  ext v
  show h.AA w w' (σ a v) = σ a (h.AA w w' v)
  refine ext_inner_left ℂ fun v' => ?_
  rw [h.inner_AA, ← h.inner_inv, h.inner_AA]
  conv_lhs => rw [← h.mul_inv_apply a v']
  exact h.II_right a v w (σ a⁻¹ v') w'
end Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
