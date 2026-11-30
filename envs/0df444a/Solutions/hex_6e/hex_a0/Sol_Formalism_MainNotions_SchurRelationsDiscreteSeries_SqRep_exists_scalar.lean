-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep.exists_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:34:49.01202+00:00
-- url     : https://prove2.me/submissions/f94aa224-eb1c-4fab-8e3e-5cd04cb63bbb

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
import Theorems.hex_d7.hex_d8.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_schur_general
import Theorems.hex_ba.hex_96.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_inner_AA
import Theorems.hex_75.hex_b0.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_AA_comm
import Theorems.hex_bf.hex_17.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_SqRep_star_eq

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
theorem _root_.solution [Nontrivial H] [μ.IsMulRightInvariant] (h : SqRep μ σ) (w w' : H) :
    ∃ z : ℂ, ∀ v v', II μ σ v w v' w' = z * ⟪v', v⟫_ℂ := by
  obtain ⟨z, hz⟩ := schur_general (Set.range σ)
    (fun S hS hinv => h.irr S hS fun g v hv => hinv _ ⟨g, rfl⟩ v hv) (h.AA w w')
    (by rintro _ ⟨a, rfl⟩; exact h.AA_comm w w' a)
    (by rintro _ ⟨a, rfl⟩; rw [h.star_eq]; exact h.AA_comm w w' a⁻¹)
  refine ⟨z, fun v v' => ?_⟩
  rw [← h.inner_AA, hz, inner_smul_right]
end Formalism.MainNotions.SchurRelationsDiscreteSeries.SqRep
