-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_S_of_column_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:23:41.894131+00:00
-- url     : https://prove2.me/submissions/adf798b5-d32a-4f9a-9126-08e68c318b5d

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_71.hex_48.Thm_Formalism_MainNotions_BridgeLemma_theorem_S_of_estimates
import Theorems.hex_33.hex_80.Thm_Formalism_MainNotions_BridgeLemma_smooth_big_cell_sections_exist
import Theorems.hex_7f.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_gap_of_hyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {large₂ : SizeData₂ D} {X : TermTie D} {Cw : ℝ} {Y : ∀ u u', LoopTie D large₂ X u u' Cw} {Z : TermLocs D X}
    {cN : D.what₂.Word → D.what₂.Word → ℝ} {Vm : ValMap D.R.k D.R.rS}
    {Ca Cq C0 C' Cl Cg cb Cu cT CT CA CA' Ce₀ Ce : ℝ}
    (hCA : 0 ≤ CA) (hCl : 8 ≤ Cl) (hm8 : (8 : ℝ) ≤ D.R.m) (hCAm : 128 * |CA| ≤ D.R.m)
    (s1 : AmplitudeIsBesselCoefficient D large₂ X Cw Y) (s3 : DensityBound D X Z Ce₀) (s4 : ColumnDominationBound D large₂ X Cw Y Z cN Vm)
    (s5 : ConstantBoundAlt D large₂ X Cw Y Z cN) (hAl : (1 + eSum D Ce₀) * Real.exp (8 * qS D) ≤ 1 + eSum D Ce) :
    IntegralityFromMetric D large₂ X Cw Y Z cN Vm Ca Cq C0 C' Cl Cg cb Cu cT CT CA CA' Ce := by
  unfold IntegralityFromMetric
  intro _ hA hH
  unfold Adm1 at hA
  obtain ⟨-, -, -, -, -, -, -, -, -, hThA, -, hG, hC, hForm, hAr, -, -, -⟩ := hA
  exact theorem_S_of_estimates hCA hForm hThA hG hC hAr hH (fun τ => gap_of_hyp hH hCl hm8 hCAm τ) s1
    (smooth_big_cell_sections_exist D large₂ X Cw Y) s3 s4 s5 hAl
end Formalism.MainNotions.BridgeLemma
