-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_S_of_refined_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:23.257844+00:00
-- url     : https://prove2.me/submissions/c302fba8-7aad-4c72-917c-0b9de2a89e9d

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_90.hex_98.Thm_Formalism_MainNotions_BridgeLemma_k_ge_of_hyp
import Theorems.hex_5f.hex_f9.Thm_Formalism_MainNotions_BridgeLemma_theorem_S_of_column_estimates
import Theorems.hex_2c.hex_ad.Thm_Formalism_MainNotions_BridgeLemma_constant_bound_of_massDataBound
import Theorems.hex_e1.hex_54.Thm_Formalism_MainNotions_BridgeLemma_column_bound_of_decomposition
import Theorems.hex_04.hex_31.Thm_Formalism_MainNotions_BridgeLemma_density_bound_of_local_density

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
    (s1 : AmplitudeIsBesselCoefficient D large₂ X Cw Y) (s3 : PrimeSumStep D Ce₀) (s4 : ColumnDecomposition D large₂ X Cw Y Vm) (s5 : ParamsBound D large₂ X Cw Y Z cN)
    (hAl : (1 + eSum D Ce₀) * Real.exp (8 * qS D) ≤ 1 + eSum D Ce) :
    IntegralityFromMetric D large₂ X Cw Y Z cN Vm Ca Cq C0 C' Cl Cg cb Cu cT CT CA CA' Ce := by
  unfold IntegralityFromMetric
  intro hT hA hH
  have hA' := hA
  unfold Adm1 at hA'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hd, -, -, -, -, -, -, -⟩ := hA'
  exact theorem_S_of_column_estimates hCA hCl hm8 hCAm s1 (density_bound_of_local_density D X Z (k_ge_of_hyp hH) hd s3)
    (column_bound_of_decomposition D large₂ X Cw Y Z cN Vm s4) (constant_bound_of_massDataBound D large₂ X Cw Y Z cN s5) hAl hT hA hH
end Formalism.MainNotions.BridgeLemma
