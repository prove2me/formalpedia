-- Prove2me | solution 1 for GlobalTheory.RestDegree.sum_extendByZero_fin_eq_sum_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:49:47.620466+00:00
-- url     : https://prove2.me/submissions/667728af-e051-4835-a6b7-d3b24361a4da

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizes
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqF
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightRestDegreeAfterGapsBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
noncomputable section
open GlobalTheory GlobalTheory.RestDegree
namespace GlobalTheory.RestDegree
theorem _root_.solution {p : ℕ} (l : Fin p → ℕ) : (∑ i, (l i : ℝ)) = ∑ i ∈ Finset.range p, (ext0 l i : ℝ) := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ext0
  rw [dif_pos i.2]
end GlobalTheory.RestDegree
