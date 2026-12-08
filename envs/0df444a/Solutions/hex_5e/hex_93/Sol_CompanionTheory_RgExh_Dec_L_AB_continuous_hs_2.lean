-- Prove2me | solution 2 for CompanionTheory.RgExh.Dec.L.AB.continuous_hs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:31:00.340698+00:00
-- url     : https://prove2.me/submissions/7bb8bdfe-6cc8-4f89-8a08-789489c8d082

import Definitions.hex_40.hex_f0.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_HsConjTranspose
import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
import Theorems.hex_e6.hex_7f.Thm_Formalism_MainNotions_BridgeCPX_continuous_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}
theorem solution : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ => Formalism.REAL.hs X) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Formalism.REAL.hs; first | fun_prop | continuity | measurability | simp_all | aesop)
