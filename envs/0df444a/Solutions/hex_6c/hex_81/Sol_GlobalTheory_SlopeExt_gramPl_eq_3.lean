-- Prove2me | solution 3 for GlobalTheory.SlopeExt.gramPl_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:48:23.084946+00:00
-- url     : https://prove2.me/submissions/b79dc5f3-7caf-4190-a267-a58236727d26

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeExt
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [Fintype ι]
  [DecidableEq ι] (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K) {j : ℕ}
  (e : Fin j → V)
theorem solution : Formalism.HN.gramPl b X v e = (cols b X v e)ᴴ * cols b X v e := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Formalism.HN.gramPl; try unfold cols; first | rfl | ring | abel | norm_num | simp_all | grind)
