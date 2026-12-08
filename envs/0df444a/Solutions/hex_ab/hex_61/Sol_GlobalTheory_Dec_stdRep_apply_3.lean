-- Prove2me | solution 3 for GlobalTheory.Dec.stdRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:57.862593+00:00
-- url     : https://prove2.me/submissions/a5c98b5b-01df-4c56-bc3a-c274dcf1c494

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec
variable {n : ℕ}
theorem solution (y : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    stdRep y v i = ∑ j, y i j * v j := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold stdRep; first | rfl | simp_all | ring | omega | grind | aesop)
