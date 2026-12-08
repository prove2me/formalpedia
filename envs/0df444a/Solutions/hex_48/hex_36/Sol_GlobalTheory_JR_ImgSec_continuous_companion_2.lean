-- Prove2me | solution 2 for GlobalTheory.JR.ImgSec.continuous_companion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:03.624579+00:00
-- url     : https://prove2.me/submissions/9ce89704-1b17-4b3b-8c0a-10b2b83ad5f8

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_aa.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompanionMatrixOfCoeffsPowMulVecFirstBasisVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.ImgSec
variable {k : Type} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] {r : ℕ}
theorem solution : Continuous (fun p : Fin r → k => companion p) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold companion; first | fun_prop | continuity | measurability | simp_all | aesop)
