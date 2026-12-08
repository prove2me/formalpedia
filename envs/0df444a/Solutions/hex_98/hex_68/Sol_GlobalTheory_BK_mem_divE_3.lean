-- Prove2me | solution 3 for GlobalTheory.BK.mem_divE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:33.003318+00:00
-- url     : https://prove2.me/submissions/61d4e1ba-6d38-4c4e-89ec-ee7625551ea2

import Mathlib
import Definitions.hex_47.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InstTameDescentExponentDataPadicThree
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapMemNonZeroDivisorsAdicCompletion
import Definitions.hex_7c.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsEqAlgebraMapAddPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type} [Semiring R] [Module R (Vec K a ι)] [SMulCommClass R K⟦X⟧ (Vec K a ι)]
omit [IsUltrametricDist K] [Fintype ι] [DecidableEq ι]
theorem solution {n : ℕ} {W : Submodule R (Vec K a ι)} {y : Vec K a ι} :
    y ∈ divE l e n W ↔ E K l e ^ n • y ∈ W := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold divE; first | tauto | simp_all | grind | aesop)
