-- Prove2me | solution 1 for GlobalTheory.DetEqv.OpenPart.chartMat_mul_blockMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:30:56.411301+00:00
-- url     : https://prove2.me/submissions/fb77a402-b3de-4503-8ceb-c78ee2c11d71

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.DetEqv.OpenPart
theorem _root_.solution {K : Type} [CommRing K] (u : Fin m → K) (s : K) (a : Fin n → K)
    (R : Matrix (Fin n) (Fin m) K) (c : Fin m → K) (g : Matrix (Fin m) (Fin m) K) :
    chartMat u s a R * blockMat c g = chartMat (c + u ᵥ* g) s a (R * g) := by
  ext i j
  refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [chartMat, blockMat, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  ring
end GlobalTheory.DetEqv.OpenPart
