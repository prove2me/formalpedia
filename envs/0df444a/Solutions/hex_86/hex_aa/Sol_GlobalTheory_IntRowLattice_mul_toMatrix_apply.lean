-- Prove2me | solution 1 for GlobalTheory.IntRowLattice.mul_toMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:11:06.330408+00:00
-- url     : https://prove2.me/submissions/64892ca5-d770-488f-b73b-fac7139e01a3

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IntRowLattice
theorem _root_.solution {n d : ℕ} (bK : Module.Basis (Fin d) k (Fin d → k)) (Y : Matrix (Fin n) (Fin d) k) (i j) :
    (Y * (bK.toMatrix (Pi.basisFun k (Fin d)))ᵀ) i j = bK.repr (Y i) j := by
  conv_rhs => rw [← (Pi.basisFun k (Fin d)).sum_repr (Y i)]
  simp [Matrix.mul_apply, Module.Basis.toMatrix_apply, Finsupp.smul_apply, mul_comm]
end GlobalTheory.IntRowLattice
