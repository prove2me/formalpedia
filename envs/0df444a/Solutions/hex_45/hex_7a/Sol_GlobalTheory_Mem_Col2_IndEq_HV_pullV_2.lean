-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.IndEq.HV_pullV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:47:49.238129+00:00
-- url     : https://prove2.me/submissions/95ae848a-ac7b-452e-8f82-1fb9e672f60e

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Theorems.hex_ac.hex_0d.Thm_GlobalTheory_Mem_Col2_IndEq_toMatrix_unitary
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mem_Col2_IndEq_pullV_eq
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_Mem_Col2_IndEq_HV_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT GlobalTheory.Mem.Col2.JetEx GlobalTheory.MomT.ThShape
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IndEq
variable {X : Fields} (A : Amb X) {a b : ℕ}
namespace GlobalTheory.Mem.Col2.IndEq
theorem _root_.solution (hX : X.Ok) (γ : UF X.E a) (γ' : UF X.E b) (z w : VCx X.Tau a b) :
    HV A.sc (A.pullV a b γ.1 γ'.1 z) (A.pullV a b γ.1 γ'.1 w) = HV A.sc z w := by
  rw [HV_trace, HV_trace]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 := mul_eq_one_comm.1 (toMatrix_unitary γ.2 (X.embC A.σ₀ τ) (hX.conjE _))
  have h2 := toMatrix_unitary (γ'⁻¹).2 (X.embC A.σ₀ τ) (hX.conjE _)
  change ((LinearMap.toMatrix' γ'.1.symm.toLinearMap).map _).conjTranspose * (LinearMap.toMatrix' γ'.1.symm.toLinearMap).map _ = 1 at h2
  rw [pullV_eq, pullV_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.map _ _) (Matrix.conjTranspose _), h1, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, h2, Matrix.mul_one]
end GlobalTheory.Mem.Col2.IndEq
