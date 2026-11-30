-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HeckeEqv.polySlash_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:57:24.458135+00:00
-- url     : https://prove2.me/submissions/bdf3b009-cdc9-4e7b-98f8-4cd540a5372a

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_ae.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlashStatement
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionMatrixMulStatement
import Definitions.hex_5f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromIFinsetSumStatement
import Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesRightMulPermutesCosetsStatement
import Definitions.hex_40.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlRepresentativesRightMulPermStatement
import Definitions.hex_60.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixNormalizesGammaOneGammaZeroLevelStatement
import Definitions.hex_90.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeriodMapEquivariant
import Theorems.hex_d3.hex_a7.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_mem_of_natDegree_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HeckeEqv
namespace GlobalTheory.HeckeFamilyMatrices.HeckeEqv
theorem _root_.solution (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) : slP w g p ∈ degreeLT ℂ (w + 1) := by
  simp only [slP, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  refine Submodule.smul_mem _ _ (mem_of_natDegree_le ?_)
  have hi' : i ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine natDegree_mul_le.trans ?_
  have h1 := (natDegree_pow_le (p := C ((g 0 0 : ℤ) : ℂ) * X + C ((g 0 1 : ℤ) : ℂ)) (n := i)).trans
    (Nat.mul_le_mul_left i (natDegree_linear_le))
  have h2 := (natDegree_pow_le (p := C ((g 1 0 : ℤ) : ℂ) * X + C ((g 1 1 : ℤ) : ℂ)) (n := w - i)).trans
    (Nat.mul_le_mul_left (w - i) (natDegree_linear_le))
  omega
end GlobalTheory.HeckeFamilyMatrices.HeckeEqv
