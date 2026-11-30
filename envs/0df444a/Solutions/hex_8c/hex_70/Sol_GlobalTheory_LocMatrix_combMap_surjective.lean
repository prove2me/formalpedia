-- Prove2me | solution 1 for GlobalTheory.LocMatrix.combMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:24.913345+00:00
-- url     : https://prove2.me/submissions/fcd4d9ca-7183-4f8d-b188-9487679da3a0

import Mathlib
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_72.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsScalarTowerCenAlgebra
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CycleListPermInvariant
import Definitions.hex_88.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderTensorPadicFreeAlmostAll
import Theorems.hex_df.hex_c8.Thm_GlobalTheory_LocMatrix_tmul_smul_eq_cenMap_mul
import Theorems.hex_eb.hex_8f.Thm_GlobalTheory_LocMatrix_combMap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.LKInvGood
open GlobalTheory GlobalTheory.LocMatrix
namespace GlobalTheory.LocMatrix
theorem _root_.solution {F B : Type} [Field F] [NumberField F] [Ring B] [Algebra F B]
    [Algebra ℚ B] [IsScalarTower ℚ F B] (ℓ : ℕ) [Fact ℓ.Prime] {d : ℕ} (v : Module.Basis (Fin d) F B) :
    Function.Surjective (combMap (F := F) ℓ v) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul q b =>
    rw [← v.sum_repr b, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun i _ => ⟨Pi.single i (q ⊗ₜ[ℚ] v.repr b i), ?_⟩
    rw [combMap_apply, Finset.sum_eq_single i
      (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]) (by simp),
      Pi.single_eq_same, ← tmul_smul_eq_cenMap_mul]
  | add x y hx hy => exact add_mem hx hy
end GlobalTheory.LocMatrix
