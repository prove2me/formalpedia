-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_EnvStab__normd_0e4840d29ff6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:55:13.688311+00:00
-- url     : https://prove2.me/submissions/34c4f37c-1c98-4d85-9914-dc2c827b3b40

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_c8.hex_75.Def_Development_EtaleCohomology_DivisorCycles_CoeMulInv
import Theorems.hex_12.hex_01.Thm_P2M_LateralTheory_DivDb_EnvStab__coe_mul_inv_d09cca0c7629
import Theorems.hex_1d.hex_73.Thm_P2M_LateralTheory_DivDb_EnvStab__coe_inv_mul_e26b3d9843f2
import Theorems.hex_26.hex_73.Thm_P2M_LateralTheory_DivDb_EnvStab__lie_conj_7b01d2fcb407

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.EnvStab₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N : ℕ}
namespace LateralTheory.DivDb.EnvStab₂
theorem _root_.solution (hC : Chain) (ρ : Γ →* GL (Fin N) C) : Normd ρ (env ρ) := by
  intro g a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (lie_conj hC ρ g x hx)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, coe_mul_inv]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) r
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.add_mul]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have : ((ρ g : GL (Fin N) C) : Mat C N) * (x * y) * ((ρ g⁻¹ : GL (Fin N) C) : Mat C N)
        = (((ρ g : GL (Fin N) C) : Mat C N) * x * ((ρ g⁻¹ : GL (Fin N) C) : Mat C N)) *
          (((ρ g : GL (Fin N) C) : Mat C N) * y * ((ρ g⁻¹ : GL (Fin N) C) : Mat C N)) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((ρ g⁻¹ : GL (Fin N) C) : Mat C N), coe_inv_mul, Matrix.one_mul]
    rw [this]; exact Subalgebra.mul_mem _ hx hy
end LateralTheory.DivDb.EnvStab₂
