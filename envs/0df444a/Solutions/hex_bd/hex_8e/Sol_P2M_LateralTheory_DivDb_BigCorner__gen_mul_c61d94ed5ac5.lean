-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_BigCorner__gen_mul_c61d94ed5ac5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:55:52.710749+00:00
-- url     : https://prove2.me/submissions/c256f04d-bef3-45a3-b887-85b7a02fb08d

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
import Theorems.hex_bc.hex_e0.Thm_P2M_LateralTheory_DivDb_BigCorner__rmul_841abe3b2606
import Theorems.hex_72.hex_69.Thm_P2M_LateralTheory_DivDb_BigCorner__rinv__b11ffebc2fcd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.BigCorner₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.BigCorner₂
theorem _root_.solution (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) (hN : Normd ρ A)
    {x y : Mat C N} (hx : x ∈ gens ρ A) (hy : y ∈ gens ρ A) : x * y ∈ gens ρ A := by
  obtain ⟨a, ha, g, rfl⟩ := hx
  obtain ⟨b, hb, h, rfl⟩ := hy
  refine ⟨a * ((ρ g : Mat C N) * b * ρ g⁻¹), A.mul_mem ha (hN g b hb), g * h, ?_⟩
  have key : (ρ g⁻¹ : Mat C N) * (ρ g * ρ h) = ρ h := by rw [← mul_assoc, rinv', one_mul]
  rw [rmul]; simp only [mul_assoc, key]
end LateralTheory.DivDb.BigCorner₂
