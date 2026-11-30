-- Prove2me | solution 1 for RamanujanNested.reconstructCoeff_satisfies_recursion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:34.464998+00:00
-- url     : https://prove2.me/submissions/9258827d-7818-4dbb-92a9-4f62c0e6de85

module
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Definitions.hex_28.hex_02.Def_RamanujanNested_Reconstruction

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (R : ℕ → ℝ) (k : ℕ)
    (hRk1 : R (k + 1) ≠ 0) (hRk_nonneg : 0 ≤ R k) :
    R k = Real.sqrt (1 + reconstructCoeff R k * R (k + 1)) := by
  unfold reconstructCoeff
  rw [div_mul_cancel₀ (R k ^ 2 - 1) hRk1]
  rw [show (1 : ℝ) + (R k ^ 2 - 1) = R k ^ 2 by ring]
  exact (Real.sqrt_sq hRk_nonneg).symm
end RamanujanNested
