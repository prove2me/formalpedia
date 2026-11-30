-- Prove2me | solution 1 for RamanujanNested.reconstructCoeff_chainClosedForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:37.269803+00:00
-- url     : https://prove2.me/submissions/b472030d-af4e-482d-a1e9-87369f1acf88

module
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Definitions.hex_28.hex_02.Def_RamanujanNested_Reconstruction

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (N k : ℕ) (hN : 2 ≤ N) :
    reconstructCoeff (chainClosedForm N) k = (N : ℝ) + (k : ℝ) - 2 := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpos : (0 : ℝ) < (N : ℝ) + (k : ℝ) := by linarith
  have hsucc : chainClosedForm N (k + 1) = (N : ℝ) + (k : ℝ) := by
    unfold chainClosedForm; push_cast; ring
  have hcf : chainClosedForm N k = (N : ℝ) + (k : ℝ) - 1 := rfl
  unfold reconstructCoeff
  rw [hsucc, hcf]
  have hnum : ((N : ℝ) + (k : ℝ) - 1) ^ 2 - 1 =
      ((N : ℝ) + (k : ℝ) - 2) * ((N : ℝ) + (k : ℝ)) := by ring
  rw [hnum, mul_div_assoc, div_self (ne_of_gt hpos), mul_one]
end RamanujanNested
