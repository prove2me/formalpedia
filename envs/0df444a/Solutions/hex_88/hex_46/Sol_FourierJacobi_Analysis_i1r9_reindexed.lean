-- Prove2me | solution 1 for FourierJacobi.Analysis.i1r9_reindexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:04:16.479678+00:00
-- url     : https://prove2.me/submissions/eb8cdf5f-0e20-4c29-89e6-399ae5d52f8c

import Definitions.hex_2f.hex_c5.Def_FourierJacobi_Analysis_MasterSeries
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
import Theorems.hex_7a.hex_ca.Thm_FourierJacobi_Analysis_i1r9_cartan
import Theorems.hex_0f.hex_3b.Thm_FourierJacobi_Analysis_i0NegativeRowEquiv_val
import Theorems.hex_7d.hex_f5.Thm_FourierJacobi_Analysis_masterTerm_zero
import Theorems.hex_0d.hex_00.Thm_FourierJacobi_Analysis_shellMonomial_zero
attribute [local simp] FourierJacobi.Analysis.i0NegativeRowEquiv_val
attribute [local simp] FourierJacobi.Analysis.masterTerm_zero
attribute [local simp] FourierJacobi.Analysis.shellMonomial_zero



set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FourierJacobi.Analysis
theorem _root_.solution (t d U V T : ℂ)  (depth : ℕ)
    (n : ℕ × ℕ × ℕ) :
    i1Raw t d U V T (i1r9Equiv n).val depth = ((1 - t ^ 2) ^ 3 * (T * U)^2 * t^2) * (T * V * t / d) ^ n.1 * ((T * V) ^ 2 * t ^ 2) ^ n.2.1 * (T * U * t ^ 2) ^ n.2.2 := by
  rcases n with ⟨a, b, c⟩
  unfold i1Raw
  
  rw [i1r9_cartan]
  
  simp only [i1r9Equiv_val]
  have he : 3 * (-(a : ℤ)) + 2 * (-2*(b : ℤ)-(c : ℤ)-2) + 2 * (-(b : ℤ)-(c : ℤ)-2) +
      3 * (2*(-2*(b : ℤ)-(c : ℤ)-2)-4*(-(b : ℤ)-(c : ℤ)-2)) + 4 * (2*(-(b : ℤ)-(c : ℤ)-2)-2*(-2*(b : ℤ)-(c : ℤ)-2)-(-(a : ℤ))) - 2 = ((a+2*b+2*c+2 : ℕ) : ℤ) := by omega
  have hk : -(a : ℤ) = -((a : ℕ) : ℤ) := by omega
  have hb : 2*(-(b : ℤ)-(c : ℤ)-2)-2*(-2*(b : ℤ)-(c : ℤ)-2)-(-(a : ℤ)) = ((a+2*b : ℕ) : ℤ) := by omega
  have hl : (2*(-2*(b : ℤ)-(c : ℤ)-2)-4*(-(b : ℤ)-(c : ℤ)-2)) / 2 = ((c+2 : ℕ) : ℤ) := by omega
  rw [he, hl, hb]
  try rw [hk]
  
  simp only [zpow_neg, zpow_natCast, zpow_ofNat, pow_add, pow_mul, mul_pow,
    pow_one, pow_zero, one_mul, mul_one, mul_inv_rev, div_eq_mul_inv, inv_pow]
  ring
end FourierJacobi.Analysis
