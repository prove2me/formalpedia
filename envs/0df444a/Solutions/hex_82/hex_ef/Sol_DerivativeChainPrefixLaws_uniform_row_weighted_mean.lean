-- Prove2me | solution 1 for DerivativeChainPrefixLaws.uniform_row_weighted_mean
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:44:42.521671+00:00
-- url     : https://prove2.me/submissions/643572c7-767f-4e2f-8485-df2336357418

import Mathlib
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Theorems.hex_e7.hex_a5.Thm_DerivativeChainPrefixLaws_uniform_step_centroid
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section



theorem uniform_row_centroid (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n, UniformPolynomialStep r k) (h : ℕ) (hh : h ≤ n) :
    complexCentroid (r h)=r 0 0 := by
  induction h with
  | zero => simp [complexCentroid]
  | succ h ih =>
    rw [uniform_step_centroid r h (hstep h (by omega)),ih (by omega)]













end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate
namespace DerivativeChainPrefixLaws
noncomputable section

theorem uniform_row_sum (r : ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n, UniformPolynomialStep r k) (h : ℕ) (hh : h ≤ n) :
    (∑ j : Fin (h+1), r h j)=(h+1:ℂ)*r 0 0 := by
  have hc := uniform_row_centroid r n hstep h hh
  have hn : (h+1:ℂ) ≠ 0 := by exact_mod_cast (show h+1 ≠ 0 by omega)
  have hs := (div_eq_iff hn).mp hc
  simpa only [mul_comm] using hs







end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate
open DerivativeChainPrefixLaws




theorem solution (r : _root_.DerivativeChainContinuation.ComplexRootRows) (n : ℕ)
    (hstep : ∀ k<n, _root_.DerivativeChainContinuation.UniformPolynomialStep r k) (h : ℕ) (hh : h ≤ n) :
    (∑ j : Fin (h+1), (((h+1:ℝ)⁻¹:ℝ):ℂ)*r h j)=r 0 0 := by
  rw [← Finset.mul_sum,_root_.DerivativeChainPrefixLaws.uniform_row_sum r n hstep h hh]
  have hn : (h+1:ℂ) ≠ 0 := by exact_mod_cast (show h+1 ≠ 0 by omega)
  push_cast
  rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
