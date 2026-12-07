-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_clock_inverse_fourier_column
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:29:03.927275+00:00
-- url     : https://prove2.me/submissions/a439626b-691a-4198-8465-b8ba253e2738

import Mathlib
import Definitions.hex_4f.hex_db.Def_Section5Verified_Section5QuadraticPhase
import Definitions.hex_e3.hex_a1.Def_QAlgorithms_Defs_Fourier

open QAlgorithms
set_option autoImplicit false

theorem solution (q k : ℕ) (hk : k < 2^q) (y : Qubits q) :
    (star (qftQubits q)) y (natToBits q k) =
      (∏ j : Fin q, section5_phase
        (if y j then -2*Real.pi*(k:ℝ)*(2:ℝ)^(q-1-j.val)/(2:ℝ)^q else 0)) /
        (Real.sqrt ((2:ℝ)^q) : ℂ) := by
  let M : ℝ := (2:ℝ)^q
  let a : Fin q → ℝ := fun j => if y j then (2:ℝ)^(q-1-j.val) else 0
  have ha : (∑ j, a j) = (bitsToNat y : ℝ) := by
    unfold bitsToNat
    simp only [Nat.cast_sum,a]
    apply Finset.sum_congr rfl
    intro j _
    cases h : y j <;> simp [h]
  have hk' : (bitsEquivFin q (natToBits q k) : ℕ) = k := by
    unfold natToBits
    rw [Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hk
  change starRingEnd ℂ (qftQubits q (natToBits q k) y) = _
  unfold qftQubits
  rw [Matrix.submatrix_apply,qftMatrix_apply,hk',bitsEquivFin_apply,Nat.cast_mul]
  rw [map_div₀,← Complex.exp_conj]
  push_cast
  simp only [map_div₀,map_mul,map_ofNat,map_natCast,map_pow,Complex.conj_ofReal,Complex.conj_I]
  let d : ℝ := -2*Real.pi*(k:ℝ)/M
  have ht (j : Fin q) : (if y j then -2*Real.pi*(k:ℝ)*(2:ℝ)^(q-1-j.val)/(2:ℝ)^q else 0) = d*a j := by
    cases h : y j <;> simp [a,d,h,M] <;> ring
  simp_rw [ht,section5_phase,← Complex.exp_sum]
  have hs : (∑ j : Fin q, ((d*a j : ℝ) : ℂ)*Complex.I) = (((d*(bitsToNat y : ℝ) : ℝ) : ℂ)*Complex.I) := by
    rw [← Finset.sum_mul,← Complex.ofReal_sum,← Finset.mul_sum,ha]
  rw [hs]
  congr 2
  unfold d M
  push_cast
  ring
