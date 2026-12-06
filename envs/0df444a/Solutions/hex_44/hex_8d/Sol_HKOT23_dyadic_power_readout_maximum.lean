-- Prove2me | solution 1 for HKOT23.dyadic_power_readout_maximum
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:26:37.824255+00:00
-- url     : https://prove2.me/submissions/1453e277-38f3-4b77-8071-9e435c972ef3

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery

import Theorems.hex_2d.hex_68.Thm_section5_integer_power_operator
import Theorems.hex_53.hex_91.Thm_section5_dyadic_max_score_column
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix ContinuousLinearMap InnerProductSpace

private theorem integer_column_entry {n : ℕ} (A : Section5IntegerMatrix n) (i j : Fin n) :
    A.operator (section5_coordinate_ket j) i = (A.re i j:ℂ)+(A.im i j:ℂ)*Complex.I := by
  classical
  have he (k : Fin n) : (section5_coordinate_ket j) k = if k = j then 1 else 0 := by
    simp [section5_coordinate_ket, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  change (∑ k : Fin n, A.toRational.toComplex i k * (section5_coordinate_ket j) k) = _
  rw [Finset.sum_eq_single j]
  · simp [he, Section5IntegerMatrix.toRational, Section5RationalMatrix.toComplex]
  · intro k _ hkj
    simp [he, hkj]
  · exact fun h => (h (Finset.mem_univ _)).elim
theorem solution
    {b m : ℕ} (P : HKOT23.PureTomography b m)
    (z : Qubits (P.seedBits+m*b+P.workspace))
    (B : Section5IntegerMatrix (2^b)) (q t : ℕ) (j : Fin (2^b))
    (hf : P.fractionalBits = q*t)
    (hr : ∀ i, readFp (P.realWires ((bitsEquivFin b).symm i)) P.fractionalBits z =
      ((B.power t).re i j:ℝ)/(2:ℝ)^P.fractionalBits)
    (hi : ∀ i, readFp (P.imagWires ((bitsEquivFin b).symm i)) P.fractionalBits z =
      ((B.power t).im i j:ℝ)/(2:ℝ)^P.fractionalBits)
    (hmax : ∀ i, (B.power t).columnScore i ≤ (B.power t).columnScore j) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquivFin b)) (P.rawEstimate z) =
      (B.dyadicOperator q^t) (section5_coordinate_ket j) ∧
    ∀ i, ‖(B.dyadicOperator q^t) (section5_coordinate_ket i)‖ ≤
      ‖(B.dyadicOperator q^t) (section5_coordinate_ket j)‖ := by
  refine ⟨?_, section5_dyadic_max_score_column B q t j hmax⟩
  have hp : B.dyadicOperator q^t = ((2:ℂ)^(q*t))⁻¹ • (B.power t).operator := by
    rw [Section5IntegerMatrix.dyadicOperator, smul_pow, inv_pow, ← pow_mul,
      section5_integer_power_operator]
  ext i
  rw [hp, _root_.smul_apply]
  change ((readFp (P.realWires ((bitsEquivFin b).symm i)) P.fractionalBits z : ℝ) : ℂ) +
    Complex.I * ((readFp (P.imagWires ((bitsEquivFin b).symm i)) P.fractionalBits z : ℝ) : ℂ) =
    ((2:ℂ)^(q*t))⁻¹ * (B.power t).operator (section5_coordinate_ket j) i
  rw [hr i, hi i, hf, integer_column_entry]
  push_cast
  simp only [div_eq_mul_inv]
  ring
