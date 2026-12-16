-- Prove2me | solution 1 for QuantumChannel.isDensityMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:21:25.235124+00:00
-- url     : https://prove2.me/submissions/625a4376-5dd0-4c99-bb3b-23a71ef1c2d8

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel

open QAlgorithms

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace LIBX
theorem chan_density {iota kappa : Type} [Fintype iota] [DecidableEq iota]
    [Fintype kappa] (Phi : Superop iota kappa) (hPhi : IsChannel Phi)
    (rho : Matrix iota iota ℂ) (hrho : IsDensityMatrix rho) :
    IsDensityMatrix (Phi rho) := by
  obtain ⟨m, K, hk, hrep⟩ := hPhi
  rw [hrep rho, krausApply]
  constructor
  · refine Matrix.posSemidef_sum _ ?_
    intro j _
    have := hrho.1.conjTranspose_mul_mul_same (K j)ᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at this
  · have hterm : ∀ j, (K j * rho * (K j)ᴴ).trace = ((K j)ᴴ * K j * rho).trace :=
      fun j => Matrix.trace_mul_cycle (K j) rho ((K j)ᴴ)
    rw [Matrix.trace_sum]
    simp only [hterm]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hk, Matrix.one_mul, hrho.2]
end LIBX

theorem solution {iota kappa : Type} [Fintype iota] [DecidableEq iota]
    [Fintype kappa] (Phi : Superop iota kappa) (hPhi : IsChannel Phi)
    (rho : Matrix iota iota ℂ) (hrho : IsDensityMatrix rho) :
    IsDensityMatrix (Phi rho) :=
  LIBX.chan_density Phi hPhi rho hrho

end
