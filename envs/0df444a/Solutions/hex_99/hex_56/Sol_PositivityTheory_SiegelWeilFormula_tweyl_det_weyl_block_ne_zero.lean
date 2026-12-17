-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.tweyl.det_weyl_block_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:49:07.779483+00:00
-- url     : https://prove2.me/submissions/16780516-8da8-431b-9d1a-e04530978b28

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem solution {n : ℕ} (ε : ℤˣ) :
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) E) (1 : Matrix (Fin n) (Fin n) E) (((ε : ℤ) : E) • (1 : Matrix (Fin n) (Fin n) E)) (0 : Matrix (Fin n) (Fin n) E)).det ≠ 0 := by
  have hu : IsUnit ((ε : ℤ) : E) := (Units.isUnit ε).map (Int.castRingHom E)
  obtain ⟨u, hu'⟩ := hu
  set c : E := ((ε : ℤ) : E) with hc
  have hc0 : c ≠ 0 := by rw [← hu']; exact u.ne_zero
  have hprod : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) E) 1 (c • (1 : Matrix (Fin n) (Fin n) E)) 0 *
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) E) (c⁻¹ • (1 : Matrix (Fin n) (Fin n) E)) 1 0 = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [hc0, ← Matrix.fromBlocks_one]
  intro h0
  have := congrArg Matrix.det hprod
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

