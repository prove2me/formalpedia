-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.DegLam.det_compress
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:17:47.671159+00:00
-- url     : https://prove2.me/submissions/36aff6f3-7fe9-4508-9bd2-112b4bc9e18e

import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_20.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeMulIdempotentRange
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.DegLam
variable {R : Type} [CommRing R] {n k : ℕ}
theorem _root_.solution (A : Matrix (Fin n) (Fin k) R) (N : Matrix (Fin k) (Fin n) R) (hNA : N * A = 1)
    (t : GL (Fin n) R) (ht : t.val * (A * N) = (A * N) * t.val) :
    (compress A N hNA t ht).val.det = (1 + (A * N) * (t.val - 1)).det  := by
  have hc : (compress A N hNA t ht).val = N * t.val * A := rfl
  have h1 : N * t.val * A = 1 + N * ((t.val - 1) * A) := by
    calc N * t.val * A = N * t.val * A - N * A + 1 := by rw [hNA]; abel
      _ = 1 + N * ((t.val - 1) * A) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
        abel
  have hcomm : (t.val - 1) * (A * N) = (A * N) * (t.val - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, ht, Matrix.mul_one, Matrix.one_mul]
  rw [hc, h1, Matrix.det_one_add_mul_comm N ((t.val - 1) * A), Matrix.mul_assoc, hcomm]

