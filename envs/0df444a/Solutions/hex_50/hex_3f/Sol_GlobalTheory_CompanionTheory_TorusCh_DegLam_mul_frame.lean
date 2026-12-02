-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.DegLam.mul_frame
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:08:01.942933+00:00
-- url     : https://prove2.me/submissions/0a725492-5bac-46bf-a6d5-3cb1ffe1008f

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
    t.val * A = A * (compress A N hNA t ht).val  := by
  have h1 : A * N * A = A := by rw [Matrix.mul_assoc, hNA, Matrix.mul_one]
  have h2 : t.val * A = A * (N * t.val * A) := by
    calc t.val * A = t.val * (A * N * A) := by rw [h1]
      _ = (t.val * (A * N)) * A := by simp only [Matrix.mul_assoc]
      _ = ((A * N) * t.val) * A := by rw [ht]
      _ = A * (N * t.val * A) := by simp only [Matrix.mul_assoc]
  first
    | exact h2
    | (rw [h2]; rfl)
    | (rw [h2]; simp [GlobalTheory.CompanionTheory.TorusCh.DegLam.compress])

