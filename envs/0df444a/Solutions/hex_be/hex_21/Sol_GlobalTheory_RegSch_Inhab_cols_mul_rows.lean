-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.cols_mul_rows
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:48:59.816364+00:00
-- url     : https://prove2.me/submissions/acad703b-1852-46e0-a7c8-9eadd332cc26

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
open Matrix Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] (σ : A →+* A) {n m k : Type}
variable [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m] [DecidableEq k]
theorem solution {s u : A} (h : 2 * (s * u) = 1) {x y : Matrix n k A} {z : Matrix n m A} {p q : Matrix k n A}
    {r : Matrix m n A} (h1 : x ⬝ p + z ⬝ r + y ⬝ q = 1) (e : n ≃ (k ⊕ m) ⊕ k) :
    (frameCols s x y z).submatrix id e ⬝ (frameRows u p q r).submatrix e id = 1 := by
  rw [submatrix_mul_equiv, submatrix_id_id, frameCols, frameRows, fromCols_mul_fromRows, fromCols_mul_fromRows, ← h1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  linear_combination (norm := module) h • (x ⬝ p + y ⬝ q)
