-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.rows_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:08.034685+00:00
-- url     : https://prove2.me/submissions/31d700d0-7917-492b-b439-23eebc9e52dd

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_ca.hex_c6.Thm_GlobalTheory_RegSch_Inhab_cT_fromRows
import Theorems.hex_cd.hex_93.Thm_GlobalTheory_RegSch_Inhab_cT_smul_add
import Theorems.hex_d6.hex_1b.Thm_GlobalTheory_RegSch_Inhab_cT_smul_sub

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
theorem solution (φ : A →+* B) {u : A} (h : σ u = u) (hu : φ (2 * (u * u)) = 1) (p q : Matrix k n A) (r : Matrix m n A)
    (e : n ≃ (k ⊕ m) ⊕ k) :
    (cT σ ((frameRows u p q r).submatrix e id) ⬝ (frameRows u p q r).submatrix e id).map φ =
      (cT σ p ⬝ p + cT σ r ⬝ r + cT σ q ⬝ q).map φ := by
  have h2 : cT σ ((frameRows u p q r).submatrix e id) ⬝ (frameRows u p q r).submatrix e id =
      cT σ (frameRows u p q r) ⬝ frameRows u p q r := submatrix_mul_equiv (cT σ (frameRows u p q r)) _ id e id
  have h3 : cT σ (frameRows u p q r) ⬝ frameRows u p q r =
      (2 * (u * u)) • (cT σ p ⬝ p) + cT σ r ⬝ r + (2 * (u * u)) • (cT σ q ⬝ q) := by
    rw [frameRows, cT_fromRows, cT_fromRows, fromCols_mul_fromRows, fromCols_mul_fromRows, cT_smul_add σ h, cT_smul_sub σ h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    module
  rw [h2, h3]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul φ (2 * (u * u)), hu, one_mul]
