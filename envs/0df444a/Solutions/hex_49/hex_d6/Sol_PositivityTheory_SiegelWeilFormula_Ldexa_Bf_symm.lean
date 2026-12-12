-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexa.Bf_symm
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T20:30:58.926875+00:00
-- url     : https://prove2.me/submissions/e1d78922-bcde-41e1-aca4-fb8678ba2db4

import Definitions.hex_c4.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SDarb

set_option autoImplicit false

open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {m n : ℕ}

theorem solution {σ : E →ₐ[F] E} (hσ : ∀ a, σ (σ a) = a) (J : Matrix (Fin m) (Fin m) E)
    (u : ℤ) (hJ : ∀ i j, σ (J j i) = (u : E) * J i j) (X Z : Mx F E m n) :
    Bf σ J X Z = (u : AF F) * Bf σ J Z X := by
  have hcA : Function.Involutive (cA (F := F) σ) := by
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul r e => simp [cA, hσ]
    | add a b ha hb => simp only [map_add, ha, hb]
  let equiv := AlgEquiv.ofBijective (cA (F := F) σ) hcA.bijective
  have hJ' : ((incM F J).map (cA σ))ᵀ = (u : AF F) • incM F J := by
    ext i j
    change cA σ (inclR (F := F) (AF F) (J j i)) =
      (u : AF F) • inclR (F := F) (AF F) (J i j)
    calc
      _ = inclR (F := F) (AF F) (σ (J j i)) := by simp [cA, inclR]
      _ = _ := by rw [hJ, map_mul, map_intCast, Algebra.smul_def, map_intCast]
  have hZ : (Z.map (cA σ)).map (cA σ) = Z := by
    ext i j
    exact hcA (Z i j)
  let A := Xᵀ * incM F J * Z.map (cA σ)
  have hA : (A.map (cA σ))ᵀ = (u : AF F) • (Zᵀ * incM F J * X.map (cA σ)) := by
    dsimp only [A]
    rw [Matrix.map_mul, Matrix.map_mul, hZ, Matrix.transpose_mul, Matrix.transpose_mul,
      hJ', ← Matrix.transpose_map (M := Xᵀ), Matrix.transpose_transpose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  calc
    Bf σ J X Z = Algebra.trace (AF F) (AE F E) (cA σ A.trace) :=
      (Algebra.trace_eq_of_algEquiv equiv A.trace).symm
    _ = Algebra.trace (AF F) (AE F E) ((A.map (cA σ))ᵀ).trace := by
      rw [Matrix.trace_transpose, AddMonoidHom.map_trace]
    _ = (u : AF F) * Bf σ J Z X := by
      rw [hA, Matrix.trace_smul, map_smul, smul_eq_mul, Bf]
