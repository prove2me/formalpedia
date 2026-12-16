-- Prove2me | solution 1 for BenyOreshkov.AQEC.isChannel_iff_stinespring
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:26:13.000046+00:00
-- url     : https://prove2.me/submissions/8db9c70e-1be9-4ba5-869a-91e82cff57cd

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_65.hex_a3.Def_BenyOreshkov_AQEC_stinespringMap

open Matrix QAlgorithms WildeQIT
open scoped Matrix ComplexConjugate

set_option autoImplicit false

noncomputable section

namespace LIBSTN

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The matrix whose `(y,j)` row is the `j`-th Kraus operator's `y` row. -/
def stack {m : ℕ} (K : Fin m → Matrix Y X ℂ) : Matrix (Y × Fin m) X ℂ :=
  Matrix.of fun p x => K p.2 p.1 x

/-- The Kraus family read off the rows of an isometry. -/
def unstack {r : ℕ} (W : Matrix (Y × Fin r) X ℂ) (j : Fin r) : Matrix Y X ℂ :=
  Matrix.of fun y x => W (y, j) x

@[simp] theorem unstack_stack {m : ℕ} (K : Fin m → Matrix Y X ℂ) : unstack (stack K) = K := by
  funext j; ext y x; rfl

@[simp] theorem stack_unstack {r : ℕ} (W : Matrix (Y × Fin r) X ℂ) : stack (unstack W) = W := by
  ext p x; rfl

/-- Stacking turns the Kraus normalisation into the isometry condition. -/
theorem conjTranspose_stack_mul {m : ℕ} (K : Fin m → Matrix Y X ℂ) :
    (stack K)ᴴ * (stack K) = ∑ j, (K j)ᴴ * K j := by
  ext x x'
  rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [Matrix.conjTranspose_apply, stack, Matrix.of_apply]

/-- Stacking turns the Kraus action into the Stinespring action. -/
theorem stinespringMap_stack {m : ℕ} (K : Fin m → Matrix Y X ℂ) (rho : Matrix X X ℂ) :
    BenyOreshkov.AQEC.stinespringMap (stack K) rho = krausApply K rho := by
  ext y y'
  simp only [BenyOreshkov.AQEC.stinespringMap, partialTraceRight, Matrix.of_apply, krausApply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, stack,
    Finset.sum_mul, Finset.mul_sum]

/-- **A superoperator is a channel exactly when it has a Stinespring form.** -/
theorem isChannel_iff_stinespring (R : Superop X Y) :
    IsChannel R ↔ ∃ (r : ℕ) (W : Matrix (Y × Fin r) X ℂ), Wᴴ * W = 1 ∧
      ∀ rho, R rho = BenyOreshkov.AQEC.stinespringMap W rho := by
  constructor
  · rintro ⟨m, K, hk, hrep⟩
    refine ⟨m, stack K, ?_, ?_⟩
    · rw [conjTranspose_stack_mul]; exact hk
    · intro rho; rw [hrep rho, stinespringMap_stack]
  · rintro ⟨r, W, hiso, hrep⟩
    refine ⟨r, unstack W, ?_, ?_⟩
    · show (∑ j, (unstack W j)ᴴ * unstack W j) = 1
      rw [← conjTranspose_stack_mul, stack_unstack]; exact hiso
    · intro rho
      rw [hrep rho, ← stack_unstack W, stinespringMap_stack, stack_unstack]

end LIBSTN

/-- A superoperator is a quantum channel exactly when it admits a Stinespring form. -/
theorem solution {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (R : Superop X Y) :
    IsChannel R ↔ ∃ (r : ℕ) (W : Matrix (Y × Fin r) X ℂ), Wᴴ * W = 1 ∧
      ∀ ρ, R ρ = BenyOreshkov.AQEC.stinespringMap W ρ :=
  LIBSTN.isChannel_iff_stinespring R

end
