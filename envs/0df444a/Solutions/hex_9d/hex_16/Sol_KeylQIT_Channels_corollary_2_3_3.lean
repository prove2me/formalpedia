-- Prove2me | solution 1 for KeylQIT.Channels.corollary_2_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:09:31.32477+00:00
-- url     : https://prove2.me/submissions/3ba9b373-9c11-4010-ae16-9e263247c4d8

import Mathlib
import Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive

open scoped Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

theorem keyl233_main {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : KeylQIT.Channels.IsCompletelyPositive T) :
    ∃ (N : ℕ) (V : Fin N → Matrix n1 n2 ℂ),
      N ≤ Fintype.card n1 * Fintype.card n2 ∧
      ∀ A : Matrix n1 n1 ℂ, T A = ∑ j, (V j)ᴴ * A * V j := by
  classical
  set r := Fintype.card n1 with hr
  let e := Fintype.equivFin n1
  let ψ : n1 × Fin r → ℂ := fun x => if x.1 = e.symm x.2 then 1 else 0
  have hC := hT r _ (Matrix.posSemidef_vecMulVec_self_star ψ)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  let f := Fintype.equivFin (n2 × Fin r)
  refine ⟨Fintype.card (n2 × Fin r), fun m => Matrix.of fun i k => B (f.symm m) (k, e i), ?_, ?_⟩
  · simp [Fintype.card_prod, Fintype.card_fin, r, mul_comm]
  · intro A
    have hent : ∀ i j k l, T (Matrix.single i j 1) k l =
        ∑ m, star (B m (k, e i)) * B m (l, e j) := by
      intro i j k l
      have h1 := congrFun (congrFun hB (k, e i)) (l, e j)
      have h2 : KeylQIT.Channels.tensorId T r (Matrix.vecMulVec ψ (star ψ)) (k, e i) (l, e j) =
          T (Matrix.single i j 1) k l := by
        have h3 : (fun i' j' => (Matrix.vecMulVec ψ (star ψ)) (i', e i) (j', e j)) = Matrix.single i j (1 : ℂ) := by
          ext i' j'
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, ψ, Equiv.symm_apply_apply,
            Matrix.single_apply]
          by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, eq_comm]
        simp only [KeylQIT.Channels.tensorId]
        rw [h3]
      rw [← h2, h1, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply]
    ext k l
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    have hs : ∀ i j, Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by
      intro i j
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [hs, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hent]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Fintype.sum_equiv f.symm _ (fun m => ∑ j, (∑ i, star (B m (k, e i)) * A i j) * B m (l, e j))
      (fun _ => rfl)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun m _ => ?_))
    ring

theorem solution {n1 n2 : Type} [Fintype n1] [DecidableEq n1] [Fintype n2] [DecidableEq n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (hT : KeylQIT.Channels.IsCompletelyPositive T) :
    ∃ (N : ℕ) (V : Fin N → Matrix n1 n2 ℂ),
      N ≤ Fintype.card n1 * Fintype.card n2 ∧
      ∀ A : Matrix n1 n1 ℂ, T A = ∑ j, (V j)ᴴ * A * V j :=
  keyl233_main T hT
