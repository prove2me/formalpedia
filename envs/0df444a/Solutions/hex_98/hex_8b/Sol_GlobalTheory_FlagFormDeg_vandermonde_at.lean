-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.vandermonde_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:18:54.76113+00:00
-- url     : https://prove2.me/submissions/2cf8e7b7-1ca5-4d62-b2ce-253459a12b27

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Theorems.hex_a1.hex_d7.Thm_GlobalTheory_FlagFormDeg_sum_card_Ioi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (τ : ι) :
    (∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (X (τ, b) - X (τ, a) : Pol ι N)) =
      (-1) ^ (N * (N - 1) / 2) * ∑ σ : Equiv.Perm (Fin N), C ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin N, X (τ, i) ^ (N - 1 - (σ i : ℕ)) := by
  have h := Matrix.det_projVandermonde (fun _ : Fin N => (1 : Pol ι N)) (fun i => X (τ, i))
  rw [← Matrix.det_transpose, Matrix.det_apply'] at h
  have h2 : ∑ σ : Equiv.Perm (Fin N), C ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin N, (X (τ, i) : Pol ι N) ^ (N - 1 - (σ i : ℕ)) =
      ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (X (τ, a) - X (τ, b) : Pol ι N) := by
    simp only [one_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.transpose_apply, Matrix.projVandermonde_apply, one_pow, one_mul, Fin.val_rev]
    congr 1
    omega
  rw [h2, ← sum_card_Ioi, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun b _ => by ring
end GlobalTheory.FlagFormDeg
