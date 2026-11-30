-- Prove2me | solution 1 for GlobalTheory.RightInvCompl.exists_mul_eq_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:37.280078+00:00
-- url     : https://prove2.me/submissions/74e93bc0-ae1c-45b6-8d80-0498a7873301

import Mathlib
import Definitions.hex_50.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInverseCoordinateNormalForm
import Theorems.hex_51.hex_bb.Thm_GlobalTheory_RightInvCompl_exists_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.RightInvCompl
namespace GlobalTheory.RightInvCompl
theorem _root_.solution : ∀ (K : Type) [Field K] (N n : ℕ) (g : Matrix (Fin N) (Fin n) K) (c : Matrix (Fin n) (Fin N) K), g * c = 1 →
    N ≤ n ∧ ∃ M P : Matrix (Fin n) (Fin n) K, M * P = 1 ∧ P * M = 1 ∧ g * M = (Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0) := by
  intro K _ N n g c hgc
  have h : ∀ w, Matrix.toLin' g (Matrix.toLin' c w) = w := by
    intro w
    simp [Matrix.mulVec_mulVec, hgc]
  have hle : N ≤ n := by
    have := LinearMap.finrank_le_finrank_of_surjective (f := Matrix.toLin' g) (fun w => ⟨_, h w⟩)
    simpa using this
  refine ⟨hle, ?_⟩
  set J : Matrix (Fin N) (Fin n) K :=
    Matrix.of fun (j : Fin N) (k : Fin n) => if (j : ℕ) = (k : ℕ) then (1 : K) else 0 with hJ
  have hJJ : J * J.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hle i)]
    · simp [hJ, Matrix.one_apply, Fin.ext_iff, eq_comm]
    · intro b _ hb
      have : (i : ℕ) ≠ b := fun e => hb (Fin.ext e.symm)
      simp [hJ, this]
    · simp
  have h' : ∀ w, Matrix.toLin' J (Matrix.toLin' J.transpose w) = w := by
    intro w
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
  obtain ⟨e, he⟩ := exists_equiv _ _ _ _ h h'
  refine ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact LinearMap.ext he
end GlobalTheory.RightInvCompl
