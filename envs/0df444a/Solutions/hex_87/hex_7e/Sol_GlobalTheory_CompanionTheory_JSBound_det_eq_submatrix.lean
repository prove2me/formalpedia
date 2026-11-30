-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.det_eq_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:53:10.615156+00:00
-- url     : https://prove2.me/submissions/a6463071-85ab-4758-8b0a-ba4e2738bcf0

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Iwasawa PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSBound
variable {F : Type} [Field F] {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution {k : ℕ} (hk : k + 1 ≤ n) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i j : Fin n, k + 1 ≤ (i : ℕ) → M i j = (1 : Matrix (Fin n) (Fin n) F) i j) :
    M.det = (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  have hblk : ∀ i, ¬((i : Fin n) : ℕ) < k + 1 → ∀ j, ((j : Fin n) : ℕ) < k + 1 → M i j = 0 := by
    intro i hi j hj
    rw [hM i j (by omega), Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
  rw [Matrix.twoBlockTriangular_det M (fun i => (i : ℕ) < k + 1) hblk]
  have hone : Matrix.toSquareBlockProp M (fun i => ¬((i : Fin n) : ℕ) < k + 1) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.toSquareBlockProp, Matrix.toBlock_apply, hM i j (by omega)]
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h (congrArg Subtype.val e))]
  rw [hone, Matrix.det_one, mul_one]
  let e : Fin (k + 1) ≃ {i : Fin n // (i : ℕ) < k + 1} :=
    { toFun := fun i => ⟨Fin.castLE hk i, i.2⟩
      invFun := fun i => ⟨i.1, i.2⟩
      left_inv := fun i => rfl
      right_inv := fun i => rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  rfl
end GlobalTheory.CompanionTheory.JSBound
