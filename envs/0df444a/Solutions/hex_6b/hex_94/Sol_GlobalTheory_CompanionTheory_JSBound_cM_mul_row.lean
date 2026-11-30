-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.cM_mul_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:46.96101+00:00
-- url     : https://prove2.me/submissions/67d68e2f-ce58-412f-804b-e0270566e54b

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_CompanionTheory_JSBound_cM_apply_neg
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
theorem _root_.solution {k : ℕ} (hk : k + 1 < n) (g : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i j : Fin n, k + 1 ≤ (i : ℕ) → g i j = (1 : Matrix (Fin n) (Fin n) F) i j)
    (y : Fin (k + 1) → F) : cM n k y * g = cM n k y := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin n)]
  · rw [hM _ j (le_refl _)]
    by_cases hj : j = ⟨k + 1, hk⟩
    · subst hj
      rw [Matrix.one_apply_eq, mul_one]
    · rw [Matrix.one_apply_ne (Ne.symm hj), mul_zero,
        cM_apply_neg k y (fun h => hj (Fin.ext h.1))]
  · intro l _ hl
    rw [cM_apply_neg k y (fun h => hl (Fin.ext h.1)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
end GlobalTheory.CompanionTheory.JSBound
