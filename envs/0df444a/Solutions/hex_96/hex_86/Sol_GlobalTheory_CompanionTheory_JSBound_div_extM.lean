-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JSBound.div_extM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:56.645682+00:00
-- url     : https://prove2.me/submissions/b7aaa3fe-8d8d-4076-b4aa-d11079fb27c2

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_c2.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnMirabolicHolds
import Theorems.hex_fa.hex_b5.Thm_GlobalTheory_CompanionTheory_JSBound_one_castLE
import Theorems.hex_17.hex_09.Thm_GlobalTheory_CompanionTheory_JSBound_extM_pos
import Theorems.hex_66.hex_0d.Thm_GlobalTheory_CompanionTheory_JSBound_extM_neg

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.JSBound
theorem _root_.solution {k : ℕ} (c : ℕ) (t : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (hk : k + 1 ≤ n) (h : Div c (t - 1)) : Div c (extM n t - 1) := by
  unfold PositivityTheory.JacquetShalikaLocal.Div at h ⊢
  intro i j
  by_cases h' : (i : ℕ) < k + 1 ∧ (j : ℕ) < k + 1
  · obtain ⟨y, hy, hyeq⟩ := h ⟨i, h'.1⟩ ⟨j, h'.2⟩
    refine ⟨y, hy, ?_⟩
    rw [Matrix.sub_apply, extM_pos t h', ← hyeq, Matrix.sub_apply]
    congr 1
    exact one_castLE hk ⟨i, h'.1⟩ ⟨j, h'.2⟩
  · refine ⟨0, zero_mem _, ?_⟩
    rw [Matrix.sub_apply, extM_neg t h', sub_self, mul_zero]
end GlobalTheory.CompanionTheory.JSBound
