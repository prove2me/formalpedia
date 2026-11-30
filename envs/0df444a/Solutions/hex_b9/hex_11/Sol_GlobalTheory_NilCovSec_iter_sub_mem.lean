-- Prove2me | solution 1 for GlobalTheory.NilCovSec.iter_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:02:47.071031+00:00
-- url     : https://prove2.me/submissions/ae3a83f7-8fed-4aff-a020-41aa5ddd5779

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_43.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalLieCoordinates
import Theorems.hex_9d.hex_3c.Thm_GlobalTheory_NilCovSec_jInv_sub
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_NilCovSec_iter_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCovSec
open GlobalTheory.NilCov
variable {n : ℕ}
variable (ε : Fin n → Bool)
variable {ε} {A : ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
namespace GlobalTheory.NilCovSec
theorem _root_.solution (hmul : ∀ c, ∀ X ∈ A c, ∀ Y ∈ A 0, X * Y ∈ A (c + 1) ∧ Y * X ∈ A (c + 1))
    (hle : ∀ c, A (c + 1) ≤ A c) (hinv : ∀ c, ∀ X ∈ A c, Jm ε * Xᴴ * Jm ε ∈ A c)
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y ∈ A 0) (k : ℕ) : iter ε Y (k + 1) - iter ε Y k ∈ A k := by
  have hm := iter_mem hmul hle hinv hY
  induction k with
  | zero => exact (A 0).sub_mem (hm 1) (hm 0)
  | succ k ih =>
    have e : iter ε Y (k + 1 + 1) - iter ε Y (k + 1) =
        (-(1 / 2) : ℝ) • (jInv ε (iter ε Y (k + 1) - iter ε Y k) * iter ε Y (k + 1) +
          jInv ε (iter ε Y k) * (iter ε Y (k + 1) - iter ε Y k)) := by
      have e1 : iter ε Y (k + 1 + 1) =
        Y - (1 / 2 : ℝ) • (jInv ε (iter ε Y (k + 1)) * iter ε Y (k + 1)) := rfl
      have e2 : iter ε Y (k + 1) = Y - (1 / 2 : ℝ) • (jInv ε (iter ε Y k) * iter ε Y k) := rfl
      rw [e1]
      generalize iter ε Y (k + 1) = P at e2 ⊢
      generalize iter ε Y k = Q at e2 ⊢
      rw [jInv_sub, Matrix.sub_mul, Matrix.mul_sub]
      nth_rewrite 3 [e2]
      module
    rw [e]
    exact (A _).smul_mem _ ((A _).add_mem (hmul k _ (hinv k _ ih) _ (hm _)).1
      (hmul k _ ih _ (hinv 0 _ (hm _))).2)
end GlobalTheory.NilCovSec
