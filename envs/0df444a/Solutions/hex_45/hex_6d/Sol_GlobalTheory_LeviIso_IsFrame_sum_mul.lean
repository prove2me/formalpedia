-- Prove2me | solution 1 for GlobalTheory.LeviIso.IsFrame.sum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:21:25.082416+00:00
-- url     : https://prove2.me/submissions/10bf0840-6f92-41aa-94a7-2084fb215b55

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Formalism.REAL (Jm UJ inUJ hs muG Jm_mul_self Jm_conjTranspose)
noncomputable section
open GlobalTheory GlobalTheory.LeviIso
variable {n n₀ a : ℕ} {j : Fin a → ℕ}
variable {ε : Fin n → Bool} {ε₀ : Fin n₀ → Bool} {B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ}
  {B₀ : Matrix (Fin n) (Fin n₀) ℂ}
namespace GlobalTheory.LeviIso
namespace IsFrame
theorem _root_.solution (h : IsFrame ε ε₀ B B₀) {m : Type} (y : ∀ i, Matrix m (Fin (j i)) ℂ) (i : Fin a) :
    (∑ k, y k * (B k)ᴴ) * B i = y i := by
  rw [Matrix.sum_mul, Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc, h.1 i, Matrix.mul_one]
  · intro k _ hk
    rw [Matrix.mul_assoc, h.2.1 k i hk, Matrix.mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
end IsFrame
end GlobalTheory.LeviIso
