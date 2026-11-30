-- Prove2me | solution 1 for GlobalTheory.RadCov.LowDim.mem_lowers_iff_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:34:14.082235+00:00
-- url     : https://prove2.me/submissions/3dff7561-dcc1-476a-9cce-f40c7cd656ea

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_2d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankMatricesLoweringFiltrationByEqSuccAdd
import Theorems.hex_4e.hex_32.Thm_GlobalTheory_RadCov_mem_lowers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadCov GlobalTheory.RadCov.LowDim
variable {n m : ℕ} {W : ℕ → Submodule ℂ (Fin n → ℂ)} {r : ℕ → ℕ}
  {U : ∀ b, Matrix (Fin n) (Fin (r b)) ℂ}
namespace GlobalTheory.RadCov.LowDim
theorem _root_.solution (hB : Biorth r m U (fun b => (U b)ᴴ))
    (hW : ∀ k y, y ∈ W k ↔ ∀ b, k ≤ b → (U b)ᴴ *ᵥ y = 0) (c : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Y ∈ lowers W c ↔ ∀ s t, t ≤ s + c → (U s)ᴴ * Y * U t = 0 := by
  obtain ⟨-, h2, h3⟩ := hB
  rw [mem_lowers]
  constructor
  · intro h s t hst
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have hy : U t *ᵥ Pi.single j 1 ∈ W (s + c + 1) := by
      rw [hW]
      intro b hb
      rw [Matrix.mulVec_mulVec, h2 b t (by omega), Matrix.zero_mulVec]
    have := (hW _ _).1 (h s _ hy) s le_rfl
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
    rw [this, Matrix.zero_mulVec]
  · intro h b y hy
    rw [hW]
    intro s hs
    have e : (U s)ᴴ *ᵥ Y *ᵥ y = ((U s)ᴴ * Y * ∑ t ∈ range m, U t * (U t)ᴴ) *ᵥ y := by
      rw [h3, Matrix.mul_one, Matrix.mulVec_mulVec]
    rw [e, Matrix.mul_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    by_cases hst : t ≤ s + c
    · rw [h s t hst, Matrix.zero_mulVec]
    · rw [(hW _ _).1 hy t (by omega), Matrix.mulVec_zero]
end GlobalTheory.RadCov.LowDim
