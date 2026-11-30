-- Prove2me | solution 1 for GlobalTheory.LayerIso.mem_lowers_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:49.126338+00:00
-- url     : https://prove2.me/submissions/470813be-40ab-4d2d-ab99-0778bf247248

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_6b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLayerCoordsToBlocks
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
open GlobalTheory GlobalTheory.LayerIso
variable {n m d : ℕ} {W : ℕ → Submodule ℂ (Fin n → ℂ)} {r : ℕ → ℕ}
  {U : ∀ b, Matrix (Fin n) (Fin (r b)) ℂ} {B : Fin d → Matrix (Fin n) (Fin n) ℂ} {deg : Fin d → ℕ}
namespace GlobalTheory.LayerIso
theorem _root_.solution (hU : Biorth r m U (fun b => (U b)ᴴ))
    (hW : ∀ k y, y ∈ W k ↔ ∀ b, k ≤ b → (U b)ᴴ *ᵥ y = 0) (c : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Y ∈ lowers W c ↔ ∀ s t, t ≤ s + c → (U s)ᴴ * Y * U t = 0 := by
  obtain ⟨-, h2, h3⟩ := hU
  rw [mem_lowers]
  constructor
  · intro h s t hst
    rw [Matrix.ext_iff_mulVec]
    intro x
    have hx : U t *ᵥ x ∈ W (s + c + 1) := by
      rw [hW]
      intro b hb
      rw [Matrix.mulVec_mulVec, h2 b t (by omega), Matrix.zero_mulVec]
    have := (hW _ _).1 (h s _ hx) s le_rfl
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
    rw [this, Matrix.zero_mulVec]
  · intro h b y hy
    rw [hW] at hy ⊢
    intro s hs
    have : y = (∑ t ∈ range m, U t * (U t)ᴴ) *ᵥ y := by rw [h3, Matrix.one_mulVec]
    rw [this, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_sum, Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Matrix.mul_assoc]
    by_cases ht : t ≤ s + c
    · rw [h s t ht, Matrix.zero_mul, Matrix.zero_mulVec]
    · rw [← Matrix.mulVec_mulVec, hy t (by omega), Matrix.mulVec_zero]
end GlobalTheory.LayerIso
