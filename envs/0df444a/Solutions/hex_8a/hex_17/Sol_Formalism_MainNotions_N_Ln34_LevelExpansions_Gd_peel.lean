-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.peel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:41:09.033433+00:00
-- url     : https://prove2.me/submissions/77c9c010-33f8-4add-9971-83b5fd6a6d35

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Theorems.hex_a8.hex_e3.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
namespace Gd
theorem _root_.solution (hF : Antitone F) {y u : PowerSeries LL} (hy : y = X * u) (hu : IsUnit u) (N : ℕ) :
    ∀ (h : ℤ) (A A' : ι → PowerSeries LL) (p : ι → ℕ → LL),
      (∀ j, A j = ∑ k ∈ range N, C (p j k) * y ^ k + y ^ N * A' j) → Gd F h A v →
      ∀ k < N, ∑ j, p j k • v j ∈ F (h - k) := by
  induction N with
  | zero => intro h A A' p _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    intro h A A' p hA H k hk
    have hA' : ∀ j, A j = C (p j 0) + y * (∑ k ∈ range N, C (p j (k + 1)) * y ^ k + y ^ N * A' j) := by
      intro j
      rw [hA j, Finset.sum_range_succ', mul_add, Finset.mul_sum]
      have hs : ∑ k ∈ range N, C (p j (k + 1)) * y ^ (k + 1) = ∑ k ∈ range N, y * (C (p j (k + 1)) * y ^ k) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hs]
      ring
    obtain ⟨h0, H'⟩ := Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.step hF hy hu hA' H
    rcases k with _ | k
    · simp only [Nat.cast_zero, sub_zero]
      exact h0
    · have := ih (h - 1) (fun j => ∑ k ∈ range N, C (p j (k + 1)) * y ^ k + y ^ N * A' j) A'
        (fun j k => p j (k + 1)) (fun j => rfl) H' k (by omega)
      have hcast : h - 1 - (k : ℤ) = h - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast] at this
      exact this
end Gd
end Formalism.MainNotions.N.Ln34.LevelExpansions
