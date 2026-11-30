-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:48.550025+00:00
-- url     : https://prove2.me/submissions/93d7e78e-4a03-479c-b582-091bd1640cdb

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Theorems.hex_60.hex_e1.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Gd_unit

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
theorem _root_.solution (hF : Antitone F) {y u : PowerSeries LL} (hy : y = X * u) (hu : IsUnit u)
    {o : ι → LL} {A' : ι → PowerSeries LL} (hA : ∀ j, A j = C (o j) + y * A' j) (H : Gd F h A v) :
    ∑ j, o j • v j ∈ F h ∧ Gd F (h - 1) A' v := by
  subst hy
  have hc : ∀ j i, coeff (i + 1) (A j) = coeff i (u * A' j) := by
    intro j i
    rw [hA j, map_add, coeff_C, if_neg (by omega : i + 1 ≠ 0), zero_add, mul_assoc, coeff_succ_X_mul]
  refine ⟨?_, ?_⟩
  · have h0 := H 0
    have e : ∀ j, coeff 0 (A j) = o j := by
      intro j
      rw [hA j, map_add, coeff_C, if_pos rfl, mul_assoc, coeff_zero_X_mul, add_zero]
    simp only [e, Nat.cast_zero, sub_zero] at h0
    exact h0
  · apply Formalism.MainNotions.N.Ln34.LevelExpansions.Gd.unit hF hu
    intro i
    have := H (i + 1)
    simp only [hc] at this
    have hcast : (h - ((i + 1 : ℕ) : ℤ)) = h - 1 - (i : ℤ) := by push_cast; ring
    rw [hcast] at this
    exact this
end Gd
end Formalism.MainNotions.N.Ln34.LevelExpansions
