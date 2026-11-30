-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatW.dvd_of_UPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:28:32.403823+00:00
-- url     : https://prove2.me/submissions/63a9cd02-b559-42aa-9856-4b9a1a8d5840

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_6a.hex_49.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_cancel
import Theorems.hex_d6.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_dvd_of_X_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] {n : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.SatW
theorem _root_.solution {p : ℕ} (hO : ∀ c : O, ((p : ℕ) : O) * c = 0 → c = 0) {g : LetA O n}
    (hg : UPi p g) (k : ℕ) : ∀ (a c : LetA O n), ((p : ℕ) : LetA O n) ^ k * c = g * a →
      ∃ a' : LetA O n, a = ((p : ℕ) : LetA O n) ^ k * a' := by
  obtain ⟨u, m, r, rfl⟩ := hg
  induction k with
  | zero => intro a c _; exact ⟨a, by rw [pow_zero, one_mul]⟩
  | succ k ih =>
    intro a c h
    have h1 : ((p : ℕ) : LetA O n) * (((p : ℕ) : LetA O n) ^ k * c - r * a) =
        letπ ^ m * ((u : LetA O n) * a) := by
      rw [mul_sub, ← mul_assoc, ← pow_succ', h]
      ring
    obtain ⟨a1, ha1⟩ := dvd_of_X_pow h1
    have ha : a = ((p : ℕ) : LetA O n) * ((↑u⁻¹ : LetA O n) * a1) := by
      rw [mul_left_comm, ← ha1, ← mul_assoc, Units.inv_mul, one_mul]
    have h2 : ((p : ℕ) : LetA O n) ^ k * c =
        ((u : LetA O n) * letπ ^ m + ((p : ℕ) : LetA O n) * r) * ((↑u⁻¹ : LetA O n) * a1) := by
      apply p_cancel hO
      rw [← mul_assoc, ← pow_succ', h, ha]
      ring
    obtain ⟨a', ha'⟩ := ih _ _ h2
    exact ⟨a', by rw [ha, ha', ← mul_assoc, ← pow_succ']⟩
end Formalism.MainNotions.UnusedSlot80.SatW
