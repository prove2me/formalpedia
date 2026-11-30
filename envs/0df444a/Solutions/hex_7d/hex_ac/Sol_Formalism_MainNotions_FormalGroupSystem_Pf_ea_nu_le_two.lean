-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_nu_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:12:05.731268+00:00
-- url     : https://prove2.me/submissions/c5963639-0fe8-4029-8d55-6f097ce0a32a

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Theorems.hex_52.hex_4e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_lamI_anti
import Theorems.hex_6a.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_block_le
import Theorems.hex_8a.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_nu_head
import Theorems.hex_51.hex_c4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_nu_tail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
section Shape
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
private theorem std_w_le_w_of_le (h : Std p n' k1 t m c r TT a b lam0 w) (s : Fin n') {l l' : ℕ} (hl : 1 ≤ l)
    (hll : l ≤ l') (hl' : l' ≤ m) : w l s ≤ w l' s := by
  induction l', hll using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih => exact (ih (by omega)).trans (h.w_mono s k (by omega) (by omega))
end Shape
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ : J ≤ m) (s : Fin n') {i : ℕ}
    (h2 : 2 ≤ i) (h3 : i ≤ NN k1 t J) : nu t lam0 w J s i ≤ nu t lam0 w J s 2 := by
  have hk : 1 ≤ k1 := by have := h.r_pos; have := h.two_r; omega
  have e2 := ea_nu_head (t := t) (lam0 := lam0) (w := w) J s (i := 2) (by norm_num) (by omega)
  rw [e2]
  by_cases hi : i ≤ k1 + 1
  · rw [ea_nu_head J s (by omega) hi]
    have := ea_lamI_anti h s (i := 2) (i' := i) (by norm_num) h2 hi
    omega
  · rw [ea_nu_tail J s (by omega) h3]
    have hb := ea_block_le (k1 := k1) (t := t) (J := J) (i := i) (by omega) h3
    have hw := std_w_le_w_of_le h s (l := 1) (l' := (i - (k1 + 2)) / (t + 1) + 1) (le_refl 1) (Nat.le_add_left 1 _) (by omega)
    have hlow := (h.w_low s).2
    have hla : lam0 s (Fin.last k1) ≤ lamI lam0 s 2 := by
      unfold lamI
      rw [dif_pos (show 1 ≤ 2 ∧ 2 ≤ k1 + 1 by omega)]
      exact h.dom s (Fin.le_last _)
    omega
end Formalism.MainNotions.FormalGroupSystem.Pf
