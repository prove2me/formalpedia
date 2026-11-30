-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_nu_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:36:53.519534+00:00
-- url     : https://prove2.me/submissions/633e1be0-6878-4656-8d9b-bd0262048866

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Theorems.hex_6a.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_block_le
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
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m) (s : Fin n') (i : ℕ) :
    0 ≤ nu t lam0 w J s i := by
  have hk : 1 ≤ k1 := by have := h.r_pos; have := h.two_r; omega
  unfold nu
  split_ifs with h1 h2
  · have hw := std_w_le_w_of_le h s (le_refl 1) hJ1 hJ
    have hlow := (h.w_low s).2
    have hla : lam0 s (Fin.last k1) ≤ lamI lam0 s i := by
      unfold lamI
      rw [dif_pos h1]
      exact h.dom s (Fin.le_last _)
    omega
  · have hb := ea_block_le (k1 := k1) (t := t) h2.1 h2.2
    have hw := std_w_le_w_of_le h s (l := (i - (k1 + 2)) / (t + 1) + 1) (Nat.le_add_left 1 _) hb hJ
    omega
  · exact le_refl 0
end Formalism.MainNotions.FormalGroupSystem.Pf
