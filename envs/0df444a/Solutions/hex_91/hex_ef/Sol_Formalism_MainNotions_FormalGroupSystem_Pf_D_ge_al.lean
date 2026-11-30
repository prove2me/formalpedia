-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.D_ge_al
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:00:04.017162+00:00
-- url     : https://prove2.me/submissions/01f6b4b6-6996-442f-a972-07e6d0db88de

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_3c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lamI_ge
import Theorems.hex_b8.hex_79.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_D_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) (s : Fin n') :
    al TT lam0 s ≤ ∑ i ∈ Icc 1 r, lamI lam0 s i + (r : ℤ) * w 1 s := by
  have hr1 := h.r_pos
  have hr2 := h.two_r
  have hD := D_ge h s (r - 1) (by omega)
  have e1 : r - (r - 1) = 1 := by omega
  rw [e1, Finset.Icc_self, Finset.sum_singleton] at hD
  push_cast [Nat.cast_sub hr1] at hD
  have h2 := lamI_ge h s 2 (by omega) (by omega)
  have h1' := lamI_ge h s 1 (le_refl 1) (by omega)
  unfold al
  split_ifs <;> linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
