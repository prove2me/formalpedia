-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.clExp_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:33.62861+00:00
-- url     : https://prove2.me/submissions/6fd5a5f1-1959-4400-85de-0c8d754f955d

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_b8.hex_79.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_D_ge
import Theorems.hex_b3.hex_9f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_clExp_eq
import Theorems.hex_76.hex_aa.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_tail_nonneg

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
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) (j l : ℕ) (hl : l ≤ r) :
    0 ≤ clExp t r lam0 w (j + 1) l := by
  rw [clExp_eq (j + 1) l hl]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro s _
    have := D_ge h s l hl
    linarith
  · exact tail_nonneg h j l
end Formalism.MainNotions.FormalGroupSystem.Pf
