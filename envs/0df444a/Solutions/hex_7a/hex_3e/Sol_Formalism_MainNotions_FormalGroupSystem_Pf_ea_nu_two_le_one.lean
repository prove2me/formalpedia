-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_nu_two_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:39:05.942411+00:00
-- url     : https://prove2.me/submissions/4f573d88-469a-4697-8e65-885e799098ba

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Theorems.hex_52.hex_4e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_lamI_anti
import Theorems.hex_8a.hex_6b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_nu_head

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
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) (J : ℕ) (s : Fin n') :
    nu t lam0 w J s 2 ≤ nu t lam0 w J s 1 := by
  have hk : 1 ≤ k1 := by have := h.r_pos; have := h.two_r; omega
  rw [ea_nu_head J s (i := 2) (by norm_num) (by omega), ea_nu_head J s (i := 1) (le_refl 1) (by omega)]
  have := ea_lamI_anti h s (i := 1) (i' := 2) (le_refl 1) (by norm_num) (by omega)
  omega
end Formalism.MainNotions.FormalGroupSystem.Pf
