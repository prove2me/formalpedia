-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_nu_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:38.532134+00:00
-- url     : https://prove2.me/submissions/8d108a6b-d79f-4859-85cd-040caad3e097

import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne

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
theorem _root_.solution (J : ℕ) (s : Fin n') {i : ℕ} (h1 : NN k1 t J < i) (h2 : i ≤ NN k1 t (J + 1)) :
    nu t lam0 w (J + 1) s i = 0 := by
  unfold NN at h1 h2
  unfold nu
  have e : (J + 1) * (t + 1) = J * (t + 1) + (t + 1) := by ring
  rw [if_neg (by omega), if_pos ⟨by omega, by unfold NN; omega⟩]
  have hq : (i - (k1 + 2)) / (t + 1) = J := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hq]
  ring
end Formalism.MainNotions.FormalGroupSystem.Pf
