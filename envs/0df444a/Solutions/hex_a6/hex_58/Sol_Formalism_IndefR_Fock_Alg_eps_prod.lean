-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.eps_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:45:37.563238+00:00
-- url     : https://prove2.me/submissions/e7d00388-d372-4055-9637-adc282d792a3

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution {m n pS pT : ℕ} {εS : Fin n → ℝ} {εT : Fin m → ℝ}
    (hεS : ∀ a, (εS a = 1 ∧ a.val < pS) ∨ (εS a = -1 ∧ pS ≤ a.val))
    (hεT : ∀ a, (εT a = 1 ∧ a.val < pT) ∨ (εT a = -1 ∧ pT ≤ a.val)) (i : Fin m) (c : Fin n) :
    (εT i : ℂ) * (εS c : ℂ) = if PosF pS pT i c then 1 else -1 := by
  rcases hεS c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hεT i with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3]
  · rw [if_pos (show PosF pS pT i c from iff_of_true h4 h2)]; norm_num
  · rw [if_neg (show ¬ PosF pS pT i c from fun hp => absurd (Iff.mpr hp h2) (by omega))]; norm_num
  · rw [if_neg (show ¬ PosF pS pT i c from fun hp => absurd (Iff.mp hp h4) (by omega))]; norm_num
  · rw [if_pos (show PosF pS pT i c from iff_of_false (by omega) (by omega))]; norm_num
end Formalism.IndefR.Fock.Alg
