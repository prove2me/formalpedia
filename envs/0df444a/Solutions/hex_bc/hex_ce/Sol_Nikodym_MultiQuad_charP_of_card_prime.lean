-- Prove2me | solution 1 for Nikodym.MultiQuad.charP_of_card_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:40.504128+00:00
-- url     : https://prove2.me/submissions/718022a4-132d-4646-995a-d343499dc024

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre

set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) : CharP F (Fintype.card F) := by
  obtain ⟨p, hchar, n, -, hcard⟩ := FiniteField.card' F
  have hpk : p ^ (n : ℕ) = Fintype.card F := hcard.symm
  have hpn : p = Fintype.card F ∧ (n : ℕ) = 1 := (Nat.Prime.pow_eq_iff hp).mp hpk
  exact CharP.congr p hpn.1
end Nikodym.MultiQuad
