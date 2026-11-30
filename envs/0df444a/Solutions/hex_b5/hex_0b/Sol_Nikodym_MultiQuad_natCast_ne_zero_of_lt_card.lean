-- Prove2me | solution 1 for Nikodym.MultiQuad.natCast_ne_zero_of_lt_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:03:28.574023+00:00
-- url     : https://prove2.me/submissions/e2ae118e-30ea-48c3-948e-80addfdf5172

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Theorems.hex_bc.hex_ce.Thm_Nikodym_MultiQuad_charP_of_card_prime

set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hlt : ℓ < Fintype.card F) : (ℓ : F) ≠ 0 := by
  have : CharP F (Fintype.card F) := charP_of_card_prime hp
  intro h0
  have hdvd : Fintype.card F ∣ ℓ := (CharP.cast_eq_zero_iff F (Fintype.card F) ℓ).mp h0
  rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | heq
  · exact hp.ne_one h1
  · exact (ne_of_lt hlt) heq.symm
end Nikodym.MultiQuad
