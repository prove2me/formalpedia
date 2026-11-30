-- Prove2me | solution 1 for Nikodym.MultiQuad.normInt_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:04:32.736132+00:00
-- url     : https://prove2.me/submissions/f3b9d24c-c710-4f46-bbd0-bf15a7695104

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Theorems.hex_e5.hex_08.Thm_Nikodym_MultiQuad_nm_eq_normInt
import Theorems.hex_95.hex_93.Thm_Nikodym_MultiQuad_emb_conj


set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    (normInt hr1 hsq hcop x : ℝ) = ∏ ε : Fin m → ℤˣ, emb r ε x := by
  have h := congrArg (emb r 1) (nm_eq_normInt hr1 hsq hcop x)
  rw [emb_intCast, nm, map_prod] at h
  rw [← h]
  exact prod_congr rfl fun ε _ ↦ (emb_conj r ε x).symm
end Nikodym.MultiQuad
