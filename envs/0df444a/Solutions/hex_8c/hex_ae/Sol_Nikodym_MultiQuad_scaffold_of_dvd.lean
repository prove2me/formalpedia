-- Prove2me | solution 1 for Nikodym.MultiQuad.scaffold_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:50:17.887989+00:00
-- url     : https://prove2.me/submissions/8ca63bc2-7bd5-401c-8c64-861a1961fab1

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
import Theorems.hex_0d.hex_4f.Thm_P2M_Nikodym_Scaffold_mono_K__7f93c9d46abb
import Theorems.hex_09.hex_d1.Thm_Nikodym_MultiQuad_scaffold

set_option autoImplicit true
open Nikodym Nikodym.MultiQuad
noncomputable section
open Finset
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k))
    {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (s : Fin m → F) (hs : ∀ j, s j ^ 2 = (r j : F))
    (ℓ ℓ' : Fin m → ℕ) (hdvd : ∀ j, r j ∣ ℓ j * ℓ' j) (hℓ : ∀ j, 0 < ℓ j * ℓ' j) :
    Nikodym.Scaffold (monoBasis hr1 hsq hcop) (fun ε : Fin m → ℤˣ ↦ emb r ε) (reduce r s hs)
      (∏ j, ((ℓ j * ℓ' j : ℕ) : ℝ)) 1 := by
  refine Nikodym.Scaffold.mono_K₀ (scaffold hr1 hsq hcop hp s hs) ?_
  refine prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
  exact_mod_cast Nat.le_of_dvd (hℓ j) (hdvd j)
end Nikodym.MultiQuad
