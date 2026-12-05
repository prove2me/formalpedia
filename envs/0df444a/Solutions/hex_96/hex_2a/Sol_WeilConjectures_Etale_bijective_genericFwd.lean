-- Prove2me | solution 1 for WeilConjectures.Etale.bijective_genericFwd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:58.570271+00:00
-- url     : https://prove2.me/submissions/89e91769-e432-4132-9f55-e820d7f5c2c8

import Mathlib
import Theorems.hex_86.hex_e1.Thm_WeilConjectures_Etale_genericFwd_comp_inv
import Theorems.hex_25.hex_4d.Thm_WeilConjectures_Etale_genericInv_comp_fwd
import Theorems.hex_10.hex_06.Thm_WeilConjectures_Etale_isUnit_uniformizer_away

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.bijective_genericFwd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)


/-- $R_1[1/\pi]\to S[1/\pi]$ is bijective -/
theorem _root_.solution (he : e ≠ 0) :
    Function.Bijective (genericFwd π πB e d w hw) := by
  have hπB := isUnit_uniformizer_away π πB e d w hw he
  refine ⟨Function.LeftInverse.injective (g := genericInv π πB e d w hw hπB) fun x => ?_,
    Function.RightInverse.surjective (g := genericInv π πB e d w hw hπB) fun x => ?_⟩
  · exact RingHom.congr_fun (genericInv_comp_fwd π πB e d w hw hπB) x
  · exact RingHom.congr_fun (genericFwd_comp_inv π πB e d w hw hπB) x

end WeilConjectures.Etale

end
