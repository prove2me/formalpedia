-- Prove2me | solution 1 for WeilConjectures.Etale.cycleRange_line_eq_rename
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:35.291499+00:00
-- url     : https://prove2.me/submissions/2cd17a65-9b18-4f25-b854-4e1615e821be

import Mathlib
import Theorems.hex_e0.hex_e9.Thm_WeilConjectures_Etale_succIso_inv_line_eq_rename

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.cycleRange_line_eq_rename`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialSuccIso)

namespace WeilConjectures.Etale

/-- Forgetting the $i$-th coordinate of affine space as a cyclic renaming followed by the projection of the last factor -/
theorem _root_.solution (A : Type) [CommRing A] (n : ℕ) (i : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.cycleRange i).symm).toRingHom) ≫
        (relativePolynomialSuccIso A n).inv ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succAbove i)).toRingHom) := by
  rw [succIso_inv_line_eq_rename, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
  · simp
  · simp [Fin.cycleRange_symm_succ]

end WeilConjectures.Etale
end

end
