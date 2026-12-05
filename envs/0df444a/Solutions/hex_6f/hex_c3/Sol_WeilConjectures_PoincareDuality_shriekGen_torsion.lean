-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.shriekGen_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:16:07.037459+00:00
-- url     : https://prove2.me/submissions/1fd8222d-f522-4b52-950c-f82e56f16d8e

import Mathlib
import Definitions.hex_f1.hex_1c.Def_WeilConjectures_PoincareDuality_RelDualityTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.shriekGen_torsion`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Generator sheaves are killed by ℓ^{ν+1} -/
theorem _root_.solution {V U : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) :
    (ℓ ^ (ν + 1)) • 𝟙 (shriekGen ℓ j ν) = 0 := by
  have : (restr j).Additive := Functor.additive_of_preserves_binary_products _
  have h0 : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
    ext ⟨a⟩
    simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
      AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
    apply ULift.ext
    change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  calc (ℓ ^ (ν + 1)) • 𝟙 (shriekGen ℓ j ν)
      = (shriekSh j).map ((restr j).map ((constantSheaf (smallEtaleSiteTopology U) Ab.{1}).map
          ((ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν)))) := by
        simp only [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    _ = 0 := by
        rw [h0]
        simp only [CategoryTheory.Functor.map_zero]

section Dual

variable {Xb Zc : Scheme.{0}}
  (i : Zc ⟶ Xb)
  [IsClosedImmersion i]

end Dual

end WeilConjectures.PoincareDuality
end

end
