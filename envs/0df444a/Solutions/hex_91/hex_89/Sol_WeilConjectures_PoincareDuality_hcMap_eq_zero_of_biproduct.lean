-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.hcMap_eq_zero_of_biproduct
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:25.977409+00:00
-- url     : https://prove2.me/submissions/70dd56e2-57d1-4bad-a106-95120ee2fbe2

import Mathlib
import Definitions.hex_d2.hex_09.Def_WeilConjectures_PoincareDuality_RelDualityGen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.hcMap_eq_zero_of_biproduct`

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

section Hc

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

lemma hcMap_comp {F G H : SmallEtaleAbelianSheaf (openCompl i).toScheme} (f : F ⟶ G) (g : G ⟶ H)
    (r : ℕ) : hcMap i (f ≫ g) r = (hcMap i g r).comp (hcMap i f r) := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (f ≫ g))) (add_zero r) =
    (x.comp (Ext.mk₀ ((shriek (jCompl i)).map f)) (add_zero r)).comp
      (Ext.mk₀ ((shriek (jCompl i)).map g)) (add_zero r)
  rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]

end Hc

section Dual

variable {Xb Zc : Scheme.{0}}
  (i : Zc ⟶ Xb)
  [IsClosedImmersion i]

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Steps

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

/-- Compactly supported cohomology kills a map out of a finite direct sum if it kills each component -/
theorem _root_.solution {n : ℕ} {f : Fin n → SmallEtaleAbelianSheaf (openCompl i).toScheme}
    {Z : SmallEtaleAbelianSheaf (openCompl i).toScheme} (b : (⨁ f) ⟶ Z) (r : ℕ)
    (h : ∀ k, hcMap i (biproduct.ι f k ≫ b) r = 0) : hcMap i b r = 0 := by
  classical
  let Φ : ((⨁ f) ⟶ Z) →+ (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (⨁ f)) r →+
      SmallEtaleCohomology Xb ((shriek (jCompl i)).obj Z) r) :=
    AddMonoidHom.mk' (fun p ↦ hcMap i p r) (fun a c ↦ by
      ext x
      show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (a + c))) (add_zero r) =
        x.comp (Ext.mk₀ ((shriek (jCompl i)).map a)) (add_zero r) +
          x.comp (Ext.mk₀ ((shriek (jCompl i)).map c)) (add_zero r)
      rw [Functor.map_add, Ext.mk₀_add, Ext.comp_add])
  have e : b = ∑ k, biproduct.π f k ≫ (biproduct.ι f k ≫ b) := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  have h2 : Φ b = 0 := by
    rw [e, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    show hcMap i (biproduct.π f k ≫ (biproduct.ι f k ≫ b)) r = 0
    rw [hcMap_comp i (biproduct.π f k) _ r, h k, AddMonoidHom.zero_comp]
  exact h2

variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]

end Steps

end WeilConjectures.PoincareDuality
end

end
