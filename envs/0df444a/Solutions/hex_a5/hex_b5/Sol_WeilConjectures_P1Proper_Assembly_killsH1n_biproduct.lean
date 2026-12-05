-- Prove2me | solution 1 for WeilConjectures.P1Proper.Assembly.killsH1n_biproduct
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:26:21.496599+00:00
-- url     : https://prove2.me/submissions/93b635d1-7956-40ee-8af5-0c6b8aa42f9d

import Mathlib
import Definitions.hex_ab.hex_6a.Def_WeilConjectures_P1Proper_AssemblyKill

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.Assembly.killsH1n_biproduct`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.P1Proper.Assembly.hasFiniteBiproducts_sheafA

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.Assembly

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {X Z : Scheme.{0}} (i : Z ⟶ X) (n : ℕ)

/-- Killing classes is stable under finite direct sums -/
theorem _root_.solution {r : ℕ} (f : Fin r → SmallEtaleAbelianSheaf X)
    (hf : ∀ l, KillsH1n i n (f l)) : KillsH1n i n (⨁ f) := by
  classical
  intro ξ
  have hl := fun l ↦ hf l (ξ.comp (Ext.mk₀ ((smallEtalePullback i).map (biproduct.π f l)))
    (add_zero 1))
  choose G' m hm hNG hk using hl
  refine ⟨⨁ G', biproduct.map m, ?_, ?_, ?_⟩
  · refine ⟨fun {Q} a b hab ↦ biproduct.hom_ext _ _ fun l ↦ ?_⟩
    have h := congrArg (· ≫ biproduct.π G' l) hab
    simp only [Category.assoc, biproduct.map_π] at h
    rw [← Category.assoc, ← Category.assoc] at h
    exact (cancel_mono (m l)).1 h
  · refine biproduct.hom_ext _ _ fun l ↦ ?_
    rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp,
      ← Category.comp_id (biproduct.π G' l), ← Preadditive.comp_nsmul, hNG l, comp_zero]
  · let Φ : ((smallEtalePullback i).obj (⨁ f) ⟶ (smallEtalePullback i).obj (⨁ G')) →+
        Ext (freeSheaf (smallEtaleSiteTopology Z) (topEtale Z))
          ((smallEtalePullback i).obj (⨁ G')) 1 :=
      { toFun g := ξ.comp (Ext.mk₀ g) (add_zero 1)
        map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
        map_add' g₁ g₂ := by rw [Ext.mk₀_add, Ext.comp_add] }
    change Φ ((smallEtalePullback i).map (biproduct.map m)) = 0
    rw [biproduct.map_eq, Functor.map_sum, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    change ξ.comp (Ext.mk₀ ((smallEtalePullback i).map
      (biproduct.π f l ≫ m l ≫ biproduct.ι G' l))) (add_zero 1) = 0
    rw [Functor.map_comp, Functor.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_third_deg_zero, hk l,
      Ext.zero_comp]

variable {A : Type} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]

end WeilConjectures.P1Proper.Assembly
end

end
