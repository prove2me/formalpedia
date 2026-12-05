-- Prove2me | solution 1 for WeilConjectures.Etale.exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:15:09.257494+00:00
-- url     : https://prove2.me/submissions/b6a81bf0-5425-4efe-9bc8-fabeb64268f5

import Mathlib
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_ce.hex_7c.Thm_WeilConjectures_Etale_exists_pullback_hom_eq_of_inverseLimit_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- A map of constructible sheaves zero on the limit is zero at a stage -/
theorem _root_.solution
    {I : Type} [Category.{0} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) [TopologicalSpace.NoetherianSpace (D.obj i)]
    {F G : SmallEtaleAbelianSheaf (D.obj i)} (a : F ⟶ G)
    (hF : IsConstructibleTorsion F) (hG : IsConstructibleTorsion G)
    (hzero : (smallEtalePullback (c.π.app i)).map a = 0) :
    ∃ (j : I) (g : j ⟶ i), (smallEtalePullback (D.map g)).map a = 0 := by
  letI pullbackAdditive {X Y : Scheme.{0}} (f : X ⟶ Y) :
      (smallEtalePullback f).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (by
      simp only [rightExactFunctor_iff]
      infer_instance)
  have heq : (smallEtalePullback (c.π.app i)).map a =
      (smallEtalePullback (c.π.app i)).map (0 : F ⟶ G) := by
    rw [CategoryTheory.Functor.map_zero, hzero]
  obtain ⟨j, g, hj⟩ :=
    WeilConjectures.Etale.exists_pullback_hom_eq_of_inverseLimit_eq
      D c hc i a 0 hF hG heq
  exact ⟨j, g, hj.trans (CategoryTheory.Functor.map_zero _ _ _)⟩
end

end
