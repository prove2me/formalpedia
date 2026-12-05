-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.mu_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:51.165477+00:00
-- url     : https://prove2.me/submissions/76758686-bc79-45e4-8b20-eb466f3738b0

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal
import Theorems.hex_28.hex_b0.Thm_WeilConjectures_Etale_ProLim_cmp_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.mu_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Mu

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

variable (i₀ : I)

include hc in

/-- Every cohomology class of a limit comes from a stage -/
theorem _root_.solution (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
    (z : Ext (freeSheaf (Scheme.smallEtaleTopology c.pt) (topEt c.pt)) ((pstar p).obj G) q) :
    ∃ (j : I) (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q),
      mu p hp q G j x = z := by
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  have : CompactSpace (topEt (E.obj i₀).left).left :=
    inferInstanceAs (CompactSpace (E.obj i₀).left)
  have : QuasiSeparatedSpace (topEt (E.obj i₀).left).left :=
    inferInstanceAs (QuasiSeparatedSpace (E.obj i₀).left)
  have hU : limObj (c := c) i₀ (topEt (E.obj i₀).left) ∈ descB c :=
    ⟨i₀, _, ⟨‹_›, ‹_›⟩, rfl⟩
  obtain ⟨l, x, hx⟩ := (cmp_bijective hc p hp i₀ _ hU q G).1
    ((Ext.mk₀ ((freeSheafFunctor _).map (betaIso (c := c) i₀).hom)).comp z (zero_add q))
  refine ⟨l.left, (Ext.mk₀ ((freeSheafFunctor _).map (alphaIso i₀ l).inv)).comp x (zero_add q), ?_⟩
  rw [mu_eq_cmp p hp i₀, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Ext.mk₀_id_comp, hx, Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]

end Mu

end WeilConjectures.Etale.ProLim
end

end
