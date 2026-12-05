-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.mu_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:49.713172+00:00
-- url     : https://prove2.me/submissions/77f37ea6-8432-4ead-99c7-c4bc939fc533

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal
import Theorems.hex_28.hex_b0.Thm_WeilConjectures_Etale_ProLim_cmp_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.mu_eq_zero`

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

include hc in

/-- A class dying on the limit dies at some stage -/
theorem _root_.solution (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (j : I)
    (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q)
    (hx : mu p hp q G j x = 0) : ∃ (j' : I) (b : j' ⟶ j), res E q G b x = 0 := by
  have : CompactSpace (topEt (E.obj j).left).left :=
    inferInstanceAs (CompactSpace (E.obj j).left)
  have : QuasiSeparatedSpace (topEt (E.obj j).left).left :=
    inferInstanceAs (QuasiSeparatedSpace (E.obj j).left)
  have hU : limObj (c := c) j (topEt (E.obj j).left) ∈ descB c := ⟨j, _, ⟨‹_›, ‹_›⟩, rfl⟩
  let l : Over j := Over.mk (𝟙 j)
  replace hx := (mu_eq_cmp p hp j q G l x).symm.trans hx
  have hx' : cmp p hp j (topEt (E.obj j).left) q G l
      ((Ext.mk₀ ((freeSheafFunctor _).map (alphaIso j l).hom)).comp x (zero_add q)) = 0 := by
    have := congrArg (fun t ↦ (Ext.mk₀ ((freeSheafFunctor _).map
      (betaIso (c := c) j).hom)).comp t (zero_add q)) hx
    simp only [Ext.comp_zero] at this
    rw [← this, Ext.mk₀_comp_mk₀_assoc, ← (freeSheafFunctor _).map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Ext.mk₀_id_comp]
  obtain ⟨l₂, b, hb⟩ := (cmp_bijective hc p hp j _ hU q G).2 l _ hx'
  refine ⟨l₂.left, b.left, ?_⟩
  rw [zeta, Ext.mk₀_comp_mk₀_assoc, ← (freeSheafFunctor _).map_comp, alpha_naturality, (freeSheafFunctor _).map_comp,
    ← Ext.mk₀_comp_mk₀_assoc] at hb
  have := congrArg (fun t ↦ (Ext.mk₀ ((freeSheafFunctor _).map (alphaIso j l₂).inv)).comp t
    (zero_add q)) hb
  simp only [Ext.comp_zero] at this
  rw [← this, Ext.mk₀_comp_mk₀_assoc, ← (freeSheafFunctor _).map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Ext.mk₀_id_comp, res_apply]

end Mu

end WeilConjectures.Etale.ProLim
end

end
