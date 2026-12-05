-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.surjective_toSheafify
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:58:00.929679+00:00
-- url     : https://prove2.me/submissions/b36e8493-4950-4283-9328-d04bfdeaa658

import Mathlib
import Definitions.hex_80.hex_28.Def_WeilConjectures_Etale_ProLimitSectionsHeavy1
import Theorems.hex_b1.hex_cf.Thm_WeilConjectures_Etale_ProLim_lan_glue

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.surjective_toSheafify`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})

include hc hp in

/-- Sheafification of the Kan extension to a limit is surjective on descended objects -/
theorem _root_.solution (i : I) (V : (E.obj i).left.Etale) [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] :
    Function.Surjective ((toSh p F).app (op (limObj (c := c) i V))) := by
  intro y
  have hS := Presheaf.imageSieve_mem (Scheme.smallEtaleTopology c.pt) (toSh p F) y
  obtain ⟨ι, _, k, a, V', hV', d, hdS, hsurj⟩ := exists_desc_refinement hc i V hS
  choose t ht using hdS
  let aP := sheafify (Scheme.smallEtaleTopology c.pt) (lanP p F)
  have hmap {A B C : c.pt.Etale} (f : A ⟶ B) (g : B ⟶ C) (x : ToType (aP.obj (op C))) :
      aP.map (f ≫ g).op x = aP.map f.op (aP.map g.op x) := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  obtain ⟨s, hs⟩ := lan_glue hc p hp F d hsurj t (fun m W _ _ α β bα bβ eα eβ h ↦ by
    apply injective_toSheafify hc p hp F m W
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ht α, ht β, ← hmap, ← hmap,
      ← descLim_comp, ← descLim_comp, h])
  refine ⟨s, ?_⟩
  have hcov := (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun α ↦ descLim (c := c) (d α))).2
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hsurj x))
  have := sheaf_eq_zero_of_ofArrows ((presheafToSheaf (Scheme.smallEtaleTopology c.pt) _).obj
    (lanP p F)) _ hcov ((toSh p F).app _ s - y) (fun α ↦ by
      change aP.map (descLim (c := c) (d α)).op ((toSh p F).app _ s - y) = 0
      rw [map_sub, ← NatTrans.naturality_apply, hs α, ht α, sub_self])
  exact sub_eq_zero.mp this

end WeilConjectures.Etale.ProLim
end

end
