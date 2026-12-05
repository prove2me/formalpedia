-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.chartCoeff_shriek_transferCoeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:43.306471+00:00
-- url     : https://prove2.me/submissions/aa2325f3-6298-470e-9ae5-6e4210c7c262

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.chartCoeff_shriek_transferCoeff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

set_option backward.isDefEq.respectTransparency.types false in

private theorem cc_inner {A P : Scheme.{0}} (ι : A ⟶ P) [IsOpenImmersion ι] (F G : SmallEtaleAbelianSheaf A)
    (θ : F ⟶ G) [IsIso ((shriekAdj ι).unit.app G)] :
    ((shriekAdj ι).unit.app F ≫ (restrIsoPullback ι).hom.app ((shriek ι).obj F)) ≫
      (smallEtalePullback ι).map ((shriek ι).map θ) ≫
      ((restrIsoPullback ι).inv.app ((shriek ι).obj G) ≫ inv ((shriekAdj ι).unit.app G)) = θ := by
  rw [Category.assoc, ← (restrIsoPullback ι).hom.naturality_assoc, Iso.hom_inv_id_app_assoc,
    ← Functor.comp_map, ← (shriekAdj ι).unit.naturality_assoc, Functor.id_map, IsIso.hom_inv_id,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem cc_core {X A P : Scheme.{0}} (u : X ⟶ A) (ι : A ⟶ P) [IsOpenImmersion ι] (g : X ⟶ P)
    (hg : u ≫ ι = g) (M : Ab.{1}) (n : ℕ)
    (θ : (constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M ⟶ mu A n) :
    ((smallEtalePullbackConstantIso u).inv.app M ≫
      (smallEtalePullback u).map ((shriekAdj ι).unit.app ((constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M) ≫
        (restrIsoPullback ι).hom.app ((shriek ι).obj ((constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M))) ≫
      (smallEtalePullbackComp u ι).inv.app ((shriek ι).obj ((constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M)) ≫
      eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj
        ((shriek ι).obj ((constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M))) hg)) ≫
      (smallEtalePullback g).map ((shriek ι).map θ) ≫
      (eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj ((shriek ι).obj (mu A n))) hg.symm) ≫
        (smallEtalePullbackComp u ι).hom.app ((shriek ι).obj (mu A n)) ≫
        (smallEtalePullback u).map ((restrIsoPullback ι).inv.app ((shriek ι).obj (mu A n)) ≫
          inv ((shriekAdj ι).unit.app (mu A n))) ≫
        muRestriction u n) =
      (smallEtalePullbackConstantIso u).inv.app M ≫ (smallEtalePullback u).map θ ≫ muRestriction u n := by
  subst hg
  rw [eqToHom_refl, eqToHom_refl]
  conv_rhs => rw [← cc_inner ι _ _ θ]
  simp only [Category.id_comp, Category.comp_id, Category.assoc, Functor.map_comp]
  rw [← (smallEtalePullbackComp u ι).inv.naturality_assoc, Iso.inv_hom_id_app_assoc, Functor.comp_map]

/-- Chart coefficients followed by the transfer coefficients -/
theorem _root_.solution {X Γ A P : Scheme.{0}} (u : X ⟶ A) (ι : A ⟶ P) [IsOpenImmersion ι]
    (j : X ⟶ Γ) (p : Γ ⟶ P) (h : j ≫ p = u ≫ ι) (M : Ab.{1}) (n : ℕ)
    (θ : (constantSheaf (smallEtaleSiteTopology A) Ab.{1}).obj M ⟶ mu A n) :
    chartCoeff u ι j p h M ≫ (smallEtalePullback (j ≫ p)).map ((shriek ι).map θ) ≫
        transferCoeff u ι j p h n =
      (smallEtalePullbackConstantIso u).inv.app M ≫ (smallEtalePullback u).map θ ≫ muRestriction u n := by
  exact cc_core u ι (j ≫ p) h.symm M n θ

end WeilConjectures.CurveTrace.Nonreduced
end

end
