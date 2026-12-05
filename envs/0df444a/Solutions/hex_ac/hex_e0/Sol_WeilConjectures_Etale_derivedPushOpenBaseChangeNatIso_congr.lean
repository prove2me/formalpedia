-- Prove2me | solution 1 for WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_congr
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:45.805985+00:00
-- url     : https://prove2.me/submissions/76f1dc66-86f8-42a0-b8c5-38048f4dc78d

import Mathlib
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedPushOpenBaseChangeNatIso_congr`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Lectures

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P T S : Scheme.{0}}
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (a : T ⟶ P)
  [IsProper a]
  (u : X ⟶ T)
  [IsOpenImmersion u]
  (H : IsPullback u (𝟙 X) a j)
  {D : Type*}
  [Category* D]

end Lectures

/-- The derived open base change isomorphism and transport along an equality -/
theorem _root_.solution {P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    {s s' : P ⟶ V} (hs : s = s') (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV]
    (H : IsPullback jP s g jV) (H' : IsPullback jP s' g jV)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedPushOpenBaseChangeNatIso jP s g jV H).hom.app M ≫
        (eqToHom (congrArg (fun m ↦ derivedPush m) hs)).app ((pullPlus (restr jP)).obj M) =
      (derivedPushOpenBaseChangeNatIso jP s' g jV H').hom.app M := by
  subst hs
  simp only [eqToHom_refl, NatTrans.id_app]
  exact Category.comp_id _

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P S T₁ T₃ : Scheme.{0}}
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (a₁ : T₁ ⟶ P)
  [IsProper a₁]
  (u₁ : X ⟶ T₁)
  [IsOpenImmersion u₁]
  (r : T₃ ⟶ T₁)
  [IsProper r]
  (u₃ : X ⟶ T₃)
  [IsOpenImmersion u₃]
  [IsProper (r ≫ a₁)]
  {D : Type*}
  [Category* D]

end WeilConjectures.Etale
end

end
