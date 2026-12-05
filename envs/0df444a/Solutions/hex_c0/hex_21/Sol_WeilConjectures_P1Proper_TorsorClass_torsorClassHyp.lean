-- Prove2me | solution 1 for WeilConjectures.P1Proper.TorsorClass.torsorClassHyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:23.419916+00:00
-- url     : https://prove2.me/submissions/7b006954-52d1-4860-ae4b-70243413266c

import Mathlib
import Definitions.hex_ea.hex_33.Def_WeilConjectures_P1Proper_TorsorClassHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.TorsorClass.torsorClassHyp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}} [Finite M]

/-- $H^1$ is classified by finite étale torsors -/
theorem _root_.solution (M : Ab.{u + 1}) [Finite M] : TorsorClassHyp M :=
  ⟨fun X ↦ cl X M, torsorClass_cl M⟩

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
  {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of A)) [IsProper f] (N : Ab.{u + 1}) [Finite N]

end WeilConjectures.P1Proper.TorsorClass
end

end
