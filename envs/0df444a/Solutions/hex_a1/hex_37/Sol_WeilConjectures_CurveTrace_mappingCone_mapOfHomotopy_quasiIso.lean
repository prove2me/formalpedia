-- Prove2me | solution 1 for WeilConjectures.CurveTrace.mappingCone_mapOfHomotopy_quasiIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:39.863968+00:00
-- url     : https://prove2.me/submissions/6e8a6adc-678d-4e6f-beae-7a7e90ab3f42

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.mappingCone_mapOfHomotopy_quasiIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Pretriangulated HomologicalComplex CochainComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]
  {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂}
  {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂} (H : Homotopy (f ≫ b) (a ≫ g))

/-- A map of mapping cones induced by quasi-isomorphisms is a quasi-isomorphism -/
theorem _root_.solution [QuasiIso a] [QuasiIso b] :
    QuasiIso (mappingCone.mapOfHomotopy H) := by
  letI := HasDerivedCategory.standard C
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso C _).1
  let m := DerivedCategory.Qh.mapTriangle.map (mappingCone.trianglehMapOfHomotopy H)
  have ha : IsIso m.hom₁ :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C) a).2 inferInstance
  have hb : IsIso m.hom₂ :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C) b).2 inferInstance
  have hc : IsIso m.hom₃ := isIso₃_of_isIso₁₂ m
    (DerivedCategory.Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f))
    (DerivedCategory.Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished g))
    ha hb
  exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C)
    (mappingCone.mapOfHomotopy H)).1 hc

end WeilConjectures.CurveTrace
end

end
