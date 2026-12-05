-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T12:09:52.811026+00:00
-- url     : https://prove2.me/submissions/f46d4d53-ca3d-49e8-bfe9-450872edf493

import Mathlib
import Theorems.hex_3c.hex_39.Thm_WeilConjectures_Etale_relStepConclusionAt_strictHenselization
import Theorems.hex_dc.hex_0b.Thm_WeilConjectures_Etale_relStepConclusion_of_strictHenselization

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_of_chart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine

namespace WeilConjectures.Etale

/-- The relative step for an elementary fibration with an étale chart -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] (hℓ : (ℓ : K) ≠ 0) [IsAffine W]
    (u : W ⟶ Spec (.of (Polynomial B))) [Etale u]
    (hu : e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)))
    (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (ν : ℕ) (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀)) :
    RelStepConclusion ℓ D e j₀ ν w₀ := by
  let kB := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let f₀ := j₀ ≫ e ≫ D.f
  have : IsProper D.f := by rw [← D.fac]; infer_instance
  have : LocallyOfFiniteType kB := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (f₀ ≫ kB) := inferInstanceAs
    (LocallyOfFiniteType ((j₀ ≫ e ≫ D.f) ≫ kB))
  let a := pointOfClosedPoint (f₀ ≫ kB) w₀ hw₀
  let s := a ≫ f₀
  have hs : s ≫ kB = 𝟙 _ := by
    change (a ≫ f₀) ≫ kB = 𝟙 _
    rw [Category.assoc, pointOfClosedPoint_comp]
  have hws : f₀ w₀ = s default := by
    exact (congrArg f₀ (pointOfClosedPoint_apply (f₀ ≫ kB) w₀ hw₀
      (default : Spec (.of K)))).symm
  exact relStepConclusion_of_strictHenselization ℓ hℓ D e j₀ ν w₀ s
    (relStepConclusionAt_strictHenselization ℓ hℓ D e u hu hπ j₀ w₀ hw₀ s hs hws ν)

end WeilConjectures.Etale
end

end
