-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartDominantCurve_flat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:50.210994+00:00
-- url     : https://prove2.me/submissions/60321c6b-c4b0-4304-990b-5be3f58b0762

import Mathlib
import Definitions.hex_24.hex_c0.Def_WeilConjectures_CurveTrace_LccCurveExtension
import Definitions.hex_0e.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFunctionFieldFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartDominantCurve_flat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartDominantCurve_stalkMap_injective
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (x : X) : Function.Injective (f.stalkMap x).hom := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := f x) (U := ⊤) trivial
  let V := f ⁻¹ᵁ U
  have : Nonempty U := ⟨⟨f x, hx⟩⟩
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have hfield := chartFunctionFieldMap_germ f U
  have hi : Function.Injective ((f.app U).hom) := by
    have hg : Function.Injective ((Y.germToFunctionField U ≫ chartFunctionFieldMap f).hom) :=
      (chartFunctionFieldMap f).hom.injective.comp (Y.germToFunctionField_injective U)
    rw [hfield] at hg
    exact Function.Injective.of_comp hg
  apply hU.stalkMap_injective f x hx
  intro a ha
  have hΓ : (f.stalkMap x) (Y.presheaf.germ U (f x) hx a) =
      X.presheaf.germ V x hx (f.app U a) :=
    ConcreteCategory.congr_hom (f.germ_stalkMap U x hx) a
  have h0 := (germ_injective_of_isIntegral X (U := V) x hx)
    (hΓ.symm.trans (ha.trans (map_zero _).symm))
  rw [show (a : Γ(Y, U)) = 0 from hi (h0.trans (map_zero _).symm), map_zero]

set_option backward.isDefEq.respectTransparency.types false in

/-- Dominant maps to a smooth curve are flat -/
theorem _root_.solution {k : Type} [Field k] {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (c : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] : Flat f := by
  apply Flat.of_stalkMap f
  intro x
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  let : Algebra R S := (f.stalkMap x).hom.toAlgebra
  have hVR : ValuationRing R := CurveTrace.CurveExtension.valuation_stalk c (f x)
  have hfaith : FaithfulSMul R S :=
    (faithfulSMul_iff_algebraMap_injective R S).mpr (chartDominantCurve_stalkMap_injective f x)
  have htor : Module.IsTorsionFree R S := (Module.isTorsionFree_iff_faithfulSMul).mpr hfaith
  exact (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp htor)

end WeilConjectures.PoincareDuality.TraceFK
end

end
