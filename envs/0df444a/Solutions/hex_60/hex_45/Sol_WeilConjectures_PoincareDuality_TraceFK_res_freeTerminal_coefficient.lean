-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.res_freeTerminal_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:20:11.905039+00:00
-- url     : https://prove2.me/submissions/a898b10f-1b04-4a28-ac9a-db3944402d0d

import Mathlib
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Theorems.hex_f4.hex_a7.Thm_WeilConjectures_PoincareDuality_TraceFK_freeTerminal_pullback
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.res_freeTerminal_coefficient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Restriction and change of coefficients -/
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F : SmallEtaleAbelianSheaf X) (G : SmallEtaleAbelianSheaf Y)
    (α : (smallEtalePullback f).obj F ⟶ G) (q : ℕ)
    (y : SmallEtaleCohomology X F q) :
    (GabberAffine.res f F q
      (extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology X)
        (termIsTerminal X)) F q y)).comp (Ext.mk₀ α) (add_zero q) =
    extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y)
      (termIsTerminal Y)) G q
      (pullbackCoeff f ((smallEtalePullbackPushforwardAdjunction f).homEquiv F G α) q y) := by
  let eX := freeSheafTerminalIso (smallEtaleSiteTopology X) (termIsTerminal X)
  let eY := freeSheafTerminalIso (smallEtaleSiteTopology Y) (termIsTerminal Y)
  have he : GabberAffine.tau f ≫ (smallEtalePullback f).map eX.hom =
      eY.hom ≫ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv :=
    (Iso.eq_comp_inv (constIso f (AddCommGrpCat.of (ULift.{1} ℤ)))).2
      (freeTerminal_pullback f)
  rw [Gabber.res_apply]
  change ((Ext.mk₀ (GabberAffine.tau f)).comp
      (Ext.mapExactFunctor (smallEtalePullback f)
        ((Ext.mk₀ eX.hom).comp y (zero_add q))) (zero_add q)).comp
        (Ext.mk₀ α) (add_zero q) =
    (Ext.mk₀ eY.hom).comp
      (pullbackCoeff f ((smallEtalePullbackPushforwardAdjunction f).homEquiv F G α) q y)
      (zero_add q)
  simp only [pullbackCoeff, flat, adjG, Equiv.symm_apply_apply,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, he,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end WeilConjectures.PoincareDuality.TraceFK
end

end
