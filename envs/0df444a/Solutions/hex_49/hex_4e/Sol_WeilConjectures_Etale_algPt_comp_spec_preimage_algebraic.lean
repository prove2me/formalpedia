-- Prove2me | solution 1 for WeilConjectures.Etale.algPt_comp_spec_preimage_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:35.315234+00:00
-- url     : https://prove2.me/submissions/fcb98637-eb29-4cd7-8350-f6592252e062

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Theorems.hex_6a.hex_53.Thm_WeilConjectures_HigherDirectImage_Curve_exists_poly_of_isAlgebraic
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
# Solution of `WeilConjectures.Etale.algPt_comp_spec_preimage_algebraic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Algebraicity of residue fields over B passes to their algebraic closures -/
theorem _root_.solution {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C)
    (x : Spec (.of C)) [hxPrime : x.asIdeal.IsPrime]
    (hκ : ∀ y : x.asIdeal.ResidueField, ∃ q : B[X],
      q.map ((algebraMap C x.asIdeal.ResidueField).comp φ) ≠ 0 ∧
      (q.map ((algebraMap C x.asIdeal.ResidueField).comp φ)).eval y = 0) :
    ∀ y : AlgebraicClosure ((Spec (.of C)).residueField x), ∃ p : Polynomial B,
      p.map (Spec.preimage (algPt (Spec (.of C)) x ≫ Spec.map (CommRingCat.ofHom φ))).hom ≠ 0 ∧
      (p.map (Spec.preimage (algPt (Spec (.of C)) x ≫
        Spec.map (CommRingCat.ofHom φ))).hom).eval y = 0 := by
  let κ := (Spec (.of C)).residueField x
  let e := Scheme.Spec.residueFieldIso (.of C) x
  let ψ : B →+* κ := e.inv.hom.comp ((algebraMap C x.asIdeal.ResidueField).comp φ)
  have hgeom : Spec.map (CommRingCat.ofHom ((algebraMap κ (AlgebraicClosure κ)).comp ψ)) =
      algPt (Spec (.of C)) x ≫ Spec.map (CommRingCat.ofHom φ) := by
    change _ = (Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))) ≫
      (Spec (.of C)).fromSpecResidueField x) ≫ Spec.map (CommRingCat.ofHom φ)
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    simp only [← Spec.map_comp, Category.assoc]
    congr 1
  have hφ : (Spec.preimage (algPt (Spec (.of C)) x ≫ Spec.map (CommRingCat.ofHom φ))).hom =
      (algebraMap κ (AlgebraicClosure κ)).comp ψ := by
    rw [← hgeom, Spec.preimage_map]
    rfl
  have hψ : ∀ y : κ, ∃ q : B[X], q.map ψ ≠ 0 ∧ (q.map ψ).eval y = 0 := by
    intro y
    obtain ⟨q, hq, hqy⟩ := hκ (e.hom y)
    have hmap : q.map ψ =
        (q.map ((algebraMap C x.asIdeal.ResidueField).comp φ)).map e.inv.hom := by
      rw [Polynomial.map_map]
    refine ⟨q, ?_, ?_⟩
    · rw [hmap]
      exact (Polynomial.map_ne_zero_iff e.inv.hom.injective).mpr hq
    · have hy : y = e.inv.hom (e.hom.hom y) := by
        change y = (e.hom ≫ e.inv).hom y
        rw [e.hom_inv_id]
        rfl
      rw [hmap, hy, Polynomial.eval_map_apply, hqy, map_zero]
  intro y
  rw [hφ]
  exact WeilConjectures.HigherDirectImage.Curve.exists_poly_of_isAlgebraic ψ hψ y

end WeilConjectures.Etale
end

end
