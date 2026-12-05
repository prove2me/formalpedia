-- Prove2me | solution 1 for WeilConjectures.Etale.exists_away_finiteModel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:16.190442+00:00
-- url     : https://prove2.me/submissions/53f029cc-f808-46f4-9750-739cda254d69

import Mathlib
import Definitions.hex_69.hex_5d.Def_WeilConjectures_Etale_ChartGood
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_4f.hex_55.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_finiteChartModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_away_finiteModel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (Model)

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- A quasi-finite flat chart has, locally, a finite locally projective model -/
theorem _root_.solution (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {d : ℕ} (h : MvPolynomial (Fin d) K →ₐ[K] B) (hh : ChartGood h) (q : PrimeSpectrum B) :
    ∃ s : B, s ∉ q.asIdeal ∧ ∃ a : Model (Spec.map (CommRingCat.ofHom
        ((IsScalarTower.toAlgHom K B (Localization.Away s)).comp h).toRingHom)),
      IsFinite a.p ∧ LocallyProjective K a.p := by
  let R := MvPolynomial (Fin d) K
  let _ : Algebra R B := h.toRingHom.toAlgebra
  have hqf : h.toRingHom.QuasiFinite := by
    have := hh.2.1
    rwa [HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)] at this
  have : Algebra.QuasiFinite R B := hqf
  have : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType K R B
  obtain ⟨s, hs, c, hc⟩ := WeilConjectures.PoincareDuality.TraceFK.exists_finiteChartModel (R := R) (S := B) q
  have e : Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R B)) = Spec.map (CommRingCat.ofHom
        ((IsScalarTower.toAlgHom K B (Localization.Away s)).comp h).toRingHom) := by
    rw [← Spec.map_comp]; rfl
  refine ⟨s, hs, { P := c.P, j := c.j, p := c.p, fac := c.fac.trans e }, hc, ?_⟩

  have : IsNoetherianRing R := inferInstance
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec R 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  let ε := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec R 0)
  have : IsProper (c.p ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
  obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of R))) c.p 0 ε (by simp [ε])
  have : IsClosedImmersion ιZ := hZ
  exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K R c.p m ιZ
    (by rw [hZπ, Category.comp_id])

end WeilConjectures.Etale
end

end
