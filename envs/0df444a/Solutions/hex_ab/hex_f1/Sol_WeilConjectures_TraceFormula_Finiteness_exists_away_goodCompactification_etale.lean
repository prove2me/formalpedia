-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_goodCompactification_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:57.350822+00:00
-- url     : https://prove2.me/submissions/67070e93-0b41-4674-9c29-58ba39823e8a

import Mathlib
import Definitions.hex_71.hex_c4.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrinkHeavy
import Theorems.hex_9c.hex_4c.Thm_WeilConjectures_TraceFormula_Finiteness_RadicialData_exists_isUnit
import Theorems.hex_02.hex_80.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_formallyEtale_gamma

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_goodCompactification_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section Shrink

variable {K : Type} [Field K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

set_option maxHeartbeats 1600000 in

/-- Shrinking a good compactification to make global sections étale -/
theorem _root_.solution (hNF : NormalizationFiniteHyp) [Etale p]
    [Algebra.FiniteType K A] {a : A} (ha : a ≠ 0) (R : RadicialData K A a)
    [IsNoetherianRing R.A'] (hG : GoodCompactification i0 p R.A') :
    ∃ (c : A) (_ : algebraMap A R.A' c ≠ 0),
      GoodCompactification i0 p (R.A'c c) ∧
      letI := ((Scheme.ΓSpecIso (.of (R.A'c c))).inv ≫ (hB i0 p (R.A'c c)).appTop).hom.toAlgebra
      Algebra.Etale (R.A'c c) Γ(XB i0 p (R.A'c c), ⊤) := by
  have : IsReduced (U'B i0 p R.A') := isReduced_U'B i0 p R.A'
  have : IsFinite (πB i0 p R.A') := hNF K R.A' (pB i0 p R.A' ≫ jB i0 R.A')
  have : IsProper (hB i0 p R.A') := inferInstance
  have : Smooth (hB i0 p R.A') := hG.1.smooth
  obtain ⟨b, hb0, hb⟩ := exists_away_formallyEtale_gamma (hB i0 p R.A')
  obtain ⟨c, -, hc, hu⟩ := R.exists_isUnit ha b hb0
  refine ⟨c, hc, goodCompactification_away i0 p hNF R c hc hG, ?_⟩
  have : IsNoetherianRing (R.A'c c) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (algebraMap A R.A' c)) _ inferInstance
  have : IsDomain (R.A'c c) := R.isDomain_A'c c hc
  obtain ⟨Φ, sq, -⟩ := exists_isPullback_XB i0 p R.A' (R.A'c c)
  have hP := etale_gamma_pullback_away (hB i0 p R.A') (algebraMap A R.A' c) b hb hu
  have e := etale_gamma_of_iso sq.isoPullback _ hP
  rwa [IsPullback.isoPullback_hom_snd] at e

end Shrink

end WeilConjectures.TraceFormula.Finiteness
end

end
