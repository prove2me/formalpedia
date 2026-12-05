-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.subsingleton_H_shriek_of_closed_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:50.403179+00:00
-- url     : https://prove2.me/submissions/f0713fce-8e9a-499c-b47f-0f1c188b567c

import Mathlib
import Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_dd.hex_37.Def_WeilConjectures_Etale_TorsionKillingBasic
import Definitions.hex_75.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessCdFieldKummer
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Theorems.hex_e0.hex_e8.Thm_WeilConjectures_TraceFormula_Additivity_isZero_pullback_pushforward_shriek
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.subsingleton_H_shriek_of_closed_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Split

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]

/-- Vanishing for an extension by zero supported in a closed subscheme -/
theorem _root_.solution {Z : Scheme.{0}} (ι : Z ⟶ P) [IsClosedImmersion ι]
    (hsub : Set.range j.base ⊆ Set.range ι.base) (ℓ : ℕ) (F : SmallEtaleAbelianSheaf U)
    (hF : IsConstructibleTorsion ((shriek j).obj F)) (hℓF : ℓ • 𝟙 F = 0) (r : ℕ)
    (hZ : ∀ G : SmallEtaleAbelianSheaf Z, IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      Subsingleton (G.H r)) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by
  let G := (shriek j).obj F
  have hS := excision_shortExact ι G
  have hE : IsEmpty ↑(pullback (j ≫ 𝟙 P) (jCompl ι)) := ⟨fun z ↦ by
    have hz : (pullback.fst (j ≫ 𝟙 P) (jCompl ι)).base z ∈
        Set.range (pullback.fst (j ≫ 𝟙 P) (jCompl ι)) := ⟨z, rfl⟩
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι] at hz
    have hz' : j.base ((pullback.fst (j ≫ 𝟙 P) (jCompl ι)).base z) ∉ Set.range ι.base := by
      simpa [openCompl] using hz
    exact hz' (hsub ⟨_, rfl⟩)⟩
  have h0 := TraceFormula.Additivity.isZero_pullback_pushforward_shriek (jCompl ι) (𝟙 P) j F hE
  have h0' : IsZero ((restr (jCompl ι)).obj G) :=
    (h0.of_iso ((smallEtalePullback (jCompl ι)).mapIso
      ((smallEtalePushforwardId P).app G).symm)).of_iso ((restrIsoPullback (jCompl ι)).app G)
  have h₁ : Subsingleton ((excisionComplex ι G).X₁.H r) :=
    TraceFormula.Finiteness.subsingleton_H_of_isZero ((shriek (jCompl ι)).map_isZero h0') r
  have h₃ : Subsingleton ((excisionComplex ι G).X₃.H r) := by
    have := hZ ((smallEtalePullback ι).obj G) (isConstructibleTorsion_pullback ι hF)
      (TorsionKilling.nsmul_id_map _ (TorsionKilling.nsmul_id_map (shriek j) hℓF))
    exact (HClosedEquiv ι ((smallEtalePullback ι).obj G) r).toEquiv.subsingleton
  exact TraceFormula.Finiteness.subsingleton_H_middle hS r

end Split

end WeilConjectures.Etale.CurveCd
end

end
