-- Prove2me | solution 1 for WeilConjectures.Etale.RfShriek.eq_of_specializes_of_isIntegralHom
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:19:36.890746+00:00
-- url     : https://prove2.me/submissions/a12f00d4-a6fb-40aa-89ec-dd63beace616

import Mathlib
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
# Solution of `WeilConjectures.Etale.RfShriek.eq_of_specializes_of_isIntegralHom`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

namespace WeilConjectures.Etale.RfShriek

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Integral morphisms have no specializations within fibres -/
theorem _root_.solution {X Y : Scheme.{0}} (g : Y ⟶ X) [IsIntegralHom g]
    {y1 y2 : Y} (h : y1 ⤳ y2) (he : g y1 = g y2) : y1 = y2 := by
  obtain ⟨V, hV, hzV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show g y2 ∈ (⊤ : X.Opens) from trivial)
  have hV' : IsAffineOpen V := hV
  have hW : IsAffineOpen (g ⁻¹ᵁ V) := hV'.preimage g
  have hy2 : y2 ∈ g ⁻¹ᵁ V := hzV
  have hy1 : y1 ∈ g ⁻¹ᵁ V := h.mem_open (g ⁻¹ᵁ V).isOpen hy2
  let φ := g.appLE V (g ⁻¹ᵁ V) le_rfl
  have hφ : φ.hom.IsIntegral := by
    have := g.isIntegral_app V hV'
    rwa [Scheme.Hom.app_eq_appLE] at this
  have hsq := IsAffineOpen.SpecMap_appLE_fromSpec g hV' hW le_rfl
  let p1 := hW.primeIdealOf ⟨y1, hy1⟩
  let p2 := hW.primeIdealOf ⟨y2, hy2⟩
  have hp1 : hW.fromSpec p1 = y1 := hW.fromSpec_primeIdealOf ⟨y1, hy1⟩
  have hp2 : hW.fromSpec p2 = y2 := hW.fromSpec_primeIdealOf ⟨y2, hy2⟩
  have hle : p1 ≤ p2 := by
    rw [PrimeSpectrum.le_iff_specializes]
    rw [← hW.fromSpec.isOpenEmbedding.isInducing.specializes_iff, hp1, hp2]
    exact h
  have hc : (Spec.map φ) p1 = (Spec.map φ) p2 := by
    apply hV'.fromSpec.isOpenEmbedding.injective
    change (Spec.map φ ≫ hV'.fromSpec) p1 = (Spec.map φ ≫ hV'.fromSpec) p2
    rw [hsq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hp1, hp2, he]
  by_contra hne
  have hlt : p1.asIdeal < p2.asIdeal := lt_of_le_of_ne hle fun h' ↦ hne (by
    rw [← hp1, ← hp2, PrimeSpectrum.ext h'])
  letI := φ.hom.toAlgebra
  have : Algebra.IsIntegral Γ(X, V) Γ(Y, g ⁻¹ᵁ V) := ⟨hφ⟩
  have h3 := Ideal.IsIntegral.comap_lt_comap (R := Γ(X, V)) hlt
  have h4 : ((Spec.map φ) p1).asIdeal = ((Spec.map φ) p2).asIdeal := by rw [hc]
  exact (ne_of_lt h3) h4

end WeilConjectures.Etale.RfShriek
end

end
