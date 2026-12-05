-- Prove2me | solution 1 for WeilConjectures.Etale.finite_H_const_of_integral_components
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:16:21.934475+00:00
-- url     : https://prove2.me/submissions/47e58064-5a27-42cc-ad0e-c8e9131e0fed

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Theorems.hex_d4.hex_8a.Thm_WeilConjectures_Etale_CurveCd_clopen_induction
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_H_const_of_integral_components`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

private theorem finite_H_const_of_isCompl {Z A B : Scheme.{0}} (iA : A ⟶ Z) (iB : B ⟶ Z)
    [IsOpenImmersion iA] [IsOpenImmersion iB] (hc : IsCompl iA.opensRange iB.opensRange)
    (M : Ab.{1}) (q : ℕ) (hA : Finite ((const A M).H q)) (hB : Finite ((const B M).H q)) :
    Finite ((const Z M).H q) := by
  have hrA : Set.range iA.base = (Set.range iB.base)ᶜ := by
    ext x
    rw [Set.mem_compl_iff, ← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange]
    have hsup : x ∈ iA.opensRange ⊔ iB.opensRange := by
      rw [hc.codisjoint.eq_top]
      trivial
    constructor
    · intro ha hb
      have : x ∈ iA.opensRange ⊓ iB.opensRange := ⟨ha, hb⟩
      rw [hc.disjoint.eq_bot] at this
      simp at this
    · intro hb
      rcases TopologicalSpace.Opens.mem_sup.mp hsup with ha | hb'
      · exact ha
      · exact absurd hb' hb
  have : IsClosedImmersion iB := IsClosedImmersion.of_isPreimmersion iB (by
    rw [← compl_compl (Set.range iB.base), ← hrA, ← Scheme.Hom.coe_opensRange]
    exact iA.opensRange.isOpen.isClosed_compl)
  let j := jCompl iB
  have : IsClosedImmersion j := IsClosedImmersion.of_isPreimmersion j (by
    rw [Scheme.Opens.range_ι]
    exact isClosed_compl_iff.mpr iB.isOpenEmbedding.isOpen_range)
  let G := const Z M
  have hS := excision_shortExact iB G

  have h₃ : Finite ((excisionComplex iB G).X₃.H q) := by
    let e : (excisionComplex iB G).X₃.H q ≃ (const B M).H q :=
      (HClosedEquiv iB ((smallEtalePullback iB).obj G) q).toEquiv.trans
        (WeilConjectures.TraceFormula.ModEll.HIsoEquiv (constIso iB M) q)
    exact e.finite_iff.mpr hB

  have hU : Finite ((const (openCompl iB).toScheme M).H q) := by
    have hr : Set.range iA.base = Set.range j.base := by
      rw [hrA, Scheme.Opens.range_ι]
      rfl
    let φ := (IsOpenImmersion.isoOfRangeEq iA j hr).hom
    let e : (const (openCompl iB).toScheme M).H q ≃ (const A M).H q :=
      (WeilConjectures.Etale.RfShriek.HIsoSchemeEquiv φ
        (const (openCompl iB).toScheme M) q).toEquiv.trans
        (WeilConjectures.TraceFormula.ModEll.HIsoEquiv (constIso φ M) q)
    exact e.finite_iff.mpr hA
  have h₁ : Finite ((excisionComplex iB G).X₁.H q) := by
    let e : (excisionComplex iB G).X₁.H q ≃ (const (openCompl iB).toScheme M).H q :=
      ((WeilConjectures.TraceFormula.ModEll.HIsoEquiv
        ((ShriekFin.clopenIso j).app ((restr j).obj G)) q).trans
        (HClosedEquiv j ((restr j).obj G) q).toEquiv).trans
        (WeilConjectures.TraceFormula.ModEll.HIsoEquiv
          ((restrIsoPullback j).app G ≪≫ constIso j M) q)
    exact e.finite_iff.mpr hU
  exact WeilConjectures.CurveTrace.finite_H_middle hS q

open WeilConjectures WeilConjectures.Etale in

/-- Finiteness for affine smooth curves reduces to integral ones -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] (A : Ab.{1}) (q : ℕ)
    (h : ∀ (Z : Scheme.{0}) [IsIntegral Z] [IsAffine Z] (cZ : Z ⟶ Spec (CommRingCat.of k))
      [SmoothOfRelativeDimension 1 cZ], Finite ((const Z A).H q)) :
    Finite ((const X A).H q) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsNoetherian X := {}
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c

  have hst : ∀ x : X, IsDomain (X.presheaf.stalk x) := by
    let e : Γ(Spec (.of k), ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    have : IsDomain Γ(Spec (.of k), ⊤) := MulEquiv.isDomain k e.toMulEquiv
    have : IsIntegrallyClosed Γ(Spec (.of k), ⊤) := IsIntegrallyClosed.of_equiv e.symm
    exact fun x ↦ (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk c x).1
  have hclosed : ∀ W : X.Opens, IsClopen (W : Set X) → IsClosedImmersion W.ι := fun W hW ↦
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hW.isClosed)
  let Pr : X.Opens → Prop := fun W ↦ Finite ((const W.toScheme A).H q)
  have key : ∀ W : X.Opens, IsClopen (W : Set X) → Pr W := by
    refine WeilConjectures.Etale.CurveCd.clopen_induction Pr ?_ ?_ ?_
    · have : IsEmpty (⊥ : X.Opens).toScheme := by
        exact ⟨fun x ↦ x.2⟩
      have := WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_isZero
        (ShriekFin.isZero_of_isEmpty_scheme (const (⊥ : X.Opens).toScheme A)) q
      exact Finite.of_subsingleton
    · intro W hWc hW
      have := hclosed W hWc
      have : IsIntegral W.toScheme :=
        WeilConjectures.Etale.CurveCd.isIntegral_of_isConnected hst W hW
      have : IsAffine W.toScheme := isAffine_of_isAffineHom W.ι
      have : SmoothOfRelativeDimension 1 (W.ι ≫ c) :=
        inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (W.ι ≫ c))
      exact h W.toScheme (W.ι ≫ c)
    · intro U V _ _ hdisj hU hV
      let iU := X.homOfLE (le_sup_left : U ≤ U ⊔ V)
      let iV := X.homOfLE (le_sup_right : V ≤ U ⊔ V)
      have hc : IsCompl iU.opensRange iV.opensRange := by
        rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
        constructor
        · rw [disjoint_iff]
          ext x
          simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
            Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxU hxV
          exact absurd (hdisj.le_bot ⟨hxU, hxV⟩) (by simp)
        · rw [codisjoint_iff]
          ext x
          simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top, Set.mem_univ,
            iff_true]
          exact TopologicalSpace.Opens.mem_sup.mp x.2
      exact finite_H_const_of_isCompl iU iV hc A q hU hV
  have hc : IsCompl (⊤ : X.Opens).ι.opensRange (⊥ : X.Opens).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact isCompl_top_bot
  exact finite_H_const_of_isCompl _ _ hc A q (key ⊤ isClopen_univ) (key ⊥ isClopen_empty)
end

end
