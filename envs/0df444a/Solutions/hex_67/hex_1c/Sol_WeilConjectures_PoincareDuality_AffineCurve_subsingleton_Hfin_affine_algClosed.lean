-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_affine_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:12.711495+00:00
-- url     : https://prove2.me/submissions/abcf6ef6-fd35-4dbd-b16f-3bba4cdc35c3

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale
import Theorems.hex_d4.hex_8a.Thm_WeilConjectures_Etale_CurveCd_clopen_induction
import Theorems.hex_dc.hex_c3.Thm_WeilConjectures_PoincareDuality_AffineCurve_subsingleton_Hfin_of_integral
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AffineCurve.subsingleton_Hfin_affine_algClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section Glue

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {W U V X : C} {pU : W ⟶ U} {pV : W ⟶ V} {iU : U ⟶ X} {iV : V ⟶ X}

end Glue

section ShortComplex

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]
  {W U V X : C} (pU : W ⟶ U) (pV : W ⟶ V) (iU : U ⟶ X) (iV : V ⟶ X)

variable {pU pV iU iV}

variable [Mono iU] [Mono iV]

end ShortComplex

section LongExact

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {W U V X : C} {pU : W ⟶ U} {pV : W ⟶ V} {iU : U ⟶ X} {iV : V ⟶ X}
  (G : Sheaf J Ab.{u + 1})

variable [Mono iU] [Mono iV] (hW : IsPullback pU pV iU iV) (hcov : Sieve.ofTwoArrows iU iV ∈ J X)

include hW hcov

theorem mv_subsingleton_H (hX : IsTerminal X) (q : ℕ)
    (hU : Subsingleton (Ext (freeSheaf J U) G (q + 1)))
    (hV : Subsingleton (Ext (freeSheaf J V) G (q + 1)))
    (hW' : Subsingleton (Ext (freeSheaf J W) G q)) :
    Subsingleton (G.H (q + 1)) :=
  subsingleton_H_of_ext J hX G (q + 1) (mv_subsingleton J G hW hcov q hU hV hW')

end LongExact

end WeilConjectures.Etale
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{u}}

section

variable (U V : X.Etale)

variable [Mono U.hom] [Mono V.hom] (hUV : Set.range U.hom ∪ Set.range V.hom = Set.univ)

include hUV

variable (G : SmallEtaleAbelianSheaf X)

theorem etaleMV_subsingleton_H (q : ℕ)
    (hU : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) U) G (q + 1)))
    (hV : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) V) G (q + 1)))
    (hW : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) (etaleInter U V)) G q)) :
    Subsingleton (G.H (q + 1)) :=
  mv_subsingleton_H _ G (etaleInter_isPullback U V) (ofTwoArrows_toTermObj_mem U V hUV)
    (termIsTerminal X) q hU hV hW

end

theorem etaleMV_subsingleton_H_of_isOpenImmersion (U V : X.Etale) [IsOpenImmersion U.hom]
    [IsOpenImmersion V.hom] (hUV : Set.range U.hom ∪ Set.range V.hom = Set.univ)
    (G : SmallEtaleAbelianSheaf X) (q : ℕ)
    (hU : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) U) G (q + 1)))
    (hV : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) V) G (q + 1)))
    (hW : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) (etaleInter U V)) G q)) :
    Subsingleton (G.H (q + 1)) :=
  etaleMV_subsingleton_H U V hUV G q hU hV hW

end WeilConjectures.Etale
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.AffineCurve

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

lemma subsingleton_ext_of_isEmpty {S : Scheme.{0}} [IsEmpty S] (G : SmallEtaleAbelianSheaf S)
    (q : ℕ) :
    Subsingleton (Abelian.Ext (freeSheaf (smallEtaleSiteTopology S) (topEtale S)) G q) := by
  haveI := TraceFormula.Finiteness.subsingleton_H_of_isZero (ShriekFin.isZero_of_isEmpty_scheme G) q
  exact TraceFormula.Finiteness.subsingleton_ext_top_of_H G q

lemma subsingleton_ext_of_Hfin {Z : Scheme.{0}} (W : Z.Etale) (q : ℕ)
    (h : Subsingleton (Hfin ℓ W.left ν q)) :
    Subsingleton (Abelian.Ext (freeSheaf (smallEtaleSiteTopology Z) W) (const Z (Lam ℓ ν)) q) := by
  refine P1Vanish.subsingleton_ext_of_restr W _ q ?_
  have h' := @TraceFormula.Finiteness.subsingleton_ext_top_of_H _ (const W.left (Lam ℓ ν)) q h
  exact P1Vanish.subsingleton_ext_of_iso_right (constIso W.hom (Lam ℓ ν)).symm q h'

theorem subsingleton_Hfin_of_isCompl {Z A B : Scheme.{0}} (iA : A ⟶ Z) (iB : B ⟶ Z)
    [IsOpenImmersion iA] [IsOpenImmersion iB] (hc : IsCompl iA.opensRange iB.opensRange) (q : ℕ)
    (hA : Subsingleton (Hfin ℓ A ν (q + 1))) (hB : Subsingleton (Hfin ℓ B ν (q + 1))) :
    Subsingleton (Hfin ℓ Z ν (q + 1)) := by
  let UA : Z.Etale := Scheme.Etale.mk iA
  let UB : Z.Etale := Scheme.Etale.mk iB
  haveI : IsOpenImmersion UA.hom := inferInstanceAs (IsOpenImmersion iA)
  haveI : IsOpenImmersion UB.hom := inferInstanceAs (IsOpenImmersion iB)
  have hUV : Set.range UA.hom ∪ Set.range UB.hom = Set.univ := by
    have h := hc.codisjoint.eq_top
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    have hx : x ∈ iA.opensRange ⊔ iB.opensRange := by rw [h]; trivial
    exact TopologicalSpace.Opens.mem_sup.mp hx
  haveI : IsEmpty (etaleInter UA UB).left := ⟨fun w ↦ by
    have h1 := MorphismProperty.Over.w (pullback.fst (toTermObj UA) (toTermObj UB))
    have h2 := MorphismProperty.Over.w (pullback.snd (toTermObj UA) (toTermObj UB))
    have ha : (etaleInter UA UB).hom w ∈ iA.opensRange := by
      rw [← h1]; exact ⟨_, rfl⟩
    have hb : (etaleInter UA UB).hom w ∈ iB.opensRange := by
      rw [← h2]; exact ⟨_, rfl⟩
    have : (etaleInter UA UB).hom w ∈ iA.opensRange ⊓ iB.opensRange := ⟨ha, hb⟩
    rw [hc.disjoint.eq_bot] at this
    exact this⟩
  have hW : Subsingleton (Abelian.Ext (freeSheaf (smallEtaleSiteTopology Z) (etaleInter UA UB))
      (const Z (Lam ℓ ν)) q) :=
    P1Vanish.subsingleton_ext_of_restr _ _ q (subsingleton_ext_of_isEmpty _ q)
  exact etaleMV_subsingleton_H_of_isOpenImmersion UA UB hUV _ q
    (subsingleton_ext_of_Hfin ℓ ν UA (q + 1) hA) (subsingleton_ext_of_Hfin ℓ ν UB (q + 1) hB) hW

/-- Cohomology of a smooth affine curve vanishes in degree at least 2 -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] {Y : Scheme.{0}}
    [IsAffine Y] (c : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (hℓ : (ℓ : k) ≠ 0)
    (v : ℕ) (hv : 2 ≤ v) : Subsingleton (Hfin ℓ Y ν v) := by
  obtain ⟨q, rfl⟩ : ∃ q, v = q + 1 := ⟨v - 1, by omega⟩
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : IsNoetherian Y := {}
  haveI : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have hst : ∀ x : Y, IsDomain (Y.presheaf.stalk x) := by
    let e : Γ(Spec (.of k), ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    haveI : IsDomain Γ(Spec (.of k), ⊤) := MulEquiv.isDomain k e.toMulEquiv
    haveI : IsIntegrallyClosed Γ(Spec (.of k), ⊤) := IsIntegrallyClosed.of_equiv e.symm
    exact fun x ↦ (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk c x).1
  have hclosed : ∀ W : Y.Opens, IsClopen (W : Set Y) → IsClosedImmersion W.ι := fun W hW ↦
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hW.isClosed)
  let Pr : Y.Opens → Prop := fun W ↦ Subsingleton (Hfin ℓ W.toScheme ν (q + 1))
  have key : ∀ W : Y.Opens, IsClopen (W : Set Y) → Pr W := by
    refine CurveCd.clopen_induction Pr ?_ ?_ ?_
    · haveI : IsEmpty (⊥ : Y.Opens).toScheme := by
        change IsEmpty (⊥ : Y.Opens)
        exact ⟨fun x ↦ x.2⟩
      exact TraceFormula.Finiteness.subsingleton_H_of_isZero (ShriekFin.isZero_of_isEmpty_scheme _) _
    · intro W hWc hW
      haveI := hclosed W hWc
      haveI : IsIntegral W.toScheme := CurveCd.isIntegral_of_isConnected hst W hW
      haveI : IsAffine W.toScheme := isAffine_of_isAffineHom W.ι
      haveI : SmoothOfRelativeDimension 1 (W.ι ≫ c) :=
        inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (W.ι ≫ c))
      exact subsingleton_Hfin_of_integral (W.ι ≫ c) ℓ hℓ ν (q + 1) hv
    · intro A B _ _ hdisj hA hB
      let iA := Y.homOfLE (le_sup_left : A ≤ A ⊔ B)
      let iB := Y.homOfLE (le_sup_right : B ≤ A ⊔ B)
      have hc : IsCompl iA.opensRange iB.opensRange := by
        rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
        constructor
        · rw [disjoint_iff]
          ext x
          simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
            Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxA hxB
          exact absurd (hdisj.le_bot ⟨hxA, hxB⟩) (by simp)
        · rw [codisjoint_iff]
          ext x
          simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top, Set.mem_univ,
            iff_true]
          exact TopologicalSpace.Opens.mem_sup.mp x.2
      exact subsingleton_Hfin_of_isCompl ℓ ν iA iB hc q hA hB
  have hc : IsCompl (⊤ : Y.Opens).ι.opensRange (⊥ : Y.Opens).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact isCompl_top_bot
  exact subsingleton_Hfin_of_isCompl ℓ ν _ _ hc q (key ⊤ isClopen_univ) (key ⊥ isClopen_empty)

end WeilConjectures.PoincareDuality.AffineCurve
end

end
