-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.subsingleton_H_of_proper_smooth_dimLeOne
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:16:00.012321+00:00
-- url     : https://prove2.me/submissions/e414ea6f-eefc-4027-bba2-02449058c791

import Mathlib
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
import Theorems.hex_d4.hex_8a.Thm_WeilConjectures_Etale_CurveCd_clopen_induction
import Theorems.hex_cb.hex_81.Thm_WeilConjectures_Etale_CurveCd_isFinite_of_proper_dimZero
import Theorems.hex_f1.hex_47.Thm_WeilConjectures_Etale_CurveCd_smoothOfRelativeDimension_of_smooth
import Theorems.hex_76.hex_35.Thm_WeilConjectures_Etale_CurveCd_subsingleton_H_shriek_of_closed_prime
import Theorems.hex_a7.hex_86.Thm_WeilConjectures_Etale_RfShriek_isConstructibleTorsion_shriek_of_isConstructible
import Theorems.hex_53.hex_41.Thm_WeilConjectures_CurveTrace_lcc_constructible_field

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.subsingleton_H_of_proper_smooth_dimLeOne`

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

theorem subsingleton_H_of_proper_dimZero {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]
    (hdim : topologicalKrullDim Z ≤ 0) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0) (G : SmallEtaleAbelianSheaf Z)
    (hG : IsConstructibleTorsion G) (hℓG : ℓ • 𝟙 G = 0) (r : ℕ) (hr : 0 < r) :
    Subsingleton (G.H r) := by
  haveI := isFinite_of_proper_dimZero c hdim
  let a : Z ⟶ Proj.PS K 0 := c ≫ inv (ProjSpace.π K 0)
  haveI : IsFinite a := inferInstance
  exact RfShriek.subsingleton_H_of_finite_PS a (n := 0) (by exact_mod_cast hdim) ℓ hℓ G hG hℓG r
    (by omega)

theorem subsingleton_H_of_isCompl {Z A B : Scheme.{0}} [IsNoetherian Z] (iA : A ⟶ Z)
    (iB : B ⟶ Z) [IsOpenImmersion iA] [IsOpenImmersion iB]
    (hc : IsCompl iA.opensRange iB.opensRange) (ℓ r : ℕ)
    (hA : ∀ G : SmallEtaleAbelianSheaf A, IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      Subsingleton (G.H r))
    (hB : ∀ G : SmallEtaleAbelianSheaf B, IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      Subsingleton (G.H r))
    (G : SmallEtaleAbelianSheaf Z) (hG : IsConstructibleTorsion G) (hℓG : ℓ • 𝟙 G = 0) :
    Subsingleton (G.H r) := by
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
      simpa using this
    · intro hb
      rcases TopologicalSpace.Opens.mem_sup.mp hsup with ha | hb'
      · exact ha
      · exact absurd hb' hb
  haveI : IsClosedImmersion iA := IsClosedImmersion.of_isPreimmersion iA (by
    rw [hrA, ← Scheme.Hom.coe_opensRange]
    exact iB.opensRange.isOpen.isClosed_compl)
  haveI : IsClosedImmersion iB := IsClosedImmersion.of_isPreimmersion iB (by
    rw [← compl_compl (Set.range iB.base), ← hrA, ← Scheme.Hom.coe_opensRange]
    exact iA.opensRange.isOpen.isClosed_compl)
  have hS := excision_shortExact iB G
  have h₃ : Subsingleton ((excisionComplex iB G).X₃.H r) := by
    have := hB ((smallEtalePullback iB).obj G) (isConstructibleTorsion_pullback iB hG)
      (TorsionKilling.nsmul_id_map _ hℓG)
    exact (HClosedEquiv iB ((smallEtalePullback iB).obj G) r).toEquiv.subsingleton
  have hsub : Set.range (jCompl iB).base ⊆ Set.range iA.base := by
    rw [hrA, Scheme.Opens.range_ι]
    exact fun x hx ↦ hx
  let F := (restr (jCompl iB)).obj G
  have hF : IsConstructibleTorsion F :=
    (isConstructibleTorsion_iso ((restrIsoPullback (jCompl iB)).app G)).mpr
      (isConstructibleTorsion_pullback _ hG)
  have h₁ : Subsingleton ((excisionComplex iB G).X₁.H r) :=
    WeilConjectures.Etale.CurveCd.subsingleton_H_shriek_of_closed_prime (jCompl iB) iA hsub ℓ F
      (RfShriek.isConstructibleTorsion_shriek_of_isConstructible (jCompl iB) hF)
      (TorsionKilling.nsmul_id_map _ hℓG) r hA
  exact TraceFormula.Finiteness.subsingleton_H_middle hS r

section Skeleton

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

/-- Cohomological dimension two of a proper smooth curve for constructible torsion coefficients -/
theorem _root_.solution {X : Scheme.{0}} (cX : X ⟶ Spec (.of K))
    [IsProper cX] [Smooth cX] (hdim : topologicalKrullDim X ≤ 1) (ℓ : ℕ) (hℓ : (ℓ : K) ≠ 0)
    (G : SmallEtaleAbelianSheaf X) (hG : IsConstructibleTorsion G) (hℓG : ℓ • 𝟙 G = 0) (r : ℕ)
    (hr : 2 < r) : Subsingleton (G.H r) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian cX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace cX
  haveI : IsNoetherian X := {}
  have hst : ∀ x : X, IsDomain (X.presheaf.stalk x) := by
    let e : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    haveI : IsDomain Γ(Spec (.of K), ⊤) := MulEquiv.isDomain K e.toMulEquiv
    haveI : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv e.symm
    exact fun x ↦ (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk cX x).1
  have hnoeth : ∀ W : X.Opens, IsNoetherian W.toScheme := fun W ↦ by
    haveI : TopologicalSpace.NoetherianSpace W.toScheme := by
      change TopologicalSpace.NoetherianSpace (W : Set X)
      infer_instance
    exact {}
  have hclosed : ∀ W : X.Opens, IsClopen (W : Set X) → IsClosedImmersion W.ι := fun W hW ↦
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hW.isClosed)
  let Pr : X.Opens → Prop := fun W ↦ ∀ G : SmallEtaleAbelianSheaf W.toScheme,
    IsConstructibleTorsion G → ℓ • 𝟙 G = 0 → Subsingleton (G.H r)
  have key : ∀ W : X.Opens, IsClopen (W : Set X) → Pr W := by
    refine clopen_induction Pr ?_ ?_ ?_
    · intro G hG hℓG
      haveI : IsEmpty (⊥ : X.Opens).toScheme := by
        change IsEmpty (⊥ : X.Opens)
        exact ⟨fun x ↦ x.2⟩
      haveI : IsEmpty (TopologicalSpace.IrreducibleCloseds (⊥ : X.Opens).toScheme) :=
        ⟨fun C ↦ C.isIrreducible'.nonempty.elim fun x _ ↦ isEmptyElim x⟩
      haveI := hclosed ⊥ isClopen_empty
      have h0 : topologicalKrullDim (⊥ : X.Opens).toScheme ≤ 0 := by
        unfold topologicalKrullDim
        rw [Order.krullDim_eq_bot]
        exact bot_le
      exact subsingleton_H_of_proper_dimZero ((⊥ : X.Opens).ι ≫ cX) h0 ℓ hℓ G hG hℓG r
        (by omega)
    · intro W hWc hW G hG hℓG
      haveI := hclosed W hWc
      haveI : IsIntegral W.toScheme := isIntegral_of_isConnected hst W hW
      have hle : topologicalKrullDim W.toScheme ≤ 1 :=
        (topologicalKrullDim_subspace_le X (W : Set X)).trans hdim
      by_cases hd0 : topologicalKrullDim W.toScheme ≤ 0
      · exact subsingleton_H_of_proper_dimZero (W.ι ≫ cX) hd0 ℓ hℓ G hG hℓG r (by omega)
      · have h1 : topologicalKrullDim W.toScheme = (1 : ℕ) := by
          revert hle hd0
          generalize topologicalKrullDim W.toScheme = d
          intro hle hd0
          induction d using WithBot.recBotCoe with
          | bot => exact absurd bot_le hd0
          | coe e =>
            induction e using ENat.recTopCoe with
            | top => exact absurd (show (⊤ : ℕ∞) ≤ 1 by exact_mod_cast hle) (by simp)
            | coe m =>
              have hm1 : m ≤ 1 := by exact_mod_cast hle
              have hm0 : ¬ m ≤ 0 := fun h ↦ hd0 (by exact_mod_cast h)
              obtain rfl : m = 1 := by omega
              norm_cast
        haveI := smoothOfRelativeDimension_of_smooth (W.ι ≫ cX) 1 h1
        have := TraceFormula.Finiteness.subsingleton_H_of_properCurve (W.ι ≫ cX) ℓ hℓ G
          (CurveTrace.lcc_constructible_field (isConstructibleTorsion_pullback (genericMap W.toScheme) hG))
          hℓG (r - 3)
        rwa [show r - 3 + 3 = r by omega] at this
    · intro A B _ _ hdisj hA hB G hG hℓG
      let iA := X.homOfLE (le_sup_left : A ≤ A ⊔ B)
      let iB := X.homOfLE (le_sup_right : B ≤ A ⊔ B)
      haveI := hnoeth (A ⊔ B)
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
      exact subsingleton_H_of_isCompl iA iB hc ℓ r hA hB G hG hℓG
  have hc : IsCompl (⊤ : X.Opens).ι.opensRange (⊥ : X.Opens).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact isCompl_top_bot
  exact subsingleton_H_of_isCompl _ _ hc ℓ r (key ⊤ isClopen_univ) (key ⊥ isClopen_empty) G hG
    hℓG

end Skeleton

end WeilConjectures.Etale.CurveCd
end

end
