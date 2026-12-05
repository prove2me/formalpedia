-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_closed_finiteEtale_lcc_off
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:27:08.34253+00:00
-- url     : https://prove2.me/submissions/45841421-7411-460f-9212-9fbac6b0b666

import Mathlib
import Definitions.hex_34.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratClosed
import Theorems.hex_2e.hex_50.Thm_WeilConjectures_TraceFormula_Finiteness_isClosedImmersion_coprodDesc
import Theorems.hex_43.hex_13.Thm_WeilConjectures_TraceFormula_Finiteness_range_coprodDesc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_closed_finiteEtale_lcc_off`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.ProjLine WeilConjectures.Etale WeilConjectures.P1Coherent WeilConjectures.P1Coherent.P1Open

open CommRingCat (ofHom)

universe u

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ULift.algebra'

set_option backward.isDefEq.respectTransparency false in

/-- A finite étale divisor off which a sheaf is locally constant -/
theorem _root_.solution {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (m : P1 B ⟶ P1 A)
    (hm : P1.ιU B ≫ m = Spec.map (ofHom (Polynomial.mapRingHom φ)) ≫ P1.ιU A)
    {F : SmallEtaleAbelianSheaf (P1 A)} {f₀ : A[X]}
    (hF : IsFiniteLocallyConstant ((smallEtalePullback
      (Spec.map (ofHom (algebraMap A[X] (Localization.Away f₀))) ≫ P1.ιU A)).obj F))
    {g : B[X]} (hg : g.Monic) (hsep : IsCoprime g (derivative g)) {N : ℕ}
    (hN : g ^ N ∈ Ideal.span {f₀.map φ}) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ P1 B) (_ : IsClosedImmersion i),
      IsFinite (i ≫ P1.π B) ∧ Etale (i ≫ P1.π B) ∧
      IsFiniteLocallyConstant ((smallEtalePullback (jCompl i)).obj ((smallEtalePullback m).obj F)) := by
  have := isClosedImmersion_rootι B hg
  have := isClosedImmersion_infι B
  let i := coprod.desc (rootι B g) (infι B)
  have hi : IsClosedImmersion i :=
    isClosedImmersion_coprodDesc _ _ (disjoint_range_rootι_infι B g)
  refine ⟨_, i, hi, ?_, ?_, ?_⟩
  · rw [coprod.desc_comp]
    have := isFinite_rootι_π B hg
    have : IsFinite (infι B ≫ P1.π B) := by rw [infι_π]; infer_instance
    infer_instance
  · rw [coprod.desc_comp]
    have := etale_rootι_π B hg hsep
    have : Etale (infι B ≫ P1.π B) := by rw [infι_π]; infer_instance
    exact coprodDesc_of_isZariskiLocalAtSource @Etale _ _ ‹_› ‹_›
  · let ψ := Spec.map (ofHom (algebraMap A[X] (Localization.Away f₀)))
    have hsub : Set.range (jCompl i ≫ m) ⊆ Set.range (ψ ≫ P1.ιU A) := by
      rintro _ ⟨x, rfl⟩
      have hx : jCompl i x ∉ Set.range i := by
        have : jCompl i x ∈ Set.range (jCompl i) := ⟨x, rfl⟩
        rw [Scheme.Opens.range_ι] at this
        exact this
      rw [range_coprodDesc] at hx
      obtain ⟨q, hq, hgq⟩ := exists_of_not_mem_range B g (jCompl i x) (fun h ↦ hx (Or.inl h))
        (fun h ↦ hx (Or.inr h))
      rw [Scheme.Hom.comp_apply, ← hq, ← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply]
      have hf₀ : (Spec.map (ofHom (Polynomial.mapRingHom φ)) q : PrimeSpectrum A[X]) ∈
          (PrimeSpectrum.basicOpen f₀ : Set (PrimeSpectrum A[X])) := by
        change f₀ ∉ Ideal.comap (Polynomial.mapRingHom φ) q.asIdeal
        rw [Ideal.mem_comap]
        intro h
        apply hgq
        apply q.isPrime.mem_of_pow_mem N
        exact (Ideal.span_singleton_le_iff_mem _).mpr h hN
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f₀) f₀] at hf₀
      obtain ⟨y, hy⟩ := hf₀
      exact ⟨y, by rw [Scheme.Hom.comp_apply]; exact congrArg _ hy⟩
    let k := IsOpenImmersion.lift (ψ ≫ P1.ιU A) (jCompl i ≫ m) hsub
    have hk : k ≫ ψ ≫ P1.ιU A = jCompl i ≫ m := IsOpenImmersion.lift_fac _ _ _
    exact isFiniteLocallyConstant_pullback_pullback _ _
      (isFiniteLocallyConstant_pullback_of_fac k _ hk hF)

end WeilConjectures.TraceFormula.Finiteness
end

end
