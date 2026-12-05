-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_isFiniteLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:37.727987+00:00
-- url     : https://prove2.me/submissions/a2336283-d1d5-46eb-b527-a40e08a0ba44

import Mathlib
import Definitions.hex_0e.hex_c0.Def_WeilConjectures_TraceFormula_FinitenessFiniteLcc
import Definitions.hex_8b.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedHeavy
import Theorems.hex_3d.hex_4e.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_of_etale_local
import Theorems.hex_e8.hex_c4.Thm_WeilConjectures_Etale_isFiniteLocallyConstant_pullback_stratum

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_isFiniteLocallyConstant`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Main

variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] [IsNoetherianRing R]
  [Module.Finite R B]

/-- Generic local constancy of a constructible sheaf over a finite algebra -/
theorem _root_.solution [IsReduced B] (p : Ideal R) (hp : p ∈ minimalPrimes R)
    {G : SmallEtaleAbelianSheaf (Spec (.of B))} (hG : IsConstructibleTorsion G) :
    ∃ s ∉ p, IsFiniteLocallyConstant ((smallEtalePullback (Spec.map (CommRingCat.ofHom
      (S := Localization.Away s ⊗[R] B) Algebra.TensorProduct.includeRight.toRingHom))).obj G) := by
  have : p.IsPrime := hp.1.1
  have : IsNoetherianRing B := isNoetherian_of_tower R inferInstance
  have : Algebra.IsIntegral R B := inferInstance
  let Y := Spec (CommRingCat.of B)
  let π : Y ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨S, hS⟩ := exists_stratification_of_isAffine hG
  let W : S.ι → Y.Opens := fun k ↦ intOpen S k
  let Bad : Set Y := (⋃ k, (W k : Set Y))ᶜ
  have hBad : IsClosed (π '' Bad) :=
    π.isClosedMap _ (isOpen_iUnion fun k ↦ (W k).2).isClosed_compl
  let P : PrimeSpectrum R := ⟨p, inferInstance⟩
  have hP : P ∉ π '' Bad := by
    rintro ⟨y, hyB, hyP⟩
    apply hyB
    have hy : (y : PrimeSpectrum B).asIdeal.comap (algebraMap R B) = p := by
      have := congrArg PrimeSpectrum.asIdeal hyP
      exact this
    have hmax : ∀ y' : Y, y' ⤳ y → y' = y := fun y' h ↦
      eq_of_specializes_of_comap_eq (R := R) (B := B) hp (y := y) (y' := y') hy h
    have hyS : y ∈ ⋃ k, Set.range (S.map k) := by rw [S.iUnion_range]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hyS
    exact Set.mem_iUnion.2 ⟨k, mem_interior_of_isLocallyClosed hmax (S.range_locallyClosed k) hk⟩
  obtain ⟨_, ⟨s, rfl⟩, hPs, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := P) hP hBad.isOpen_compl
  refine ⟨s, hPs, ?_⟩

  let i_s := Spec.map (CommRingCat.ofHom (S := Localization.Away s ⊗[R] B)
    Algebra.TensorProduct.includeRight.toRingHom)
  have hsq := (isPullback_SpecTensor R (Localization.Away s) B).w
  have hgood : ∀ x, ∃ k, i_s x ∈ (W k : Set Y) := by
    intro x
    have hx : π (i_s x) ∈ (↑(PrimeSpectrum.basicOpen s) : Set (PrimeSpectrum R)) := by
      have e : π (i_s x) = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
          (Spec.map (CommRingCat.ofHom (S := Localization.Away s ⊗[R] B)
            Algebra.TensorProduct.includeLeftRingHom) x) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hsq]
      rw [e]
      have hr := PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
      change _ ∈ (↑(PrimeSpectrum.basicOpen s) : Set (PrimeSpectrum R))
      rw [← hr]
      exact ⟨_, rfl⟩
    have hx' : i_s x ∉ Bad := fun hb ↦ hsub hx ⟨_, hb, rfl⟩
    simp only [Bad, Set.mem_compl_iff, not_not, Set.mem_iUnion] at hx'
    exact hx'
  choose k hk using hgood
  refine isFiniteLocallyConstant_of_etale_local
    (fun x ↦ pullback i_s (W (k x)).ι) (fun x ↦ pullback.fst i_s (W (k x)).ι) ?_ ?_
  · intro x
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact hk x
  · intro x
    have h := isFiniteLocallyConstant_pullback (pullback.snd i_s (W (k x)).ι)
      (isFiniteLocallyConstant_interior S hS (k x))
    have hc : pullback.fst i_s (W (k x)).ι ≫ i_s = pullback.snd i_s (W (k x)).ι ≫ (W (k x)).ι :=
      pullback.condition
    let e₁ := ((smallEtalePullbackComp (pullback.fst i_s (W (k x)).ι) i_s).app G).symm
    rw [hc] at e₁
    exact (isFiniteLocallyConstant_iso
      (e₁ ≪≫ (smallEtalePullbackComp (pullback.snd i_s (W (k x)).ι) (W (k x)).ι).app G)).mpr h

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
