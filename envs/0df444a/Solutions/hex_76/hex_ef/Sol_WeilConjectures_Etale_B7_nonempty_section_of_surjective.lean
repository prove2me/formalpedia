-- Prove2me | solution 1 for WeilConjectures.Etale.B7.nonempty_section_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:41.559714+00:00
-- url     : https://prove2.me/submissions/e273c5de-8996-4cde-83a3-36bfe7903dc3

import Mathlib
import Definitions.hex_56.hex_b9.Def_WeilConjectures_Etale_FiniteEtaleSections
import Theorems.hex_07.hex_c5.Thm_WeilConjectures_Etale_B7_exists_orth
import Theorems.hex_0a.hex_1d.Thm_WeilConjectures_Etale_B7_nonempty_section_of_data
import Theorems.hex_39.hex_e5.Thm_WeilConjectures_Etale_HenselPair_exists_etaleLift_of_quotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.nonempty_section_of_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.B7

universe u

section Lift

variable {R K Ct : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommRing Ct] [Algebra R Ct]

end Lift

section Main

variable {R K : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K]

variable (K) in
include K in

/-- Finite étale faithfully flat algebras over a quotient of a nice domain have a section -/
theorem _root_.solution {S C : Type u} [CommRing S] (π : R →+* S)
    (hπ : Function.Surjective π) [CommRing C] [Algebra S C] [Algebra.Etale S C]
    [Module.Finite S C] [Module.FaithfullyFlat S C] : Nonempty (C →ₐ[S] S) := by
  classical

  let I := RingHom.ker π
  let e0 : R ⧸ I ≃+* S := RingHom.quotientKerEquivOfSurjective hπ
  have hf : ((algebraMap S C).comp e0.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e0.bijective)
      (RingHom.etale_algebraMap.2 inferInstance)
  obtain ⟨Ct, _, _, gt, hCt, hgs, hgc, -⟩ := HenselPair.exists_etaleLift_of_quotient I _ hf
  let : Algebra R S := π.toAlgebra
  let : Algebra R C := ((algebraMap S C).comp π).toAlgebra
  have : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have hgc' : ∀ r, gt (algebraMap R Ct r) = algebraMap R C r := by
    intro r
    have := congrArg (· r) hgc
    simp only [RingHom.comp_apply] at this
    rw [this]
    change algebraMap S C (e0 (Ideal.Quotient.mk I r)) = algebraMap S C (π r)
    rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
  let gA : Ct →ₐ[R] C := { gt with commutes' := hgc' }

  obtain ⟨ι, _, ε, hεc, hG⟩ := exists_decomposition (R := R) K Ct
  let εb : ι → C := fun p ↦ gt (ε p)
  have hεb : CompleteOrthogonalIdempotents εb := hεc.map gt

  have hfac : ∀ p, ∃ e : S, IsIdempotentElem e ∧ (∀ s : S, algebraMap S C s * εb p = 0 ↔
      s ∈ Ideal.span {e}) ∧ ∀ c : C, ∃ s : S, algebraMap S C s * εb p = c * εb p := by
    intro p
    have : Fact (IsIdempotentElem (ε p)) := ⟨hεc.idem p⟩
    have : Fact (IsIdempotentElem (εb p)) := ⟨hεb.idem p⟩
    let D := Ct ⧸ Ideal.span {1 - ε p}
    let T := C ⧸ Ideal.span {1 - εb p}
    have : Module.Flat Ct D := IsLocalization.flat D (Submonoid.powers (ε p))
    have : Module.Flat R D := Module.Flat.trans R Ct D
    have : Module.Flat C T := IsLocalization.flat T (Submonoid.powers (εb p))
    have : Module.Flat S T := Module.Flat.trans S C T
    have : Algebra.FinitePresentation S T :=
      Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
    have : Module.Finite S T :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ S _).toLinearMap Ideal.Quotient.mk_surjective
    have hD : ∀ d : D, ∃ s : R, s ≠ 0 ∧ ∃ a : R, s • d = algebraMap R D a := by
      intro d
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      obtain ⟨s, hs, a, ha⟩ := hG p d
      refine ⟨s, hs, a, ?_⟩
      have h1 := congrArg (Ideal.Quotient.mkₐ R (Ideal.span {1 - ε p})) ha
      rw [map_smul, map_smul, map_mul, Ideal.Quotient.mkₐ_eq_mk, mk_self_eq_one, one_mul] at h1
      rw [Algebra.algebraMap_eq_smul_one, ← h1]
    have hepiD := epi_of_torsion hD
    have hle : Ideal.span {1 - ε p} ≤ Ideal.comap (gA : Ct →+* C) (Ideal.span {1 - εb p}) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      change gt (1 - ε p) ∈ _
      rw [map_sub, map_one]
      exact Ideal.subset_span rfl
    let Φ : D →ₐ[R] T := Ideal.quotientMapₐ _ gA hle
    have hΦ : Function.Surjective Φ := Ideal.quotientMap_surjective (H := hle) hgs
    have hepiT := epi_of_surjective (S := S) Φ hΦ hepiD
    have hsurj := surjective_algebraMap_of_epi hepiT
    obtain ⟨e, he, hker⟩ := exists_idem_ker hsurj
    have hmk : ∀ s : S, algebraMap S T s = Ideal.Quotient.mk _ (algebraMap S C s) := fun _ ↦ rfl
    refine ⟨e, he, fun s ↦ ?_, fun c ↦ ?_⟩
    · rw [← mk_eq_zero_iff_mul (hεb.idem p), ← hmk, ← hker, RingHom.mem_ker]
    · obtain ⟨s, hs⟩ := hsurj (Ideal.Quotient.mk _ c)
      refine ⟨s, ?_⟩
      rw [hmk, ← sub_eq_zero, ← map_sub] at hs
      rw [← sub_eq_zero, ← sub_mul]
      exact (mk_eq_zero_iff_mul (hεb.idem p) _).1 hs
  choose e he hker hsurj using hfac

  have hspan : Ideal.span (Set.range fun p ↦ 1 - e p) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have hmem : ∀ p, εb p ∈ Ideal.map (algebraMap S C) m := by
      intro p
      have h0 : algebraMap S C (e p) * εb p = 0 := (hker p (e p)).2 (Ideal.subset_span rfl)
      have h1 : εb p = εb p * algebraMap S C (1 - e p) := by
        rw [map_sub, map_one, mul_sub, mul_one, mul_comm, h0, sub_zero]
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hle (Ideal.subset_span ⟨p, rfl⟩)))
    have h1 : (1 : C) ∈ Ideal.map (algebraMap S C) m := by
      rw [← hεb.complete]
      exact Ideal.sum_mem _ fun p _ ↦ hmem p
    have := Ideal.comap_map_eq_self_of_faithfullyFlat (A := S) (B := C) m
    rw [(Ideal.eq_top_iff_one _).2 h1, Ideal.comap_top] at this
    exact hm.ne_top this.symm

  obtain ⟨g, hg, hgf⟩ := exists_orth (fun p ↦ 1 - e p) (fun p ↦ (he p).one_sub) hspan
  refine nonempty_section_of_data εb hεb g hg hsurj fun p s hs ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ((hker p s).1 hs)
  have := hgf p
  rw [sub_sub_cancel] at this
  rw [mul_comm r, ← mul_assoc, this, zero_mul]

end Main

end WeilConjectures.Etale.B7
end

end
