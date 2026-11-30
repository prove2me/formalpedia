-- Prove2me | solution 1 for GlobalTheory.SpanGenLocus.linIndep_at_of_gen_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:13.838887+00:00
-- url     : https://prove2.me/submissions/01c6c64a-7734-47a9-bf6b-2025d17ba138

import Mathlib
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOfQuotientFlatModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open PrimeSpectrum
open GlobalTheory.SpanGenLocus
namespace GlobalTheory.SpanGenLocus
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (q : PrimeSpectrum R) {r : ℕ}
    (hr : Module.rankAtStalk M q = r) (n : Fin r → M)
    (hgen : ∀ x : M, ∃ t ∉ q.asIdeal, t • x ∈ Submodule.span R (Set.range n))
    (c : Fin r → R) (hc : ∑ i, c i • n i = 0) : ∃ t ∉ q.asIdeal, ∀ i, t * c i = 0 := by
  let Rq := Localization.AtPrime q.asIdeal
  let Mq := LocalizedModule q.asIdeal.primeCompl M
  haveI : Module.Free Rq Mq := Module.mem_freeLocus.1 (by rw [Module.freeLocus_eq_univ]; trivial)
  let n' : Fin r → Mq := fun i => LocalizedModule.mk (n i) 1
  have hspan : Submodule.span Rq (Set.range n') = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    induction y using LocalizedModule.induction_on with
    | h x u =>
      obtain ⟨t, ht, hx⟩ := hgen x
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
      have e1 : LocalizedModule.mk x u =
          (Localization.mk (1 : R) (⟨t, ht⟩ * u) : Rq) • LocalizedModule.mk (t • x) 1 := by
        rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
        exact (LocalizedModule.mk_cancel_common_left ⟨t, ht⟩ u x).symm
      have e2 : (LocalizedModule.mk (t • x) 1 : Mq) = ∑ i, (algebraMap R Rq (a i)) • n' i := by
        rw [← ha]
        simp only [n', algebraMap_smul]
        rw [← LocalizedModule.mkLinearMap_apply, map_sum]
        simp [LocalizedModule.mkLinearMap_apply]
      rw [e1, e2]
      exact Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let L : (Fin r → Rq) →ₗ[Rq] Mq := Fintype.linearCombination Rq n'
  have hL : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]; exact hspan
  have hrk : Module.finrank Rq Mq = r := hr
  let b := Module.finBasisOfFinrankEq Rq Mq hrk
  have hinj : Function.Injective L := by
    have h2 : Function.Surjective (b.equivFun.toLinearMap ∘ₗ L) :=
      b.equivFun.surjective.comp hL
    have h3 := OrzechProperty.injective_of_surjective_endomorphism _ h2
    exact fun x y hxy => h3 (by simp [hxy])
  have hz : L (fun i => algebraMap R Rq (c i)) = 0 := by
    simp only [L, Fintype.linearCombination_apply, n', algebraMap_smul]
    have h0 : (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M) (∑ i, c i • n i) = 0 := by
      rw [hc, map_zero]
    simpa [map_sum, LocalizedModule.mkLinearMap_apply] using h0
  have hz' : (fun i => algebraMap R Rq (c i)) = 0 := hinj (by rw [hz, map_zero])
  have hi : ∀ i, ∃ τ : q.asIdeal.primeCompl, (τ : R) * c i = 0 := fun i =>
    (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl Rq (c i)).1 (congrFun hz' i)
  choose τ hτ using hi
  refine ⟨∏ j, (τ j : R), q.asIdeal.primeCompl.prod_mem (fun j _ => (τ j).2), fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (τ j : R)) (Finset.mem_univ i)
  rw [hk, mul_comm (τ i : R) k, mul_assoc, hτ i, mul_zero]
end GlobalTheory.SpanGenLocus
