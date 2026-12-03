-- Prove2me | solution 1 for KStar.IdealValuations.exists_embedding_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:57:48.811062+00:00
-- url     : https://prove2.me/submissions/0925d137-1c32-45cf-b325-9b3c4cb2728a

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_dc.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfAdjoinTop
import Definitions.hex_e6.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocComplY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain
open KStar.TotallyRealRoots
namespace KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E] [NumberField E]
private theorem mem_indPrime (j : E →+* PadicAlgCl l) (x : 𝓞 E) :
    x ∈ indPrime j ↔ ‖j (x : E)‖ < 1 := Iff.rfl
private theorem indPrime_isPrime (j : E →+* PadicAlgCl l) : (indPrime j).IsPrime := by
  refine ⟨?_, fun {x y} h => ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_indPrime]; simp
  · simp only [mem_indPrime, map_mul, norm_mul] at *
    by_contra hc
    push Not at hc
    have := one_le_mul_of_one_le_of_one_le hc.1 hc.2
    linarith
private theorem l_mem_indPrime (j : E →+* PadicAlgCl l) : (l : 𝓞 E) ∈ indPrime j := by
  rw [mem_indPrime]
  have : j ((l : 𝓞 E) : E) = ((l : ℚ_[l]) : PadicAlgCl l) := by
    rw [show ((l : 𝓞 E) : E) = (l : E) from map_natCast (algebraMap (𝓞 E) E) l, map_natCast]
    exact (map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)) l).symm
  rw [this, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one
private theorem liesOver_of_mem {K : Type*} [Field K] [NumberField K] (P : Ideal (𝓞 K))
    [hP : P.IsPrime] (h : (l : 𝓞 K) ∈ P) : P.LiesOver (Ideal.span {(l : ℤ)}) := by
  have hl : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hm : (Ideal.span {(l : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hl.ne_zero).mpr hl).isMaximal (by simpa using hl.ne_zero)
  refine ⟨hm.eq_of_le (Ideal.comap_isPrime _ _).ne_top ?_⟩
  rw [Ideal.span_singleton_le_iff_mem, Ideal.under, Ideal.mem_comap]
  simpa using h
end KStar.IdealValuations
end

set_option autoImplicit false
open NumberField IsDedekindDomain
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E] [NumberField E]
namespace KStar.IdealValuations
theorem _root_.solution (v : HeightOneSpectrum (𝓞 E)) (hv : (l : 𝓞 E) ∈ v.asIdeal) :
    ∃ j : E →+* PadicAlgCl l, ∀ x : 𝓞 E, ‖j (x : E)‖ < 1 ↔ x ∈ v.asIdeal := by
  let L := IntermediateField.normalClosure ℚ E (AlgebraicClosure E)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure E) :=
    Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)
  have : IsAlgClosure ℚ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ (AlgebraicClosure E) := IsAlgClosure.isGalois ℚ _
  have : IsGalois ℚ L := IsGalois.normalClosure ℚ E (AlgebraicClosure E)
  have : NumberField L := {}
  let j0 : L →ₐ[ℚ] PadicAlgCl l := IsAlgClosed.lift
  have := v.isPrime
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L)
    v.asIdeal (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 E) (𝓞 L))).mp
        (FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 L))]
      exact bot_le)
  have := indPrime_isPrime j0.toRingHom
  have := liesOver_of_mem (l := l) _ (l_mem_indPrime j0.toRingHom)
  have := liesOver_of_mem (l := l) Q (by
    rw [← hQv, Ideal.mem_comap] at hv
    simpa using hv)
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(l : ℤ)})
    Q (indPrime j0.toRingHom) Gal(L/ℚ)
  refine ⟨j0.toRingHom.comp ((σ : L →+* L).comp (algebraMap E L)), fun x => ?_⟩
  rw [← hQv, Ideal.mem_comap, ← Ideal.smul_mem_pointwise_smul_iff (a := σ), hσ, mem_indPrime]
  rfl
end KStar.IdealValuations
