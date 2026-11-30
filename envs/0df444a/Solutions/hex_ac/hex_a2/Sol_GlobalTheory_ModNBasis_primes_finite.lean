-- Prove2me | solution 1 for GlobalTheory.ModNBasis.primes_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:13.9758+00:00
-- url     : https://prove2.me/submissions/53519748-60fa-4d4c-ac91-d723a8886c4d

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisModN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ModNBasis
variable {O : Type*} [CommRing O] [IsDedekindDomain O]
namespace GlobalTheory.ModNBasis
theorem _root_.solution {n : O} (hn0 : n ≠ 0) :
    {P : Ideal (Localization (primeToSub n)) | P.IsPrime}.Finite := by
  have hfin : {P : Ideal O | P.IsMaximal ∧ n ∈ P}.Finite := by
    have h0 : Ideal.span {n} ≠ 0 := by
      simpa [Ideal.span_singleton_eq_bot] using hn0
    refine ((Ideal.finite_factors h0).image (fun v => v.asIdeal)).subset ?_
    rintro P ⟨hP, hnP⟩
    have hb : P ≠ ⊥ := by
      rintro rfl
      exact hn0 (by simpa using hnP)
    exact ⟨⟨P, hP.isPrime, hb⟩, Ideal.dvd_span_singleton.2 hnP, rfl⟩
  apply ((hfin.insert ⊥).image (Ideal.map (algebraMap O (Localization (primeToSub n))))).subset
  intro P hP
  have hP' : P.IsPrime := hP
  obtain ⟨hQ, hdisj⟩ :=
    (IsLocalization.isPrime_iff_isPrime_disjoint (primeToSub n) _ P).mp hP'
  refine ⟨P.comap (algebraMap O _), ?_, IsLocalization.map_comap (primeToSub n) _ P⟩
  set Q := P.comap (algebraMap O (Localization (primeToSub n)))
  by_cases hb : Q = ⊥
  · exact Or.inl hb
  have hmax : Q.IsMaximal := hQ.isMaximal hb
  right
  refine ⟨hmax, ?_⟩
  by_contra hnQ
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hnQ
  have hc : i ∈ primeToSub n := show IsCoprime i n from ⟨1, y, by linear_combination hyi⟩
  exact Set.disjoint_left.mp hdisj hc hi
end GlobalTheory.ModNBasis
