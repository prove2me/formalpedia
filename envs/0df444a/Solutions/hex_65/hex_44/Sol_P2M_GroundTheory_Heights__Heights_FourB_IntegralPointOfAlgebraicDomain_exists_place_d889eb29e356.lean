-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_IntegralPointOfAlgebraicDomain_exists_place_d889eb29e356
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:05:54.705165+00:00
-- url     : https://prove2.me/submissions/bb02c859-e0f9-4f42-87cb-ced449ecc03a

import Mathlib
import Definitions.hex_cc.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsIntegralPointAlgebraic
import Definitions.hex_72.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_NormLeOneIffIsIntegralElemOfEquiv
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_f1.hex_80.Def_GroundTheory_GlobalFields_CompletionAtPlace
import Definitions.hex_68.hex_cd.Def_GroundTheory_GlobalFields_CompletionAtPlace_Integers
import Definitions.hex_69.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PIntegralPointOfAlgebraicDomain
import Theorems.hex_b2.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_FourB_IntegralPointOfAlgebraicDomain_exists_valuationSubring_0f9f3f936455
import Theorems.hex_e9.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_FourB_IntegralPointOfAlgebraicDomain_algebraMap_ringOfIntegers_mem_f69b7c0dd412

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel
noncomputable section
open GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
variable {K : Type*} [Field K] {S : Type*} [CommRing S]
  [Algebra S K] [IsFractionRing S K] (M : Ideal S) [M.IsMaximal]
namespace GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
theorem _root_.solution [NumberField K] (x₀ : 𝓞 K) (hx₀ : x₀ ≠ 0) (s₀ : S) (hs₀ : s₀ ∈ M)
    (h₀ : algebraMap S K s₀ = algebraMap (𝓞 K) K x₀) :
    ∃ w : HeightOneSpectrum (𝓞 K), (∀ s : S, w.valuation K (algebraMap S K s) ≤ 1) ∧
      ∀ s ∈ M, w.valuation K (algebraMap S K s) < 1 := by
  obtain ⟨B, hSB, hMB⟩ := exists_valuationSubring (K := K) M
  have hO : ∀ x : 𝓞 K, B.valuation (algebraMap (𝓞 K) K x) ≤ 1 := fun x ↦
    (B.valuation_le_one_iff _).2 (algebraMap_ringOfIntegers_mem B x)
  let φ : 𝓞 K →+* B := (algebraMap (𝓞 K) K).codRestrict B (algebraMap_ringOfIntegers_mem B)
  let P : Ideal (𝓞 K) := (IsLocalRing.maximalIdeal B).comap φ
  have hP : ∀ x : 𝓞 K, x ∈ P ↔ B.valuation (algebraMap (𝓞 K) K x) < 1 := fun x ↦
    B.valuation_lt_one_iff (φ x)
  have hne : P ≠ ⊥ := by
    intro h
    have hx : x₀ ∈ P := (hP x₀).2 (h₀ ▸ hMB s₀ hs₀)
    rw [h, Ideal.mem_bot] at hx
    exact hx₀ hx
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.comap_isPrime φ _, hne⟩
  have key : ∀ z : K, w.valuation K z ≤ 1 →
      B.valuation z ≤ 1 ∧ (w.valuation K z < 1 → B.valuation z < 1) := by
    intro z hz
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer z hz
    have hd : B.valuation (algebraMap (𝓞 K) K d) = 1 :=
      le_antisymm (hO d) (not_lt.1 fun h ↦ d.2 ((hP d).2 h))
    have hzn : B.valuation z = B.valuation (algebraMap (𝓞 K) K n) := by
      rw [← hnd, map_mul, hd, mul_one]
    refine ⟨hzn ▸ hO n, fun hlt ↦ ?_⟩
    rw [hzn, ← hP n]
    change n ∈ w.asIdeal
    rw [← w.valuation_lt_one_iff_mem (K := K)]
    change w.valuation K (algebraMap (𝓞 K) K n) < 1
    rw [← hnd, map_mul,
      w.valuation_eq_one_iff_notMem.2 d.2, mul_one]
    exact hlt
  refine ⟨w, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · by_contra h
    rw [not_le] at h
    have hx0 : algebraMap S K s ≠ 0 := by
      intro hx
      rw [hx, map_zero] at h
      exact not_lt.2 zero_le (h.trans' zero_lt_one)
    have h1 := ((w.valuation K).one_lt_val_iff hx0).1 h
    have h2 := (key _ h1.le).2 h1
    have h3 := (B.valuation.one_lt_val_iff hx0).2 h2
    exact not_lt.2 ((B.valuation_le_one_iff _).2 (hSB s)) h3
  · by_contra h
    rw [not_lt] at h
    have hx0 : algebraMap S K s ≠ 0 := by
      intro hx
      rw [hx, map_zero] at h
      exact not_le.2 zero_lt_one h
    have h1 := ((w.valuation K).one_le_val_iff hx0).1 h
    have h2 := (key _ h1).1
    have h3 := (B.valuation.one_le_val_iff hx0).2 h2
    exact not_lt.2 h3 (hMB s hs)
end GroundTheory.Heights₂.Heights.FourB.IntegralPointOfAlgebraicDomain
