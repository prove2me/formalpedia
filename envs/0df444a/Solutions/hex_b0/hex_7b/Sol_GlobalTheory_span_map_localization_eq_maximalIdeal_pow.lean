-- Prove2me | solution 1 for GlobalTheory.span_map_localization_eq_maximalIdeal_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:01.355843+00:00
-- url     : https://prove2.me/submissions/3b956a53-f86b-45ca-9fec-a1e86205510e

import Mathlib
import Definitions.hex_b4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalHeightOneLocalization
import Theorems.hex_59.hex_48.Thm_GlobalTheory_pow_eq_of_associated_pow_irreducible
import Theorems.hex_93.hex_8f.Thm_GlobalTheory_associated_of_pow_associated_irreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R]
    (Q : Ideal R) [Q.IsPrime] (hV : IsDiscreteValuationRing (Localization.AtPrime Q))
    {W : Type} [CommRing W] [IsDomain W] (ϖ : W) (hϖ : Irreducible ϖ) (g : R →+* W)
    (hg : Function.Injective g) (hu : ∀ r, r ∉ Q → IsUnit (g r))
    (hπ : ∃ π ∈ Q, Associated (g π) ϖ) (h : R) (hh : h ≠ 0) (n : ℕ)
    (hn : Associated (g h) (ϖ ^ n)) :
    (Ideal.span {h}).map (algebraMap R (Localization.AtPrime Q)) =
      maximalIdeal (Localization.AtPrime Q) ^ n := by
  obtain ⟨π₀, hπ₀Q, hπ₀⟩ := hπ
  let G : Localization.AtPrime Q →+* W :=
    IsLocalization.lift (M := Q.primeCompl) (S := Localization.AtPrime Q) (g := g)
      (fun y => hu y y.2)
  have hG : ∀ r, G (algebraMap R (Localization.AtPrime Q) r) = g r := fun r =>
    IsLocalization.lift_eq _ r
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime Q)
  have h2 : algebraMap R (Localization.AtPrime Q) π₀ ≠ 0 := by
    intro e
    apply hϖ.ne_zero
    exact hπ₀.eq_zero_iff.1 (by rw [← hG, e, map_zero])
  have h1 : algebraMap R (Localization.AtPrime Q) h ≠ 0 := by
    intro e
    apply hh
    apply hg
    rw [← hG, e, map_zero, map_zero]
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible h1 hp
  obtain ⟨j, hj⟩ := IsDiscreteValuationRing.associated_pow_irreducible h2 hp
  have hj1 : 1 ≤ j := by
    by_contra hj0
    have hj0' : j = 0 := by omega
    subst hj0'
    have hmem : algebraMap R (Localization.AtPrime Q) π₀ ∈ maximalIdeal (Localization.AtPrime Q) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q π₀).2 hπ₀Q
    rw [pow_zero, associated_one_iff_isUnit] at hj
    exact (IsLocalRing.mem_maximalIdeal _).1 hmem hj
  have hGp : Associated (G p) ϖ := by
    have := hj.map G
    rw [hG, map_pow] at this
    exact associated_of_pow_associated_irreducible hϖ hj1 (this.symm.trans hπ₀)
  have hk' : Associated (g h) (ϖ ^ k) := by
    have := hk.map G
    rw [hG, map_pow] at this
    exact this.trans (hGp.pow_pow)
  have hkn : k = n := pow_eq_of_associated_pow_irreducible hϖ (hk'.symm.trans hn)
  subst hkn
  rw [Ideal.map_span, Set.image_singleton, hp.maximalIdeal_eq, Ideal.span_singleton_pow]
  exact Ideal.span_singleton_eq_span_singleton.2 hk
end GlobalTheory
