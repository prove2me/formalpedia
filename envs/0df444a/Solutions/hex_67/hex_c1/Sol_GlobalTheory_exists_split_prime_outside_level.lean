-- Prove2me | solution 1 for GlobalTheory.exists_split_prime_outside_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:54.29705+00:00
-- url     : https://prove2.me/submissions/fae0d8f5-a397-4a5d-9ab7-659635672968

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPrimeOutsideLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H), ∃ (𝔓 : Ideal (𝓞 E)) (p : ℕ), 𝔓.IsMaximal ∧ 𝔓 ⊔ 𝔓.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤ ∧ p.Prime ∧ (p : 𝓞 E) ∈ 𝔓 ∧ ¬ p ∣ l.M' := by
  intro E _ _ _ H l
  have hM : 0 < l.M' := Nat.lcm_pos (by have := l.three_le; omega) l.A_pos
  set c : ℕ := 2 * l.M' with hc
  have hd := H.d_prime.pos
  have hn : c ^ 2 * H.d + 1 ≠ 1 := by
    have : 0 < c ^ 2 * H.d := by positivity
    omega
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn
  have hpc : ¬ p ∣ c := fun h => by
    have h1 : p ∣ c ^ 2 * H.d := (h.trans (dvd_pow_self c two_ne_zero)).mul_right _
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 hpn))
  have hp2 : ¬ p ∣ 2 := fun h => hpc (h.mul_right _)
  have hpM : ¬ p ∣ l.M' := fun h => hpc (h.mul_left _)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  haveI hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    Ideal.IsPrime.isMaximal ((Ideal.span_singleton_prime hpZ.ne_zero).2 hpZ)
      (by simpa using hp.ne_zero)
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 E)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ (𝓞 E)).injective_int]
      exact bot_le)
  have hpQ : (p : 𝓞 E) ∈ Q := by
    have : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 E)) := by
      rw [hQc]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  refine ⟨Q, p, hQ, ?_, hp, hpQ, hpM⟩
  have hprod : (1 + (c : 𝓞 E) * H.rt) * (1 - (c : 𝓞 E) * H.rt) ∈ Q := by
    obtain ⟨k, hk⟩ := hpn
    have h1 : (1 + (c : 𝓞 E) * H.rt) * (1 - (c : 𝓞 E) * H.rt) = (p : 𝓞 E) * (k : 𝓞 E) := by
      have h2 : (c : 𝓞 E) ^ 2 * (H.d : 𝓞 E) + 1 = (p : 𝓞 E) * (k : 𝓞 E) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → 𝓞 E) hk
      linear_combination h2 - (c : 𝓞 E) ^ 2 * H.rt_sq
    rw [h1]
    exact Q.mul_mem_right _ hpQ
  have key : ∀ β ∈ Q, β + H.bar β = 2 →
      Q ⊔ Q.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤ := by
    intro β hβ h2
    have hm2 : (2 : 𝓞 E) ∈ Q ⊔ Q.map (H.bar : 𝓞 E →+* 𝓞 E) := by
      rw [← h2]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hβ)
        (Ideal.mem_sup_right (Ideal.mem_map_of_mem (H.bar : 𝓞 E →+* 𝓞 E) hβ))
    have hcop : IsCoprime (p : 𝓞 E) ((2 : ℕ) : 𝓞 E) :=
      Nat.Coprime.cast ((Nat.Prime.coprime_iff_not_dvd hp).2 hp2)
    obtain ⟨a, b, hab⟩ := hcop
    rw [Ideal.eq_top_iff_one, ← hab]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left hpQ))
      (Ideal.mul_mem_left _ _ ?_)
    simpa using hm2
  rcases hQ.isPrime.mem_or_mem hprod with h | h
  · refine key _ h ?_
    rw [map_add, map_mul, map_one, map_natCast, HostModel.bar_rt]; ring
  · refine key _ h ?_
    rw [map_sub, map_mul, map_one, map_natCast, HostModel.bar_rt]; ring
end GlobalTheory
