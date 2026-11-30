-- Prove2me | solution 1 for PI.LocHaarRRW.key_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:06:38.381883+00:00
-- url     : https://prove2.me/submissions/6086f631-acf9-46a5-8762-6c12ebb39a07

import Mathlib
import Definitions.hex_3c.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalHaarSubgroup_ExistsHaarOfSubgroup
import Definitions.hex_40.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalHaarSubgroup_IntegralMemNhdsAndSubsetCompactOfFinrankTwo
import Theorems.hex_7e.hex_1c.Thm_PI_LocHaarRRW_integral_V_of_memO
import Theorems.hex_47.hex_aa.Thm_PI_LocHaarRRW_memO_of_integral_V


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Topology Polynomial
open PI PI.LocHaarRRW
variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CharZero K] [CommRing V] [Algebra K V]
namespace PI.LocHaarRRW
theorem _root_.solution [Nontrivial V] [Module.Finite K V] {θ : V} {d : K}
    (hθr : θ ∉ (algebraMap K V).range) (hθ : θ * θ = algebraMap K V d) (hdO : d ∈ 𝒪[K])
    {a b : K} (hx : IsIntegral 𝒪[K] (algebraMap K V a + algebraMap K V b * θ)) :
    2 * a ∈ 𝒪[K] ∧ 2 * b * d ∈ 𝒪[K] := by
  obtain ⟨hxi, hx'⟩ : IsIntegral 𝒪[K] (algebraMap K V a + algebraMap K V b * θ) ∧
      IsIntegral 𝒪[K] (algebraMap K V a - algebraMap K V b * θ) := by
    refine ⟨hx, ?_⟩
    by_cases hb : b = 0
    · subst hb
      simpa using hx
    · obtain ⟨p, hpm, hp⟩ := hx
      have hqm : ((X - C a) ^ 2 - C (b ^ 2 * d) : K[X]).Monic := by monicity!
      have hqd : ((X - C a) ^ 2 - C (b ^ 2 * d) : K[X]).natDegree = 2 := by compute_degree!
      have hQx : ∀ y : V, (y - algebraMap K V a) ^ 2 = algebraMap K V (b ^ 2 * d) →
          aeval y ((X - C a) ^ 2 - C (b ^ 2 * d) : K[X]) = 0 := by
        intro y hy
        simp only [map_sub, map_pow, aeval_X, aeval_C, hy, sub_self]
      generalize ((X - C a) ^ 2 - C (b ^ 2 * d) : K[X]) = Q at hqm hqd hQx
      have e : ∀ y : V, aeval y (p.map (algebraMap 𝒪[K] K)) = eval₂ (algebraMap 𝒪[K] V) y p :=
        fun y => by rw [aeval_map_algebraMap, aeval_def]
      generalize p.map (algebraMap 𝒪[K] K) = P at e
      have key : ∀ y : V, aeval y Q = 0 → aeval y P = aeval y (P %ₘ Q) := by
        intro y hy
        conv_lhs => rw [← modByMonic_add_div P Q]
        simp [hy]
      have hQ1 : Q ≠ 1 := by
        rintro rfl
        simp at hqd
      have hrd : (P %ₘ Q).natDegree ≤ 1 := by
        have := natDegree_modByMonic_lt P hqm hQ1
        omega
      generalize P %ₘ Q = r at key hrd
      have hr := eq_X_add_C_of_natDegree_le_one hrd
      have hx1 : (algebraMap K V a + algebraMap K V b * θ - algebraMap K V a) ^ 2 =
          algebraMap K V (b ^ 2 * d) := by
        rw [map_mul, map_pow, ← hθ]; ring
      have hx2 : (algebraMap K V a - algebraMap K V b * θ - algebraMap K V a) ^ 2 =
          algebraMap K V (b ^ 2 * d) := by
        rw [map_mul, map_pow, ← hθ]; ring
      have hrx : aeval (algebraMap K V a + algebraMap K V b * θ) r = 0 := by
        rw [← key _ (hQx _ hx1), e]
        exact hp
      rw [hr] at hrx
      simp only [map_add, map_mul, aeval_X, aeval_C] at hrx
      have hw : r.coeff 1 = 0 := by
        by_contra hw
        apply hθr
        have hwb : r.coeff 1 * b ≠ 0 := mul_ne_zero hw hb
        have hinv : algebraMap K V (r.coeff 1 * b)⁻¹ *
            (algebraMap K V (r.coeff 1) * algebraMap K V b) = 1 := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ hwb, map_one]
        refine ⟨-(r.coeff 1 * a + r.coeff 0) * (r.coeff 1 * b)⁻¹, ?_⟩
        rw [map_mul, map_neg, map_add, map_mul]
        linear_combination (-(algebraMap K V (r.coeff 1 * b)⁻¹)) * hrx + θ * hinv
      have hu : r.coeff 0 = 0 := by
        rw [hw] at hrx
        apply (algebraMap K V).injective
        simpa using hrx
      refine ⟨p, hpm, ?_⟩
      rw [← e, key _ (hQx _ hx2), hr, hw, hu]
      simp
  have hθi : IsIntegral 𝒪[K] θ := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [pow_two, hθ]
    exact integral_V_of_memO hdO
  have hA : algebraMap K V (2 * a) = (algebraMap K V a + algebraMap K V b * θ) +
      (algebraMap K V a - algebraMap K V b * θ) := by
    rw [map_mul, map_ofNat]; ring
  have hB : algebraMap K V (2 * b * d) = (algebraMap K V a + algebraMap K V b * θ) * θ +
      (algebraMap K V a - algebraMap K V b * θ) * (-θ) := by
    rw [map_mul, map_mul, map_ofNat]
    linear_combination (-2 * algebraMap K V b) * hθ
  refine ⟨memO_of_integral_V (V := V) ?_, memO_of_integral_V (V := V) ?_⟩
  · rw [hA]; exact hxi.add hx'
  · rw [hB]; exact (hxi.mul hθi).add (hx'.mul hθi.neg)
end PI.LocHaarRRW
