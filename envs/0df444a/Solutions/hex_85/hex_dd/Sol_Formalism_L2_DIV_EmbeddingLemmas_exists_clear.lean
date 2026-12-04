-- Prove2me | solution 1 for Formalism.L2.DIV.EmbeddingLemmas.exists_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:06.532461+00:00
-- url     : https://prove2.me/submissions/a0b54170-9401-4036-93bf-c9eb1aa5a901

import Definitions.hex_82.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_EmbExists
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
import Theorems.hex_a6.hex_e5.Thm_Formalism_L2_DIV_EmbeddingLemmas_mem_pow_iff
import Theorems.hex_76.hex_82.Thm_Formalism_DivisionValues_ReductionFirst_vw_int_nonneg
import Theorems.hex_03.hex_f9.Thm_Formalism_DivisionValues_ReductionFirst_vw_mul
import Theorems.hex_e4.hex_ac.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_int_nonneg
import Theorems.hex_6f.hex_5e.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_inv
import Theorems.hex_69.hex_b3.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_mul
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.DworkPowerSeriesWeights
open Formalism.L2.DIV.EmbeddingLemmas
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.DIV.EmbeddingLemmas
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (b : K) (hb : 0 ≤ vw w b) :
    ∃ c z : 𝓞 K, c ∉ w.asIdeal ∧ (c : K) * b = (z : K) := by
  by_cases hb0 : b = 0
  · refine ⟨1, 0, ?_, ?_⟩
    · exact fun h => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · rw [hb0, mul_zero, cZero]
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyK : (algebraMap (𝓞 K) K y) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hxK : (algebraMap (𝓞 K) K x) ≠ 0 := fun h => hb0 (by rw [h, zero_div])
  have hx0 : x ≠ 0 := fun h => hxK (by rw [h, map_zero])
  have hvy : 0 ≤ vw w (algebraMap (𝓞 K) K y) := ValuationRepresentative.vw_int_nonneg w y
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hvy
  rw [div_eq_mul_inv, ValuationRepresentative.vw_mul w _ _ hxK (inv_ne_zero hyK), ValuationRepresentative.vw_inv] at hb
  have hxm : x ∈ w.asIdeal ^ m := (mem_pow_iff w x hx0 m).2 (by
    change (m : ℤ) ≤ vw w (algebraMap (𝓞 K) K x)
    omega)
  have hym : y ∈ w.asIdeal ^ m := (mem_pow_iff w y hy0 m).2 (by
    change (m : ℤ) ≤ vw w (algebraMap (𝓞 K) K y)
    omega)
  have hym1 : y ∉ w.asIdeal ^ (m + 1) := fun h => by
    have h2 := (mem_pow_iff w y hy0 (m + 1)).1 h
    change ((m + 1 : ℕ) : ℤ) ≤ vw w (algebraMap (𝓞 K) K y) at h2
    push_cast at h2
    omega
  have hdvd : w.asIdeal ^ m ∣ Ideal.span {y} := by
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hym
  obtain ⟨J, hJ⟩ := hdvd
  have hJw : ¬ J ≤ w.asIdeal := fun h => by
    apply hym1
    have h1 : y ∈ w.asIdeal ^ m * J := by
      rw [← hJ]
      exact Ideal.mem_span_singleton_self y
    rw [pow_succ]
    exact Ideal.mul_mono_right h h1
  obtain ⟨c, hcJ, hcw⟩ := SetLike.not_le_iff_exists.1 hJw
  have hxc : x * c ∈ Ideal.span {y} := by
    rw [hJ]
    exact Ideal.mul_mem_mul hxm hcJ
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hxc
  refine ⟨c, z, hcw, ?_⟩
  have hz' : (algebraMap (𝓞 K) K z) * (algebraMap (𝓞 K) K y) =
      (algebraMap (𝓞 K) K x) * (algebraMap (𝓞 K) K c) := by
    rw [← map_mul, ← map_mul, hz]
  change (algebraMap (𝓞 K) K c) * _ = algebraMap (𝓞 K) K z
  field_simp
  linear_combination -hz'
end Formalism.L2.DIV.EmbeddingLemmas
