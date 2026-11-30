-- Prove2me | solution 1 for GlobalTheory.LocDict.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:46:14.323884+00:00
-- url     : https://prove2.me/submissions/cb77f30a-e61f-430f-80ec-2f0108f09174

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self
import Theorems.hex_5d.hex_40.Thm_Formalism_UG_P_afsplit_one_apply
import Theorems.hex_80.hex_ce.Thm_Formalism_UG_P_afsplit_sub_apply
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LocDict
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace GlobalTheory.LocDict
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (d : 𝓞 F) (hd : d ≠ 0) :
    ∃ t : 𝓞 F, t ∉ v.asIdeal ∧ ∃ y ∈ intAd F,
      algebraMap (𝓞 F) 𝔸 t = algebraMap (𝓞 F) 𝔸 t * afsplitI v 1 + y * algebraMap (𝓞 F) 𝔸 d := by
  classical
  obtain ⟨k, hk0⟩ : ∃ k : ℕ, v.intValuation d = WithZero.exp (-(k : ℤ)) :=
    ⟨_, v.intValuation_if_neg hd⟩
  have hk : v.asIdeal ^ k ∣ Ideal.span {d} := by
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, hk0]
  have hk1 : ¬ v.asIdeal ^ (k + 1) ∣ Ideal.span {d} := by
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, hk0, WithZero.exp_le_exp]
    push_cast
    omega
  obtain ⟨J, hJ⟩ := hk
  have hJP : ¬ J ≤ v.asIdeal := by
    intro hle
    apply hk1
    rw [hJ, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hle)
  obtain ⟨t, htJ, htP⟩ := SetLike.not_le_iff_exists.1 hJP
  have hb : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → ∃ b ∈ v.asIdeal ^ k, b ∉ w.asIdeal := by
    intro w hw
    by_contra h
    push_neg at h
    have hle : v.asIdeal ≤ w.asIdeal := Ideal.IsPrime.le_of_pow_le (fun b hb' => h b hb')
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle).symm)
  have hval : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → w.intValuation t ≤ w.intValuation d := by
    intro w hw
    obtain ⟨b, hbk, hbw⟩ := hb w hw
    have hmem : t * b ∈ Ideal.span {d} := by
      rw [hJ, mul_comm t b]
      exact Ideal.mul_mem_mul hbk htJ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
    have h1 : w.intValuation b = 1 := HeightOneSpectrum.intValuation_eq_one_iff.2 hbw
    calc w.intValuation t = w.intValuation (t * b) := by rw [map_mul, h1, mul_one]
      _ = w.intValuation c * w.intValuation d := by rw [← hc, map_mul]
      _ ≤ 1 * w.intValuation d := by gcongr; exact w.intValuation_le_one c
      _ = w.intValuation d := one_mul _
  have hdF : algebraMap (𝓞 F) F d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hd
  refine ⟨t, htP, algebraMap F 𝔸 (algebraMap (𝓞 F) F t / algebraMap (𝓞 F) F d) * (1 - afsplitI v 1),
    ?_, ?_⟩
  · show ∀ w, _
    intro w
    rw [afsplit_mul_apply, afsplit_sub_apply, afsplit_one_apply]
    by_cases hw : w = v
    · subst hw
      rw [afsplitI_self, sub_self, mul_zero]
      exact zero_mem _
    · rw [afsplitI_ne v w hw, sub_zero, mul_one, HeightOneSpectrum.mem_adicCompletionIntegers]
      have hc : ∀ c : F, (algebraMap F 𝔸 c) w = algebraMap F (w.adicCompletion F) c := fun c => rfl
      rw [hc, levelaf_valued_algebraMap, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap,
        div_le_one₀ (zero_lt_iff.2 (w.intValuation_ne_zero d hd))]
      exact hval w hw
  · rw [IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸 t, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸 d]
    have hq : algebraMap F 𝔸 (algebraMap (𝓞 F) F t / algebraMap (𝓞 F) F d) *
        algebraMap F 𝔸 (algebraMap (𝓞 F) F d) = algebraMap F 𝔸 (algebraMap (𝓞 F) F t) := by
      rw [← map_mul, div_mul_cancel₀ _ hdF]
    linear_combination (-(1 - afsplitI v 1)) * hq
end GlobalTheory.LocDict
