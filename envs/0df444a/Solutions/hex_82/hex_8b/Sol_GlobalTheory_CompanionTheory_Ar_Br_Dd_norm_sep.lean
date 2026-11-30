-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.norm_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:31:11.798181+00:00
-- url     : https://prove2.me/submissions/e0582e2d-c469-434c-8bfb-7faa50b7329c

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
import Theorems.hex_b8.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_norm_absNorm_place
import Theorems.hex_6f.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_norm_absNorm_coprime
import Theorems.hex_60.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_norm_intCast_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
theorem _root_.solution (la : HeightOneSpectrum (𝓞 K)) (hp : ((p : ℕ) : 𝓞 K) ∈ la.asIdeal) (y : 𝓞 K)
    (hy1 : la.intValuation y = WithZero.exp (-1 : ℤ))
    (hy2 : ∀ q : HeightOneSpectrum (𝓞 K), ((p : ℕ) : 𝓞 K) ∈ q.asIdeal → q ≠ la → y ∉ q.asIdeal) :
    ‖((Algebra.norm ℚ (algebraMap (𝓞 K) K y) : ℚ) : ℂ_[p])‖ = ((Ideal.absNorm la.asIdeal : ℕ) : ℝ)⁻¹ := by
  have hyl : y ∈ la.asIdeal := by
    rw [← la.intValuation_lt_one_iff_mem, hy1, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hyl2 : y ∉ la.asIdeal ^ 2 := by
    rw [← la.intValuation_le_pow_iff_mem, hy1, WithZero.exp_le_exp]; norm_num
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 hyl
  have hy0 : y ≠ 0 := by rintro rfl; exact hyl2 (Ideal.zero_mem _)
  have hsp : Ideal.absNorm (Ideal.span {y}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hy0
  have hJ0 : Ideal.absNorm J ≠ 0 := by
    rw [hJ, map_mul] at hsp; exact right_ne_zero_of_mul hsp
  have hcop : (1 : 𝓞 K) ∈ J ⊔ Ideal.span {((p : ℕ) : 𝓞 K)} := by
    by_contra hn
    have hne : J ⊔ Ideal.span {((p : ℕ) : 𝓞 K)} ≠ ⊤ := fun h => hn (h ▸ Submodule.mem_top)
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hpM : ((p : ℕ) : 𝓞 K) ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hJM : J ≤ M := le_sup_left.trans hle
    let q : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, fun h => by
      rw [h, Ideal.mem_bot] at hpM; exact p.2.ne_zero (by exact_mod_cast hpM)⟩
    have hyM : y ∈ la.asIdeal * J := by rw [← hJ]; exact Ideal.mem_span_singleton_self y
    by_cases hq : q = la
    · apply hyl2
      rw [pow_two]
      exact Ideal.mul_mono_right (show J ≤ la.asIdeal from hq ▸ hJM) hyM
    · exact hy2 q hpM hq (hJM ((Ideal.mul_le_inf.trans inf_le_right) hyM))
  obtain ⟨j, hj, t, ht, e⟩ := Submodule.mem_sup.1 hcop
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 ht
  have hN : (Algebra.norm ℚ (algebraMap (𝓞 K) K y) : ℚ) = ((Algebra.norm ℤ y : ℤ) : ℚ) :=
    (Algebra.coe_norm_int y).symm
  rw [hN, Rat.cast_intCast, norm_intCast_eq, ← Ideal.absNorm_span_singleton, hJ, map_mul, Nat.cast_mul,
    norm_mul, norm_absNorm_place la hp, norm_absNorm_coprime J hJ0 hj e, mul_one]
end GlobalTheory.CompanionTheory.Ar.Br.Dd
