-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Lines.principal_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:06.830804+00:00
-- url     : https://prove2.me/submissions/c4ed71b8-e216-490e-b31a-b0d7a0c4d0a9

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Theorems.hex_39.hex_38.Thm_GlobalTheory_CompanionTheory_Lines_ideal_eq_of_pow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lines
namespace GlobalTheory.CompanionTheory.Lines
theorem _root_.solution (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (h : ℕ) (hh : h ≠ 0) (c : 𝓞 K)
    (hc : I ^ h = Ideal.span {c}) (z : K') (hz : z ^ h = algebraMap K K' (c : K)) :
    ∃ y : 𝓞 K', y ≠ 0 ∧ y ∈ I.map (algebraMap (𝓞 K) (𝓞 K')) ∧
      |((Algebra.norm ℚ (y : K') : ℚ) : ℝ)| = (I.absNorm : ℝ) ^ Module.finrank K K' := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hc
    exact pow_ne_zero h hI hc
  have hcK : (c : K) ≠ 0 := fun h0 => hc0 (RingOfIntegers.ext h0)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hh] at hz
    exact hcK ((map_eq_zero _).mp hz.symm)
  have hint : IsIntegral ℤ z := by
    refine IsIntegral.of_pow (Nat.pos_of_ne_zero hh) ?_
    rw [hz]
    exact (c.2 : IsIntegral ℤ (c : K)).map (IsScalarTower.toAlgHom ℤ K K')
  let y : 𝓞 K' := ⟨z, hint⟩
  have hyz : (y : K') = z := rfl
  have hy0 : y ≠ 0 := fun h0 => hz0 (by rw [← hyz, h0]; rfl)
  have hyc : y ^ h = algebraMap (𝓞 K) (𝓞 K') c := by
    apply RingOfIntegers.ext
    exact (map_pow (algebraMap (𝓞 K') K') y h).trans hz
  have hspan : Ideal.span {y} ^ h = (I.map (algebraMap (𝓞 K) (𝓞 K'))) ^ h := by
    rw [Ideal.span_singleton_pow, hyc, ← Ideal.map_pow, hc, Ideal.map_span, Set.image_singleton]
  have heq : Ideal.span {y} = I.map (algebraMap (𝓞 K) (𝓞 K')) := by
    have hs0 : Ideal.span {y} ≠ ⊥ := by simpa using hy0
    refine ideal_eq_of_pow_eq hh hs0 ?_ hspan
    intro h0
    rw [h0, ← Ideal.zero_eq_bot, zero_pow hh] at hspan
    exact pow_ne_zero h hs0 hspan
  refine ⟨y, hy0, heq ▸ Ideal.mem_span_singleton_self y, ?_⟩
  have hnc : |((Algebra.norm ℚ (c : K) : ℚ) : ℝ)| = (I.absNorm : ℝ) ^ h := by
    have h1 : I.absNorm ^ h = (Algebra.norm ℤ c).natAbs := by
      rw [← map_pow, hc, Ideal.absNorm_span_singleton]
    rw [← Algebra.coe_norm_int]
    have h2 : ((I.absNorm : ℝ)) ^ h = ((Algebra.norm ℤ c).natAbs : ℝ) := by exact_mod_cast h1
    rw [h2, Nat.cast_natAbs]
    simp
  have hN : Algebra.norm ℚ (z ^ h) = (Algebra.norm ℚ (c : K)) ^ Module.finrank K K' := by
    rw [hz, ← Algebra.norm_norm (R := ℚ) (S := K) (A := K'), Algebra.norm_algebraMap, map_pow]
  have hpow : |((Algebra.norm ℚ z : ℚ) : ℝ)| ^ h
      = ((I.absNorm : ℝ) ^ Module.finrank K K') ^ h := by
    rw [← abs_pow, ← Rat.cast_pow, ← map_pow, hN, Rat.cast_pow, abs_pow, hnc, ← pow_mul, ← pow_mul,
      mul_comm]
  exact (pow_left_inj₀ (abs_nonneg _) (by positivity) hh).mp hpow
end GlobalTheory.CompanionTheory.Lines
