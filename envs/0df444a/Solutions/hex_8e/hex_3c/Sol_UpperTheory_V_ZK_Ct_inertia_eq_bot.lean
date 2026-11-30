-- Prove2me | solution 1 for UpperTheory.V.ZK.Ct.inertia_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:41:24.141647+00:00
-- url     : https://prove2.me/submissions/beea66c8-fa4d-4d0d-9d46-98a98188c1d4

import Definitions.hex_1e.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_TorsionExponentBound
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_TwoLe
import Definitions.hex_a0.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_PowEqOneOfDvd
import Theorems.hex_0a.hex_a7.Thm_UpperTheory_V_ZK_Ct_pow_act
import Theorems.hex_d0.hex_1a.Thm_UpperTheory_V_ZK_Ct_pow_eq_one_of_dvd
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.ZK UpperTheory.V.ZK.Ct
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] {l c ν : ℕ} {ζ : (𝓞 F)ˣ}
  {γ : F ≃ₐ[L] F}
namespace UpperTheory.V.ZK.Ct
theorem _root_.solution (hl : l.Prime) (h : Lay l c ν ζ γ) (P : HeightOneSpectrum (𝓞 F))
    (hP : (l : 𝓞 F) ∉ P.asIdeal) : P.asIdeal.inertia (F ≃ₐ[L] F) = ⊥ := by
  have hG := h.gal
  have : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  haveI : NeZero (l ^ ν) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hPp : P.asIdeal.IsPrime := P.isPrime
  have hPne : P.asIdeal ≠ ⊥ := P.ne_bot
  haveI : NeZero P.asIdeal := ⟨hPne⟩
  have hz : IsPrimitiveRoot (ζ : 𝓞 F) (l ^ ν) := IsPrimitiveRoot.coe_units_iff.mpr h.prim
  have hn1 : Ideal.absNorm P.asIdeal ≠ 1 := fun e => hPp.ne_top (Ideal.absNorm_eq_one_iff.mp e)
  have hcop : (Ideal.absNorm P.asIdeal).Coprime (l ^ ν) := by
    apply Nat.Coprime.pow_right
    have hq := Nat.absNorm_under_prime P.asIdeal
    rw [Ideal.absNorm_eq_pow_inertiaDeg' P.asIdeal hq]
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_primes hq hl]
    intro e
    apply hP
    have := Int.absNorm_under_mem P.asIdeal
    rw [e] at this
    exact_mod_cast this
  have hzq := hz.idealQuotient_mk hn1 hcop
  rw [eq_bot_iff]
  intro σ hσ
  obtain ⟨j, rfl⟩ := (mem_powers_iff_mem_zpowers.mpr (h.gen σ))
  rw [Subgroup.mem_bot]
  apply UpperTheory.V.ZK.Ct.pow_eq_one_of_dvd hl h j
  have hm := AddSubgroup.mem_inertia.mp hσ (ζ : 𝓞 F)
  have hact : (γ ^ j) • (ζ : 𝓞 F) = (ζ : 𝓞 F) ^ (1 + l ^ c) ^ j := by
    apply RingOfIntegers.coe_injective
    exact UpperTheory.V.ZK.Ct.pow_act h j
  rw [hact] at hm
  have hq : Ideal.Quotient.mk P.asIdeal (ζ : 𝓞 F) ^ (1 + l ^ c) ^ j =
      Ideal.Quotient.mk P.asIdeal (ζ : 𝓞 F) := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  have hpos : 1 ≤ (1 + l ^ c) ^ j := Nat.one_le_pow _ _ (by positivity)
  have hne : Ideal.Quotient.mk P.asIdeal (ζ : 𝓞 F) ≠ 0 := hzq.ne_zero (pow_ne_zero _ hl.ne_zero)
  apply hzq.dvd_of_pow_eq_one
  rw [← Nat.sub_add_cancel hpos, pow_succ] at hq
  exact mul_left_cancel₀ hne (by rw [mul_one]; exact (mul_comm _ _).trans hq)
end UpperTheory.V.ZK.Ct
