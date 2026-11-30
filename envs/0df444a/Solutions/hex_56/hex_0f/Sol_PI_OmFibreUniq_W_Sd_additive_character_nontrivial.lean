-- Prove2me | solution 1 for PI.OmFibreUniq.W.Sd.additive_character_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:14:13.612052+00:00
-- url     : https://prove2.me/submissions/b878af54-7c4d-426a-ae6a-d0d78b806931

import Mathlib
import Definitions.hex_f1.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SmulMemHermR
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_2e.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_AdditiveCharacterNontrivial
import Theorems.hex_9e.hex_1d.Thm_PI_OmFibreUniq_W_Sd_eq_one_of_pow_near
import Theorems.hex_30.hex_64.Thm_PI_OmFibreUniq_W_Sd_exists_pi
import Theorems.hex_15.hex_af.Thm_PI_OmFibreUniq_W_Sd_sum_re_eq_trace
import Theorems.hex_f5.hex_b5.Thm_PI_OmFibreUniq_W_Sd_af_add_apply
import Theorems.hex_50.hex_47.Thm_PI_OmFibreUniq_W_Sd_af_sub_apply
import Theorems.hex_57.hex_41.Thm_PI_OmFibreUniq_W_Sd_af_mul_apply
import Theorems.hex_8c.hex_0e.Thm_PI_OmFibreUniq_W_Sd_af_natCast_apply
import Theorems.hex_20.hex_56.Thm_PI_OmFibreUniq_W_Sd_singleV_apply
import Theorems.hex_0e.hex_5a.Thm_PI_OmFibreUniq_W_Sd_af_algebraMap_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology
open scoped TensorProduct
namespace PI.OmFibreUniq.W.Sd
theorem _root_.solution : PsiNT := by
  intro F _ _ ψ v hψ hstd hTR
  classical
  by_contra hcon
  push_neg at hcon

  let U : Set (Af F) := {y | ‖ψ (pairA F 0 y) - 1‖ < 1}
  have hc : Continuous (fun y : Af F => ψ (pairA F 0 y)) :=
    hψ.1.comp (continuous_const.prodMk continuous_id)
  have hU : U ∈ 𝓝 (0 : Af F) := by
    refine IsOpen.mem_nhds (isOpen_lt (continuous_norm.comp (hc.sub continuous_const))
      continuous_const) ?_
    show ‖ψ (pairA F 0 0) - 1‖ < 1
    have : pairA F 0 (0 : Af F) = 0 := rfl
    rw [this, AddChar.map_zero_eq_one]; simp
  obtain ⟨N, hN1, hNU⟩ := Formalism.L2.SG.Pf.top_nhds_basis F U hU
  have hA : ∀ u ∈ Formalism.UG.intAd F, ψ (pairA F 0 ((N : Af F) * u)) = 1 := by
    intro u hu
    apply eq_one_of_pow_near _ (hψ.2.1 _)
    intro k
    have hku : (k : Af F) * u ∈ Formalism.UG.intAd F := Subring.mul_mem _ (natCast_mem (Formalism.UG.intAd F) k) hu
    have h1 := hNU _ hku
    have e : ψ (pairA F 0 ((N : Af F) * ((k : Af F) * u))) =
        ψ (pairA F 0 ((N : Af F) * u)) ^ k := by
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      refine Prod.ext ?_ ?_
      · change (0 : Ainf F) = k • (0 : Ainf F)
        rw [smul_zero]
      · change (N : Af F) * ((k : Af F) * u) = k • ((N : Af F) * u)
        rw [nsmul_eq_mul]
        ring
    rw [← e]; exact h1

  obtain ⟨π, hπv, hπ0, hπw⟩ := exists_pi F v
  set p : F := algebraMap (𝓞 F) F π with hp
  have hp0 : p ≠ 0 := by
    rw [hp]; exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hπ0
  have hint : ∀ (c : 𝓞 F) (j : ℕ) (w : HeightOneSpectrum (𝓞 F)), w ≠ v →
      w.valuation F (algebraMap (𝓞 F) F c * p⁻¹ ^ j) ≤ 1 := by
    intro c j w hw
    simp only [hp, map_mul, map_pow, map_inv₀, HeightOneSpectrum.valuation_of_algebraMap]
    rw [HeightOneSpectrum.intValuation_eq_one_iff.2 (hπw w hw), inv_one, one_pow, mul_one]
    exact w.intValuation_le_one c

  have htr : ∀ (j : ℕ) (c : 𝓞 F), ∃ m : ℤ,
      Algebra.trace ℚ F ((N : F) * p⁻¹ ^ j * algebraMap (𝓞 F) F c) = m := by
    intro j c
    set r : F := algebraMap (𝓞 F) F c * p⁻¹ ^ j with hr
    set t : F := (N : F) * r with ht
    let u : Af F := algebraMap F (Af F) r - singleV F v (algebraMap F (Fv F v) r)
    have hu : u ∈ Formalism.UG.intAd F := by
      intro w
      by_cases hw : w = v
      · subst hw
        show (algebraMap F (Af F) r - singleV F w (algebraMap F (Fv F w) r)) w ∈ _
        rw [af_sub_apply, singleV_apply, Pi.single_eq_same, af_algebraMap_apply, sub_self]
        exact zero_mem _
      · show (algebraMap F (Af F) r - singleV F v (algebraMap F (Fv F v) r)) w ∈ _
        rw [af_sub_apply, singleV_apply, Pi.single_eq_of_ne hw, af_algebraMap_apply, sub_zero,
          HeightOneSpectrum.mem_adicCompletionIntegers]
        have := hint c j w hw
        rw [← hr] at this
        have e : Valued.v (algebraMap F (Fv F w) r) = w.valuation F r :=
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) r
        rw [e]; exact this
    have hdec : algebraMap F (Af F) t =
        singleV F v (algebraMap F (Fv F v) t) + (N : Af F) * u := by
      apply FiniteAdeleRing.ext
      intro w
      rw [af_add_apply, af_mul_apply, af_natCast_apply, singleV_apply, af_sub_apply, singleV_apply,
        af_algebraMap_apply, af_algebraMap_apply]
      by_cases hw : w = v
      · subst hw
        rw [Pi.single_eq_same, Pi.single_eq_same, sub_self, mul_zero, add_zero]
      · rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw, zero_add, sub_zero, ht, map_mul,
          map_natCast]
    have h1 : ψ (algebraMap F (AF F) t) = 1 := hψ.2.2.1 t
    have h2 : algebraMap F (AF F) t = pairA F (algebraMap F (Ainf F) t) 0 +
        pairA F 0 (singleV F v (algebraMap F (Fv F v) t)) + pairA F 0 ((N : Af F) * u) := by
      show ((algebraMap F (Ainf F) t, algebraMap F (Af F) t) : AF F) = _
      rw [hdec]
      simp only [pairA]
      refine Prod.ext ?_ ?_
      · show algebraMap F (Ainf F) t = algebraMap F (Ainf F) t + 0 + 0
        simp
      · show singleV F v (algebraMap F (Fv F v) t) + (N : Af F) * u =
          0 + singleV F v (algebraMap F (Fv F v) t) + (N : Af F) * u
        simp
    rw [h2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at h1
    have h3 : ψ (pairA F 0 (singleV F v (algebraMap F (Fv F v) t))) = 1 := hcon _
    rw [h3, hA u hu, mul_one, mul_one] at h1
    have h4 := hstd (algebraMap F (Ainf F) t)
    rw [show psiInf F ψ (algebraMap F (Ainf F) t) = ψ (pairA F (algebraMap F (Ainf F) t) 0) from rfl,
      h1, sum_re_eq_trace] at h4
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4.symm
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h5 : (((Algebra.trace ℚ F t : ℚ) : ℝ) : ℂ) = (n : ℂ) :=
      mul_left_cancel₀ hpi (by rw [hn]; ring)
    have ht' : (N : F) * p⁻¹ ^ j * algebraMap (𝓞 F) F c = t := by rw [ht, hr]; ring
    rw [ht']
    exact_mod_cast h5

  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral ℤ ℚ F
  have hD : Algebra.discr ℚ b ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b
  have hmem : ∀ j : ℕ, ((N : F) * p⁻¹ ^ j) ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) := by
    intro j
    rw [Submodule.mem_traceDual]
    intro a ha
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
    obtain ⟨m, hm⟩ := htr j c
    rw [Algebra.traceForm_apply, hm]
    exact ⟨m, by simp⟩
  have hβ : v.valuation F p < 1 := by
    rw [hp, HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.intValuation_lt_one_iff_mem π).2 hπv
  have hN0 : (N : F) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hγ : v.valuation F ((Algebra.discr ℚ b : F) * N) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (by exact_mod_cast hD) hN0
  obtain ⟨j, hj⟩ := exists_pow_lt₀ hβ (Units.mk0 _ hγ)
  have hI : IsIntegral ℤ (Algebra.discr ℚ b • (1 : F) * ((N : F) * p⁻¹ ^ j)) :=
    isIntegral_discr_mul_of_mem_traceDual (1 : Submodule (𝓞 F) F) hb
      (Submodule.mem_one.2 ⟨1, map_one _⟩) (hmem j)
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 hI
  have hle : v.valuation F (Algebra.discr ℚ b • (1 : F) * ((N : F) * p⁻¹ ^ j)) ≤ 1 := by
    rw [← hy]; exact v.valuation_le_one y
  have hprod : Algebra.discr ℚ b • (1 : F) * ((N : F) * p⁻¹ ^ j) * p ^ j =
      (Algebra.discr ℚ b : F) * N := by
    rw [Algebra.smul_def, mul_one, mul_assoc, mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero j hp0), mul_one]
    rfl
  have hge : v.valuation F ((Algebra.discr ℚ b : F) * N) ≤ (v.valuation F p) ^ j := by
    rw [← hprod, map_mul, map_pow]
    exact mul_le_of_le_one_left' hle
  exact absurd hj (not_lt.2 hge)
end PI.OmFibreUniq.W.Sd
