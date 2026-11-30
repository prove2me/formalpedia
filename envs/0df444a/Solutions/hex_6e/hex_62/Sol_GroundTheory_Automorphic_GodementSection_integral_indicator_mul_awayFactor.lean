-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.integral_indicator_mul_awayFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:23:06.5353+00:00
-- url     : https://prove2.me/submissions/b69477dc-a233-420b-916e-e128a09224f5

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_67.hex_f2.Thm_GroundTheory_Automorphic_GodementSection_mem_integers_iff_ord_nonneg
import Theorems.hex_8f.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_indicator_mul_awayFactor_eq
import Theorems.hex_28.hex_ba.Thm_GroundTheory_Automorphic_GodementSection_hasSum_awayOrderTerm
import Theorems.hex_02.hex_95.Thm_GroundTheory_Automorphic_GodementSection_finMod_eq
import Theorems.hex_85.hex_ec.Thm_GroundTheory_Automorphic_GodementSection_finMod_pos
import Theorems.hex_6f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_hasSum_integral_finiteIdeleMeasure_of_invariant
import Theorems.hex_be.hex_bd.Thm_GroundTheory_Automorphic_GodementSection_integrable_norm_finIntegrand
import Theorems.hex_20.hex_b1.Thm_GroundTheory_Automorphic_GodementSection_integralInd2_mem
import Theorems.hex_1b.hex_0d.Thm_GroundTheory_Automorphic_GodementSection_integralInd2_vecMul
import Theorems.hex_0f.hex_bb.Thm_GroundTheory_Automorphic_GodementSection_integralInd_apply
import Theorems.hex_51.hex_38.Thm_GroundTheory_Global_HeckeCharacter_exists_ordFinsupp_eq
import Theorems.hex_b5.hex_6d.Thm_GroundTheory_Global_HeckeCharacter_finiteModule_ofFinite_eq
import Theorems.hex_8f.hex_3b.Thm_GroundTheory_Global_HeckeCharacter_idealOfExponents_ne_bot
import Theorems.hex_42.hex_14.Thm_GroundTheory_Global_HeckeCharacter_norm_coeff_le
import Theorems.hex_7b.hex_84.Thm_GroundTheory_Global_continuous_of_forall_mul_eq
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles
import Theorems.hex_91.hex_52.Thm_GroundTheory_Global_ordFinsupp_ofFinite_mul
import Theorems.hex_1a.hex_2f.Thm_GroundTheory_Global_ordFinsupp_ofFinite_out_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (μ : HeckeCharacter K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : ∀ v, v.asIdeal ∣ μ.conductor → v ∈ S) {z : ℂ}
    (hz : 1 < z.re) :
    Integrable (fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦
      (if ∀ v ∈ S, finiteComponent v b ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
        then (1 : ℂ) else 0) * awayFactor μ S z b) (finiteIdeleMeasure K) ∧
    ∫ b, (if ∀ v ∈ S, finiteComponent v b ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
        then (1 : ℂ) else 0) * awayFactor μ S z b ∂finiteIdeleMeasure K =
      partialLFunction μ S z := by
  set H : (FiniteAdeleRing (𝓞 K) K)ˣ → ℂ := fun b ↦
    (if ∀ v ∈ S, finiteComponent v b ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
      then (1 : ℂ) else 0) * awayFactor μ S z b with hH
  have hHT : ∀ b, H b = awayOrderTerm μ S z (ordFinsupp K (ofFinite b)) := fun b ↦
    indicator_mul_awayFactor_eq μ S hS z b
  have hinv : ∀ x, ∀ w ∈ finiteIntegralUnits K, H (x * w) = H x := fun x w hw ↦ by
    rw [hHT, hHT, ordFinsupp_ofFinite_mul x hw]
  have hcont : Continuous H := continuous_of_forall_mul_eq (isOpen_finiteIntegralUnits K) hinv
  have hint : Integrable H (finiteIdeleMeasure K) := by
    have hn := integrable_norm_finIntegrand (integralInd2_mem (K := K)) 1 hz
    refine hn.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun b ↦ ?_)
    rw [hHT, awayOrderTerm]
    split_ifs with hT
    · obtain ⟨hpos, -⟩ := hT
      have hb : (b : FiniteAdeleRing (𝓞 K) K) ∈ integralFiniteAdeles (𝓞 K) K :=
        mem_integralFiniteAdeles.2 fun v ↦ (mem_integers_iff_ord_nonneg b v).2 (hpos v)
      have h1 : integralInd2 K (![0, (b : FiniteAdeleRing (𝓞 K) K)] ᵥ*
          ((1 : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) : Matrix (Fin 2) (Fin 2) _)) = 1 := by
        rw [integralInd2_vecMul (one_mem _), integralInd_apply, if_pos hb]
      rw [h1, norm_one, one_mul, finMod_eq, HeckeCharacter.finiteModule_ofFinite_eq hpos, norm_mul]
      have hN : (0 : ℝ) < Ideal.absNorm (idealOfExponents (ordFinsupp K (ofFinite b))) := by
        have := HeckeCharacter.idealOfExponents_ne_bot (K := K) hpos
        exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ this (Ideal.absNorm_eq_zero_iff.1 h))
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hN), Complex.neg_re,
        Real.inv_rpow hN.le, ← Real.rpow_neg hN.le]
      calc ‖μ.coeff _‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (μ.norm_coeff_le _) (by positivity)
        _ = _ := one_mul _
    · rw [norm_zero]
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (finMod_pos b).le _)
  refine ⟨hint, ?_⟩
  have hsum := hasSum_integral_finiteIdeleMeasure_of_invariant hint hinv
  have hL : HasSum (fun c : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ finiteIntegralUnits K ↦ H c.out)
      (partialLFunction μ S z) := by
    simp_rw [hHT]
    have h := hasSum_awayOrderTerm μ S hz
    rw [← ordFinsupp_ofFinite_out_injective.hasSum_iff] at h
    · exact h
    · intro n hn
      obtain ⟨b, hb⟩ := HeckeCharacter.exists_ordFinsupp_eq n
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (finiteIntegralUnits K) b
      refine absurd ⟨(b : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ finiteIntegralUnits K), ?_⟩ hn
      change ordFinsupp K (ofFinite (QuotientGroup.mk b : _ ⧸ finiteIntegralUnits K).out) = n
      rw [hw, ordFinsupp_ofFinite_mul b w.2, hb]
  exact hsum.unique hL
end GroundTheory.Automorphic.GodementSection
