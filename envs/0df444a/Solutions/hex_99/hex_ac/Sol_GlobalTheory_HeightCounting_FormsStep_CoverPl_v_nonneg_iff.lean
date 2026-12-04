-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FormsStep.CoverPl.v_nonneg_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:29.498058+00:00
-- url     : https://prove2.me/submissions/c4566d51-a238-4286-9042-c8dd017dc2af

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlace
import Theorems.hex_13.hex_ac.Thm_GlobalTheory_HeightCounting_FormsStep_CoverPl_emb_int_mem
import Theorems.hex_d1.hex_43.Thm_GlobalTheory_HeightCounting_FormsStep_CoverPl_exists_frac_compl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep GlobalTheory.HeightCounting.FormsStep.CoverPl
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.HeightCounting.FormsStep.CoverPl
theorem _root_.solution (v : AddValuation K (WithTop ℤ)) (q : Ideal (𝓞 K)) [q.IsPrime] (hq0 : q ≠ ⊥)
    (hq : ∀ a : 𝓞 K, a ∈ q ↔ 0 < v (a : K)) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (e : K →+* FractionRing O)
    (he : ∀ a : 𝓞 K, a ∈ q ↔ ∃ y ∈ IsLocalRing.maximalIdeal O, algebraMap O (FractionRing O) y = e (a : K)) (x : K) :
    0 ≤ v x ↔ e x ∈ (algebraMap O (FractionRing O)).range := by
  have hφ : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O (FractionRing O)
  have hout : ∀ a : 𝓞 K, a ∉ q → v (a : K) = 0 ∧ ∃ u : O, IsUnit u ∧ algebraMap O (FractionRing O) u = e (a : K) := by
    intro a ha
    refine ⟨le_antisymm (not_lt.mp (fun h => ha ((hq a).mpr h))) (v_nonneg_int v a), ?_⟩
    obtain ⟨u, hu⟩ := emb_int_mem e a
    exact ⟨u, IsLocalRing.notMem_maximalIdeal.mp (fun hm => ha ((he a).mpr ⟨u, hm, hu⟩)), hu⟩
  obtain ⟨a, s, hs, h⟩ := exists_frac_compl q hq0 x
  obtain ⟨hvs, us, hus, hes⟩ := hout s hs
  rcases h with h | h
  · obtain ⟨ua, hua⟩ := emb_int_mem e a
    have h1 : 0 ≤ v x := by
      have h' := congrArg v h
      rw [v.map_mul] at h'
      change v x + v (s : K) = v (a : K) at h'
      rw [hvs, add_zero] at h'
      rw [h']
      exact v_nonneg_int v a
    have h2 : e x ∈ (algebraMap O (FractionRing O)).range := by
      refine ⟨ua * ↑hus.unit⁻¹, ?_⟩
      have h' := congrArg e h
      rw [map_mul] at h'
      change e x * e (s : K) = e (a : K) at h'
      rw [← hes, ← hua] at h'
      rw [map_mul, ← h', mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
    exact ⟨fun _ => h2, fun _ => h1⟩
  · by_cases ha : a ∈ q
    · have hva := (hq a).mp ha
      obtain ⟨ua, hum, hua⟩ := (he a).mp ha
      have h1 : ¬ 0 ≤ v x := by
        intro hx
        have h' := congrArg v h
        rw [v.map_mul] at h'
        change v x + v (a : K) = v (s : K) at h'
        rw [hvs] at h'
        have h3 : 0 < v x + v (a : K) := lt_of_lt_of_le hva (le_add_of_nonneg_left hx)
        rw [h'] at h3
        exact lt_irrefl _ h3
      have h2 : e x ∉ (algebraMap O (FractionRing O)).range := by
        rintro ⟨y, hy⟩
        have h' := congrArg e h
        rw [map_mul] at h'
        change e x * e (a : K) = e (s : K) at h'
        rw [← hy, ← hua, ← hes, ← map_mul] at h'
        have h4 := hφ h'
        apply IsLocalRing.notMem_maximalIdeal.mpr hus
        rw [← h4]
        exact Ideal.mul_mem_left _ y hum
      exact ⟨fun hx => absurd hx h1, fun hx => absurd hx h2⟩
    · obtain ⟨hva, ua, hua', hua⟩ := hout a ha
      have h1 : 0 ≤ v x := by
        have h' := congrArg v h
        rw [v.map_mul] at h'
        change v x + v (a : K) = v (s : K) at h'
        rw [hvs, hva, add_zero] at h'
        rw [h']
      have h2 : e x ∈ (algebraMap O (FractionRing O)).range := by
        refine ⟨us * ↑hua'.unit⁻¹, ?_⟩
        have h' := congrArg e h
        rw [map_mul] at h'
        change e x * e (a : K) = e (s : K) at h'
        rw [← hes, ← hua] at h'
        rw [map_mul, ← h', mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
      exact ⟨fun _ => h2, fun _ => h1⟩
end GlobalTheory.HeightCounting.FormsStep.CoverPl
