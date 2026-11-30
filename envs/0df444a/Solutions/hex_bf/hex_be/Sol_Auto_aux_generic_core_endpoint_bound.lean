-- Prove2me | solution 1 for Auto.aux_generic_core_endpoint_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:18:58.084287+00:00
-- url     : https://prove2.me/submissions/d8159c5a-5377-49b5-a8c1-81432692b12c

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_f4.hex_1f.Thm_Auto_RawStability_aux_endpointLpCMLM_congr_ae
public import Theorems.hex_d7.hex_ba.Thm_Auto_aux_enorm_sq_le_of_norm_sq_le
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {n J : ℕ} (p q : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)] [∀ i, Fact (1 ≤ q i)]
    (hp_top : ∀ i, p i ≠ ∞) (hq_top : ∀ i, q i ≠ ∞)
    (hpsum : ∑ i, (p i)⁻¹ = (2 : ENNReal)⁻¹)
    (hqsum : ∑ i, (q i)⁻¹ = (2 : ENNReal)⁻¹)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ k, 0 < t k)
    (K : ℝ) (hK : 0 ≤ K)
    (g : Fin n → SimpleFunc (rteRealVector n) ℂ)
    (hg : ∀ i, Integrable (g i : rteRealVector n → ℂ) volume)
    (hsharp : ∀ r : (i : Fin n) → Lp ℂ (q i) (volume : Measure (rteRealVector n)),
      ‖RawStability.aux_endpointLpCMLM q hq_top hqsum t htpos r‖ ^ 2 ≤
        K * ∏ i, ‖r i‖ ^ 2) :
    ‖RawStability.aux_endpointLpCMLM p hp_top hpsum t htpos
        (fun i ↦ ((SimpleFunc.memLp_iff_integrable
          (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p i))) (hp_top i)).mpr
            (hg i)).toLp (g i))‖ₑ ^ 2 ≤
      ENNReal.ofReal K * ∏ i, eLpNorm (g i : rteRealVector n → ℂ) (q i) volume ^ 2 := by
  let gp : (i : Fin n) → Lp ℂ (p i) (volume : Measure (rteRealVector n)) := fun i ↦
    ((SimpleFunc.memLp_iff_integrable
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p i))) (hp_top i)).mpr
        (hg i)).toLp (g i)
  let gq : (i : Fin n) → Lp ℂ (q i) (volume : Measure (rteRealVector n)) := fun i ↦
    ((SimpleFunc.memLp_iff_integrable
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q i))) (hq_top i)).mpr
        (hg i)).toLp (g i)
  have hgp (i : Fin n) : MemLp (g i : rteRealVector n → ℂ) (p i) volume := by
    exact (SimpleFunc.memLp_iff_integrable
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p i))) (hp_top i)).mpr (hg i)
  have hgq (i : Fin n) : MemLp (g i : rteRealVector n → ℂ) (q i) volume := by
    exact (SimpleFunc.memLp_iff_integrable
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q i))) (hq_top i)).mpr (hg i)
  have hcmp := RawStability.aux_endpointLpCMLM_congr_ae p q hp_top hq_top hpsum hqsum
    t htpos gp gq
    (fun i ↦ (MemLp.coeFn_toLp (hgp i)).trans (MemLp.coeFn_toLp (hgq i)).symm)
  have heq : RawStability.aux_endpointLpCMLM p hp_top hpsum t htpos gp =
      RawStability.aux_endpointLpCMLM q hq_top hqsum t htpos gq := Lp.ext hcmp
  have hqbound := hsharp gq
  have hbound := Auto.aux_enorm_sq_le_of_norm_sq_le
    K hK (RawStability.aux_endpointLpCMLM q hq_top hqsum t htpos gq) gq hqbound
  have hnormq (i : Fin n) : ‖gq i‖ₑ =
      eLpNorm (g i : rteRealVector n → ℂ) (q i) volume := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp (hgq i))
  change ‖RawStability.aux_endpointLpCMLM p hp_top hpsum t htpos gp‖ₑ ^ 2 ≤ _
  rw [heq]
  simpa only [hnormq] using hbound
end Auto
