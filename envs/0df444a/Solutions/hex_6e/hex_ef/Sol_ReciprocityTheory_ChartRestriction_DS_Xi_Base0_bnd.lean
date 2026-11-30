-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.Base0.bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:16:24.979202+00:00
-- url     : https://prove2.me/submissions/c2a2dcee-2744-4869-9252-290c2e1f5cbe

import Definitions.hex_14.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_FixedUnitaryApplyFixedIndexRight
import Definitions.hex_3f.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HalfLeNormOneSub
import Definitions.hex_d2.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_NormFixedUnitaryEntryLeOne
import Theorems.hex_21.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_enn_nnnorm
import Theorems.hex_09.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_ofReal_rpow_neg_anti
import Theorems.hex_2c.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_ae_mem_fixedUnitary
import Theorems.hex_82.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_rot
import Theorems.hex_39.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_norm_fixedUnitary_entry_le_one
import Theorems.hex_20.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_fixedUnitary_apply_fixedIndex_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
namespace ReciprocityTheory.ChartRestriction.DS.Xi.Base0
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k : ℕ}
private lemma iW_ne_iK' (hk : 1 ≤ k) : iW k ≠ iK k := by
  intro h
  have h' := congrArg Fin.val h
  simp [iW, iK, wI] at h'
  omega
private lemma norm_one_sub_le_two_mul_norm_one_sub_real_mul {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ‖1 - w‖ ≤ 2 * ‖1 - (ρ : ℂ) * w‖ := by
  have hρw : ‖(ρ : ℂ) * w‖ = ρ * ‖w‖ := by
    rw [norm_mul]
    first
    | rw [Complex.norm_real, Real.norm_of_nonneg h0]
    | rw [Complex.norm_of_nonneg h0]
    | simp [abs_of_nonneg h0]
  have e : (1 : ℂ) - w = (1 - (ρ : ℂ) * w) + ((ρ : ℂ) - 1) * w := by ring
  have hA1 : ‖(1 : ℂ) - w‖ ≤ ‖1 - (ρ : ℂ) * w‖ + ‖((ρ : ℂ) - 1) * w‖ := by
    rw [e]; exact norm_add_le _ _
  have hA2 : ‖((ρ : ℂ) - 1) * w‖ = (1 - ρ) * ‖w‖ := by
    have e2 : (ρ : ℂ) - 1 = ((ρ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, e2]
    first
    | rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
    | (simp only [Complex.norm_real, Real.norm_eq_abs]; rw [abs_of_nonpos (by linarith)]; ring)
    | (rw [Complex.norm_eq_abs, Complex.abs_ofReal, abs_of_nonpos (by linarith)]; ring)
  have hA3 : 1 - ρ * ‖w‖ ≤ ‖1 - (ρ : ℂ) * w‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * w)
    rwa [norm_one, hρw] at this
  nlinarith [norm_nonneg w, norm_nonneg ((1 : ℂ) - (ρ : ℂ) * w), mul_nonneg h0 (sub_nonneg.2 hw)]
end ReciprocityTheory.ChartRestriction.DS.Xi.Base0
end
end

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.Base0
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Xi.Base0
theorem _root_.solution (hk : 1 ≤ k) {ν : Measure (Mt k 0)} (hν : IsHaarOn (U0 k) ν) {s : ℝ} (hs : 0 ≤ s)
    {lam : ℝ} (hlam : 0 < lam) (v : Fin (2 * 0 + k + 1) → ℂ) (b : ℂ) (hb : b ≠ 0)
    (hvb : tW (iK k) v ^ 2 ≤ Complex.normSq b) :
    ∫⁻ x, ENNReal.ofReal (lam * ‖((Matrix.of x)ᴴ *ᵥ v) (iW k) + b‖) ^ (-s) ∂ν ≤
      ENNReal.ofReal (lam * ‖b‖ / 2) ^ (-s) * (C0 k s ν + ν Set.univ) := by
  have hWK := iW_ne_iK' hk
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hA : 0 ≤ lam * ‖b‖ / 2 := div_nonneg (mul_nonneg hlam.le hb0.le) (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = tW (iK k) v := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have htb : t ≤ ‖b‖ := by
    have h2 : t ^ 2 ≤ ‖b‖ ^ 2 := by rw [ht, ← Complex.normSq_eq_norm_sq]; exact hvb
    nlinarith
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (2 * 0 + k + 1))),
        0 ≤ (if i = iK k then (0:ℝ) else Complex.normSq (v i)) := fun i _ => by
      split_ifs <;> simp [Complex.normSq_nonneg]
    have hS : (∑ i, if i = iK k then (0:ℝ) else Complex.normSq (v i)) = 0 := by
      have h1 : tW (iK k) v = 0 := ht.symm.trans h0.symm
      unfold tW at h1
      have h2 := Real.sqrt_eq_zero'.mp h1
      linarith [Finset.sum_nonneg hnn]
    have hv0 : ∀ i, i ≠ iK k → v i = 0 := by
      intro i hi
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hS i (Finset.mem_univ i)
      rw [if_neg hi] at h3
      exact Complex.normSq_eq_zero.mp h3
    calc ∫⁻ x, ENNReal.ofReal (lam * ‖((Matrix.of x)ᴴ *ᵥ v) (iW k) + b‖) ^ (-s) ∂ν
        = ∫⁻ _x, ENNReal.ofReal (lam * ‖b‖) ^ (-s) ∂ν := by
          apply lintegral_congr_ae
          filter_upwards [ae_mem_fixedUnitary hν] with x hx
          have hx0 : x (iK k) (iW k) = 0 := by
            have h := fixedUnitary_apply_fixedIndex_left hx (iW k)
            rw [if_neg hWK] at h
            exact h
          have hz : ((Matrix.of x)ᴴ *ᵥ v) (iW k) = 0 := by
            first
            | simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply]
            | simp only [Matrix.mulVec, Matrix.dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : i = iK k
            · rw [hi, hx0, star_zero, zero_mul]
            · rw [hv0 i hi, mul_zero]
          rw [hz, zero_add]
      _ = ENNReal.ofReal (lam * ‖b‖) ^ (-s) * ν Set.univ := lintegral_const _
      _ ≤ ENNReal.ofReal (lam * ‖b‖ / 2) ^ (-s) * ν Set.univ :=
          mul_le_mul_of_nonneg_right (ofReal_rpow_neg_anti hs (by linarith)) (zero_le ..)
      _ ≤ _ := mul_le_mul_of_nonneg_left le_add_self (zero_le ..)
  · have hρ0' : 0 < t / ‖b‖ := div_pos hpos hb0
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = t / ‖b‖ := ⟨_, rfl⟩
    have hρ0 : 0 ≤ ρ := by rw [hρ]; exact hρ0'.le
    have hρne : ρ ≠ 0 := by rw [hρ]; exact hρ0'.ne'
    have hρ1 : ρ ≤ 1 := by rw [hρ]; exact (div_le_one hb0).mpr htb
    obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = star (-(b * (ρ : ℂ))) := ⟨_, rfl⟩
    have hsc : star c = -(b * (ρ : ℂ)) := by rw [hcdef, star_star]
    have hc : c ≠ 0 := by
      intro h
      have h' : star c = 0 := by rw [h, star_zero]
      rw [hsc, neg_eq_zero] at h'
      exact mul_ne_zero hb (Complex.ofReal_ne_zero.mpr hρne) h'
    have hvc : tW (iK k) v ^ 2 = Complex.normSq c := by
      have e : Complex.normSq c = Complex.normSq (star c) := (Complex.normSq_conj c).symm
      have hbne : ‖b‖ ≠ 0 := hb0.ne'
      rw [e, hsc, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, ← ht, hρ]
      field_simp
      try ring
    have hφ : Measurable (fun z : ℂ => ENNReal.ofReal (lam * ‖z + b‖) ^ (-s)) := by
      first
      | exact (ENNReal.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.add continuous_const).norm)).measurable.pow_const _
      | fun_prop
    have hrot := rot hk hν hφ v c hc hvc
    refine hrot.trans_le ?_
    have hmeasC : Measurable (fun x : Mt k 0 => (‖1 - x (iW k) (iW k)‖₊ : ℝ≥0∞) ^ (-s)) := by
      first
      | exact (measurable_coe_nnreal_ennreal.comp (measurable_nnnorm.comp (measurable_const.sub
          ((measurable_pi_apply (iW k)).comp (measurable_pi_apply (iW k)))))).pow_const _
      | fun_prop
    have key : ∀ x : Mt k 0, (Matrix.of x : Mat k 0) ∈ U0 k →
        ENNReal.ofReal (lam * ‖star c * star (x (iW k) (iW k)) + b‖) ^ (-s) ≤
          ENNReal.ofReal (lam * ‖b‖ / 2) ^ (-s) * (‖1 - x (iW k) (iW k)‖₊ : ℝ≥0∞) ^ (-s) := by
      intro x hx
      have hz : ‖x (iW k) (iW k)‖ ≤ 1 := norm_fixedUnitary_entry_le_one hx (iW k) (iW k)
      have hw : ‖star (x (iW k) (iW k))‖ ≤ 1 := by rw [norm_star]; exact hz
      have h4 := norm_one_sub_le_two_mul_norm_one_sub_real_mul hw hρ0 hρ1
      have h5 := mul_le_mul_of_nonneg_left h4 hA
      have e2 : star c * star (x (iW k) (iW k)) + b =
          b * (1 - (ρ : ℂ) * star (x (iW k) (iW k))) := by
        rw [hsc]; ring
      have e3 : ‖(1 : ℂ) - x (iW k) (iW k)‖ = ‖(1 : ℂ) - star (x (iW k) (iW k))‖ := by
        rw [← norm_star, star_sub, star_one]
      rw [enn_nnnorm, ← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hA]
      apply ofReal_rpow_neg_anti hs
      rw [e2, norm_mul, e3]
      nlinarith [norm_nonneg ((1 : ℂ) - (ρ : ℂ) * star (x (iW k) (iW k))), norm_nonneg b]
    calc ∫⁻ x, ENNReal.ofReal (lam * ‖star c * star (x (iW k) (iW k)) + b‖) ^ (-s) ∂ν
        ≤ ∫⁻ x, ENNReal.ofReal (lam * ‖b‖ / 2) ^ (-s) *
            (‖1 - x (iW k) (iW k)‖₊ : ℝ≥0∞) ^ (-s) ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [ae_mem_fixedUnitary hν] with x hx
          exact key x hx
      _ = ENNReal.ofReal (lam * ‖b‖ / 2) ^ (-s) * C0 k s ν := lintegral_const_mul _ hmeasC
      _ ≤ _ := mul_le_mul_of_nonneg_left le_self_add (zero_le ..)
end ReciprocityTheory.ChartRestriction.DS.Xi.Base0
