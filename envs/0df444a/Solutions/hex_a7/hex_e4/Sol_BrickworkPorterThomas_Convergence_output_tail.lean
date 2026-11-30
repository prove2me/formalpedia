-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.output_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:56:24.712617+00:00
-- url     : https://prove2.me/submissions/ddca52ed-fcb1-4608-9c48-ca39cabb36a0

import Theorems.hex_45.hex_04.Thm_BrickworkPorterThomas_Convergence_brickwork_design_depth
import Theorems.hex_da.hex_0d.Thm_BrickworkPorterThomas_Convergence_design_mass_moments
import Theorems.hex_d6.hex_48.Thm_BrickworkPorterThomas_Convergence_output_basic
import Theorems.hex_c6.hex_73.Thm_BrickworkPorterThomas_Convergence_haar_mass_moments
open MeasureTheory
open BrickworkPorterThomas.Convergence
namespace BPTOutTail
instance haarSU_prob (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (haarSU ι) := ⟨Measure.haarMeasure_self⟩
def e0 (N : ℕ) : Bits N → ℂ := Pi.single (zeroBits N) 1
lemma e0_norm (N : ℕ) : ∑ y, ‖e0 N y‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (zeroBits N)]
  · simp [e0]
  · intro y _ hy; simp [e0, Pi.single_apply, hy]
  · simp
lemma mulVec_e0 {N : ℕ} (V : QMat N) (y : Bits N) :
    (Matrix.mulVec V (e0 N)) y = V y (zeroBits N) := by
  simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply]
lemma prod_le_factorial (D : ℝ) (hD : 0 < D) (j : ℕ) :
    ∏ i ∈ Finset.range j, ((1 : ℝ) + i) / (D + i) ≤ (j.factorial : ℝ) / D ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    have hpos : 0 ≤ ∏ i ∈ Finset.range j, ((1 : ℝ) + i) / (D + i) :=
      Finset.prod_nonneg fun i _ => by positivity
    have hstep : ((1 : ℝ) + j) / (D + j) ≤ (j + 1 : ℝ) / D := by
      rw [div_le_div_iff₀ (by positivity) hD]
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    calc (∏ i ∈ Finset.range j, ((1 : ℝ) + i) / (D + i)) * (((1 : ℝ) + j) / (D + j))
        ≤ ((j.factorial : ℝ) / D ^ j) * ((j + 1 : ℝ) / D) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = _ := by push_cast; field_simp
lemma haar_moment_le (M : ℕ) (b : Bits (2 * M)) (j : ℕ) :
    ∫ U, (∑ y ∈ ({b} : Finset (Bits (2 * M))), ‖U y (zeroBits (2 * M))‖ ^ 2) ^ j
        ∂haarLaw (2 * M) ≤ (j.factorial : ℝ) / ((2 : ℝ) ^ (2 * M)) ^ j := by
  have hm := haar_mass_moments (2 * M) (e0 (2 * M)) (e0_norm _) {b} j
  simp only [Finset.sum_singleton, Finset.card_singleton, mulVec_e0] at hm
  simp only [Finset.sum_singleton]
  have heq : ∫ U, (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarLaw (2 * M) =
      ∫ V, (‖(V : QMat (2 * M)) b (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarSU (Bits (2 * M)) := by
    unfold haarLaw
    rw [integral_map continuous_subtype_val.measurable.aemeasurable]
    exact (by fun_prop : Continuous fun U : QMat (2 * M) =>
      (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j).aestronglyMeasurable
  rw [heq, hm, Nat.cast_one]
  exact prod_le_factorial _ (by positivity) j
lemma fact_add_one_le (k : ℕ) (hk : 2 ≤ k) : k.factorial + 1 ≤ k ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : (m + 1).factorial ≤ (m + 1) ^ (m + 1) := Nat.factorial_le_pow _
  have h2 : (m + 1) ^ (m + 1) < (m + 2) ^ (m + 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  rw [Nat.factorial_succ]
  calc (m + 1 + 1) * (m + 1).factorial + 1 ≤ (m + 2) * (m + 1) ^ (m + 1) + (m + 2) := by
        have := Nat.mul_le_mul_left (m + 2) h1
        simp only [show m + 1 + 1 = m + 2 by omega]; omega
    _ = (m + 2) * ((m + 1) ^ (m + 1) + 1) := by ring
    _ ≤ (m + 2) * (m + 2) ^ (m + 1) := Nat.mul_le_mul_left _ h2
    _ = (m + 2) ^ (m + 2) := by ring
end BPTOutTail
open BPTOutTail in
theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ (M k l : ℕ) (b : Bits (2 * M)), 1 ≤ M → 2 ≤ k →
      c * ((2 * M : ℕ) : ℝ) * k ≤ l →
      ENNReal.ofReal (1 - (2 : ℝ) ^ (-(k : ℝ))) ≤
        outputLaw M l b (Set.Iic (2 * k / (2 : ℝ) ^ (2 * M))) := by
  obtain ⟨C, hC, hdes⟩ := brickwork_design_depth
  refine ⟨2 * C, by positivity, ?_⟩
  intro M k l b hM hk hl
  set d : ℝ := (2 : ℝ) ^ (2 * M) with hd
  have hd4 : 4 ≤ d := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (2 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith
  have hdpos : 0 < d := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set ε : ℝ := designTol M k with hε
  have hεeq : ε = (d ^ k)⁻¹ := by rw [hε, designTol, inv_pow]
  have hεpos : 0 < ε := by rw [hεeq]; positivity
  have hdk1 : 1 < d ^ k := one_lt_pow₀ (by linarith) (by omega)
  have hεlt : ε < 1 := by rw [hεeq]; exact inv_lt_one_of_one_lt₀ hdk1
  have hlog : Real.log (1 / ε) = ((2 * M : ℕ) : ℝ) * k * Real.log 2 := by
    rw [hεeq, one_div, inv_inv, Real.log_pow, hd, Real.log_pow]; push_cast; ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hnk : 0 ≤ ((2 * M : ℕ) : ℝ) * k := by positivity
  have hD := hdes M k l ε hM (by omega) hεpos hεlt (by
    rw [hlog]
    have : ((2 * M : ℕ) : ℝ) * k * Real.log 2 ≤ ((2 * M : ℕ) : ℝ) * k := by
      have := mul_le_mul_of_nonneg_left hlog2 hnk; linarith
    nlinarith)
  unfold IsApproxDesign at hD
  have hob := output_basic M l b
  haveI : IsProbabilityMeasure (outputLaw M l b) := hob.1
  have hmom : ∫ x, x ^ k ∂outputLaw M l b ≤ ((k.factorial : ℝ) + 1) / d ^ k := by
    have h1 := design_mass_moments M l k k {b} le_rfl
    have h2 := haar_moment_le M b k
    rw [hob.2.2.2.2.1 k]
    simp only [Finset.sum_singleton] at h1 h2
    have := (abs_le.mp h1).2
    have h3 : (k.factorial : ℝ) / d ^ k + ε = ((k.factorial : ℝ) + 1) / d ^ k := by
      rw [hεeq]; field_simp
    linarith
  have hsupp : ∀ᵐ x ∂outputLaw M l b, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; simpa [Set.compl_def] using hob.2.1
  have hint : Integrable (fun x : ℝ => x ^ k) (outputLaw M l b) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  have hnn : 0 ≤ᵐ[outputLaw M l b] fun x : ℝ => x ^ k := by
    filter_upwards [hsupp] with x hx
    exact pow_nonneg hx.1 k
  set a : ℝ := 2 * k / d with ha
  have hapos : 0 < a := by positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg hnn hint (a ^ k)
  have hsub : Set.Ioi a ⊆ {x | a ^ k ≤ x ^ k} := by
    intro x hx
    exact pow_le_pow_left₀ hapos.le (le_of_lt hx) k
  have hIoi : (outputLaw M l b).real (Set.Ioi a) ≤ ((k.factorial : ℝ) + 1) / (d ^ k * a ^ k) := by
    have h1 : (outputLaw M l b).real (Set.Ioi a) ≤ (outputLaw M l b).real {x | a ^ k ≤ x ^ k} :=
      measureReal_mono hsub
    have hak : 0 < a ^ k := by positivity
    rw [le_div_iff₀ (by positivity)]
    have : a ^ k * (outputLaw M l b).real (Set.Ioi a) ≤ ((k.factorial : ℝ) + 1) / d ^ k := by
      nlinarith
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hdka : d ^ k * a ^ k = (2 * (k : ℝ)) ^ k := by
    rw [ha, ← mul_pow, mul_div_cancel₀ _ hdpos.ne']
  have hfac : ((k.factorial : ℝ) + 1) ≤ (k : ℝ) ^ k := by exact_mod_cast fact_add_one_le k hk
  have hIoi2 : (outputLaw M l b).real (Set.Ioi a) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    refine hIoi.trans ?_
    rw [hdka, mul_pow, div_le_iff₀ (by positivity)]
    calc ((k.factorial : ℝ) + 1) ≤ (k : ℝ) ^ k := hfac
      _ = ((2 : ℝ) ^ k)⁻¹ * (2 ^ k * (k : ℝ) ^ k) := by field_simp
  have hcompl : (outputLaw M l b).real (Set.Iic a) = 1 - (outputLaw M l b).real (Set.Ioi a) := by
    rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  change 1 - (2 : ℝ) ^ (-(k : ℝ)) ≤ (outputLaw M l b).real (Set.Iic a)
  rw [hcompl]; linarith
