-- Prove2me | solution 1 for DemandResponse.FirstBest.propA3_Vbar_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:03:40.230788+00:00
-- url     : https://prove2.me/submissions/a54d32a9-44f1-41a7-81ff-f6d91cd68985

import Mathlib
import Definitions.hex_8a.hex_aa.Def_DRF_MartingaleData
import Theorems.hex_0e.hex_7d.Thm_DRF_MD_lexp_eq
import Definitions.hex_78.hex_14.Def_DemandResponse_FirstBest_Model
import Definitions.hex_62.hex_b9.Def_DemandResponse_FirstBest_ClosedForm
import Theorems.hex_b8.hex_1c.Thm_DemandResponse_FirstBest_prop2_1_best_response
import Theorems.hex_d5.hex_2e.Thm_LevyStochCalc_Brownian_BrownianMotion_exists_readable

section Pack_ExpMart
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRF
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
namespace MD
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
lemma emt_pt (z K : ℝ) (hz : 0 ≤ z) (hK : 0 < K) :
    ENNReal.ofReal z ≤ ENNReal.ofReal (min z K) + ENNReal.ofReal (z ^ 2) * (ENNReal.ofReal K)⁻¹ := by
  rcases le_total z K with h | h
  · rw [min_eq_left h]; exact le_self_add
  · rw [min_eq_right h]
    refine le_trans ?_ le_add_self
    rw [← ENNReal.ofReal_inv_of_pos hK, ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_mul_inv_iff₀ hK]
    nlinarith
lemma emt_ui {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsFiniteMeasure μ]
    (Zn : ℕ → Ω' → ℝ) (Z : Ω' → ℝ) (C : ℝ) (hpos : ∀ n ω, 0 ≤ Zn n ω)
    (hm : ∀ n, Measurable (Zn n))
    (hlim : ∀ ω, Tendsto (fun n => Zn n ω) atTop (𝓝 (Z ω)))
    (h1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Zn n ω) ∂μ = 1)
    (h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Zn n ω ^ 2) ∂μ ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ = 1 := by
  have hlimE : ∀ ω, Tendsto (fun n => ENNReal.ofReal (Zn n ω)) atTop (𝓝 (ENNReal.ofReal (Z ω))) :=
    fun ω => (ENNReal.continuous_ofReal.tendsto _).comp (hlim ω)
  apply le_antisymm
  · 
    have hf := lintegral_liminf_le (μ := μ) (u := atTop) (f := fun n ω => ENNReal.ofReal (Zn n ω))
      (fun n => ENNReal.measurable_ofReal.comp (hm n))
    have e1 : (fun ω => liminf (fun n => ENNReal.ofReal (Zn n ω)) atTop) =
        fun ω => ENNReal.ofReal (Z ω) := funext fun ω => (hlimE ω).liminf_eq
    rw [e1] at hf
    simp only [h1, liminf_const] at hf
    exact hf
  · 
    have key : ∀ K : ℝ, 0 < K → 1 ≤ ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ +
        ENNReal.ofReal C * (ENNReal.ofReal K)⁻¹ := by
      intro K hK
      have hn : ∀ n, 1 ≤ ∫⁻ ω, ENNReal.ofReal (min (Zn n ω) K) ∂μ +
          ENNReal.ofReal C * (ENNReal.ofReal K)⁻¹ := by
        intro n
        calc (1 : ℝ≥0∞) = ∫⁻ ω, ENNReal.ofReal (Zn n ω) ∂μ := (h1 n).symm
          _ ≤ ∫⁻ ω, (ENNReal.ofReal (min (Zn n ω) K) +
                ENNReal.ofReal (Zn n ω ^ 2) * (ENNReal.ofReal K)⁻¹) ∂μ :=
              lintegral_mono fun ω => emt_pt _ _ (hpos n ω) hK
          _ = ∫⁻ ω, ENNReal.ofReal (min (Zn n ω) K) ∂μ +
                (∫⁻ ω, ENNReal.ofReal (Zn n ω ^ 2) ∂μ) * (ENNReal.ofReal K)⁻¹ := by
              have hma : Measurable (fun ω => ENNReal.ofReal (min (Zn n ω) K)) :=
                ENNReal.measurable_ofReal.comp ((hm n).min measurable_const)
              have hmb : Measurable (fun ω => ENNReal.ofReal (Zn n ω ^ 2)) :=
                ENNReal.measurable_ofReal.comp ((hm n).pow_const 2)
              rw [lintegral_add_left hma, lintegral_mul_const _ hmb]
          _ ≤ _ := by gcongr; exact h2 n
      have hfin : ∫⁻ _ : Ω', ENNReal.ofReal K ∂μ ≠ ⊤ := by
        rw [lintegral_const]; exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
      have hdc : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min (Zn n ω) K) ∂μ) atTop
          (𝓝 (∫⁻ ω, ENNReal.ofReal (min (Z ω) K) ∂μ)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal K)
          (fun n => ENNReal.measurable_ofReal.comp ((hm n).min measurable_const))
          (fun n => Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal (min_le_right _ _))
          hfin
          (Eventually.of_forall fun ω =>
            (ENNReal.continuous_ofReal.tendsto _).comp ((hlim ω).min tendsto_const_nhds))
      have hlim2 := hdc.add (tendsto_const_nhds (x := ENNReal.ofReal C * (ENNReal.ofReal K)⁻¹))
      have h3 : 1 ≤ ∫⁻ ω, ENNReal.ofReal (min (Z ω) K) ∂μ +
          ENNReal.ofReal C * (ENNReal.ofReal K)⁻¹ := ge_of_tendsto' hlim2 hn
      refine h3.trans ?_
      gcongr with ω
      exact min_le_left _ _
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    set K : ℝ := (|C| + 1) / ε with hKdef
    have hε' : (0 : ℝ) < ε := hε
    have hK : 0 < K := div_pos (by positivity) hε'
    refine (key K hK).trans ?_
    gcongr
    rw [← ENNReal.ofReal_inv_of_pos hK]
    rcases le_total C 0 with hC | hC
    · rw [ENNReal.ofReal_of_nonpos hC, zero_mul]; exact bot_le
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [hKdef, inv_div, abs_of_nonneg hC]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
lemma emt_M_meas (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) : Measurable (D.M v) :=
  (D.mart.1 v).measurable.mono (𝓕.le v) le_rfl
lemma emt_A_meas (D : MD T 𝓕 Q) (v : Set.Icc (0 : ℝ) T) : Measurable (D.A (v : ℝ)) :=
  (lexp_A_meas D v).measurable.mono (𝓕.le v) le_rfl
lemma emt_weighted [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T)
    (hst : s ≤ t) (c : ℝ) (W : Ω → ℝ≥0∞) (hW : Measurable[𝓕 s] W) :
    ∫⁻ ω, W ω * ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
      c ^ 2 / 2 * (D.A t ω - D.A s ω))) ∂Q = ∫⁻ ω, W ω ∂Q := by
  set e : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
      c ^ 2 / 2 * (D.A t ω - D.A s ω))) with he_def
  have he : Measurable e := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    exact (measurable_const.mul ((emt_M_meas D t).sub (emt_M_meas D s))).sub
      (measurable_const.mul ((emt_A_meas D t).sub (emt_A_meas D s)))
  have h1 : (Q.withDensity e).trim (𝓕.le s) = Q.trim (𝓕.le s) := by
    refine @Measure.ext _ (𝓕 s) _ _ fun G hG => ?_
    rw [trim_measurableSet_eq _ hG, trim_measurableSet_eq _ hG, withDensity_apply _ (𝓕.le s _ hG)]
    exact lexp_eq D s t hst c G hG
  have hWm : Measurable W := hW.mono (𝓕.le s) le_rfl
  calc ∫⁻ ω, W ω * e ω ∂Q = ∫⁻ ω, (e * W) ω ∂Q := by
        congr 1; funext ω; simp [mul_comm]
    _ = ∫⁻ ω, W ω ∂(Q.withDensity e) := (lintegral_withDensity_eq_lintegral_mul _ he hWm).symm
    _ = ∫⁻ ω, W ω ∂((Q.withDensity e).trim (𝓕.le s)) := (lintegral_trim _ hW).symm
    _ = ∫⁻ ω, W ω ∂(Q.trim (𝓕.le s)) := by rw [h1]
    _ = ∫⁻ ω, W ω ∂Q := lintegral_trim _ hW
noncomputable def emtT (T : ℝ) (n k : ℕ) : ℝ := k * T / 2 ^ n
noncomputable def emtG (D : MD T 𝓕 Q) (n k : ℕ) : Set.Icc (0 : ℝ) T := D.pr (emtT T n k)
noncomputable def emtY (D : MD T 𝓕 Q) (n : ℕ) (c : ℕ → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range j, (c k * (D.M (emtG D n (k + 1)) ω - D.M (emtG D n k) ω) -
    c k ^ 2 / 2 * (D.A (emtG D n (k + 1)) ω - D.A (emtG D n k) ω))
lemma emtT_mono (hT : 0 ≤ T) (n : ℕ) : Monotone (emtT T n) := fun i j h => by
  unfold emtT
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr
lemma emtT_zero (T : ℝ) (n : ℕ) : emtT T n 0 = 0 := by simp [emtT]
lemma emtT_top (T : ℝ) (n : ℕ) : emtT T n (2 ^ n) = T := by
  unfold emtT; push_cast; field_simp
lemma emtT_succ (T : ℝ) (n k : ℕ) : emtT T n (k + 1) = emtT T n k + T / 2 ^ n := by
  unfold emtT; push_cast; ring
lemma emtT_mem (hT : 0 < T) {n k : ℕ} (hk : k ≤ 2 ^ n) : emtT T n k ∈ Set.Icc 0 T := by
  unfold emtT
  have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]; nlinarith
lemma emtG_mono (D : MD T 𝓕 Q) (n : ℕ) : Monotone (emtG D n) :=
  (lexp_pr_mono D).comp (emtT_mono D.hT.le n)
lemma emtG_coe (D : MD T 𝓕 Q) {n k : ℕ} (hk : k ≤ 2 ^ n) : (emtG D n k : ℝ) = emtT T n k := by
  simp only [emtG, pr, Set.projIcc_of_mem _ (emtT_mem D.hT hk)]
lemma emtG_zero (D : MD T 𝓕 Q) (n : ℕ) : emtG D n 0 = D.t0 := by
  apply Subtype.ext
  rw [emtG_coe D (Nat.zero_le _), emtT_zero]; rfl
lemma emt_Mf (D : MD T 𝓕 Q) {n i j : ℕ} (hij : i ≤ j) :
    Measurable[𝓕 (emtG D n j)] (D.M (emtG D n i)) :=
  (D.mart.1 (emtG D n i)).measurable.mono (𝓕.mono (emtG_mono D n hij)) le_rfl
lemma emt_Af (D : MD T 𝓕 Q) {n i j : ℕ} (hij : i ≤ j) :
    Measurable[𝓕 (emtG D n j)] (D.A (emtG D n i : ℝ)) :=
  (lexp_A_meas D (emtG D n i)).measurable.mono (𝓕.mono (emtG_mono D n hij)) le_rfl
lemma emtY_meas (D : MD T 𝓕 Q) (n : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    Measurable[𝓕 (emtG D n j)] (emtY D n c j) := by
  unfold emtY
  refine Finset.measurable_sum (Finset.range j) fun k hk => ?_
  have hk' : k + 1 ≤ j := Finset.mem_range.1 hk
  have hk'' : k ≤ j := by omega
  exact (measurable_const.mul ((emt_Mf D hk').sub (emt_Mf D hk''))).sub
    (measurable_const.mul ((emt_Af D hk').sub (emt_Af D hk'')))
lemma emtY_meas' (D : MD T 𝓕 Q) (n : ℕ) (c : ℕ → ℝ) (j : ℕ) : Measurable (emtY D n c j) :=
  (emtY_meas D n c j).mono (𝓕.le _) le_rfl
lemma emt_chain [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (n : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (emtY D n c j ω)) ∂Q = 1 := by
  induction j with
  | zero => simp [emtY]
  | succ j ih =>
    have h : ∀ ω, ENNReal.ofReal (Real.exp (emtY D n c (j + 1) ω)) =
        ENNReal.ofReal (Real.exp (emtY D n c j ω)) *
        ENNReal.ofReal (Real.exp (c j * (D.M (emtG D n (j + 1)) ω - D.M (emtG D n j) ω) -
          c j ^ 2 / 2 * (D.A (emtG D n (j + 1)) ω - D.A (emtG D n j) ω))) := by
      intro ω
      rw [emtY, Finset.sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    simp_rw [h]
    have hW : Measurable[𝓕 (emtG D n j)] (fun ω => ENNReal.ofReal (Real.exp (emtY D n c j ω))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (emtY_meas D n c j))
    rw [emt_weighted D (emtG D n j) (emtG D n (j + 1)) (emtG_mono D n (Nat.le_succ j)) (c j) _ hW]
    exact ih
lemma emt_L2 [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (n : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hc : ∀ k < 2 ^ n, c k ^ 2 ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (emtY D n c (2 ^ n) ω) ^ 2) ∂Q ≤
      ENNReal.ofReal (Real.exp (B * (D.S * T))) := by
  have hB : 0 ≤ B := (sq_nonneg _).trans (hc 0 (by positivity))
  set R : Ω → ℝ := fun ω => ∑ k ∈ Finset.range (2 ^ n),
    c k ^ 2 * (D.A (emtG D n (k + 1)) ω - D.A (emtG D n k) ω) with hR
  have hid : ∀ ω, Real.exp (emtY D n c (2 ^ n) ω) ^ 2 =
      Real.exp (emtY D n (fun k => 2 * c k) (2 ^ n) ω) * Real.exp (R ω) := by
    intro ω
    rw [← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    simp only [emtY, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hRle : ∀ ω, R ω ≤ B * (D.S * T) := by
    intro ω
    have h1 : R ω ≤ ∑ k ∈ Finset.range (2 ^ n),
        B * (D.A (emtG D n (k + 1)) ω - D.A (emtG D n k) ω) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have hA : 0 ≤ D.A (emtG D n (k + 1)) ω - D.A (emtG D n k) ω := by
        have := lexp_A_mono D ω (Subtype.mono_coe _ (emtG_mono D n (Nat.le_succ k)))
        linarith
      exact mul_le_mul_of_nonneg_right (hc k hk') hA
    have h2 : ∑ k ∈ Finset.range (2 ^ n),
        B * (D.A (emtG D n (k + 1)) ω - D.A (emtG D n k) ω) =
        B * (D.A (emtG D n (2 ^ n)) ω - D.A (emtG D n 0) ω) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => D.A (emtG D n k) ω)]
    have h3 := lexp_A_lip D ω (Subtype.mono_coe _ (emtG_mono D n (Nat.zero_le (2 ^ n))))
    rw [emtG_coe D le_rfl, emtG_coe D (Nat.zero_le _), emtT_top, emtT_zero] at h3
    rw [emtG_coe D le_rfl, emtG_coe D (Nat.zero_le _), emtT_top, emtT_zero] at h2
    rw [h2] at h1
    calc R ω ≤ _ := h1
      _ ≤ B * (D.S * (T - 0)) := mul_le_mul_of_nonneg_left h3 hB
      _ = B * (D.S * T) := by ring
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (emtY D n c (2 ^ n) ω) ^ 2) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (emtY D n (fun k => 2 * c k) (2 ^ n) ω)) *
          ENNReal.ofReal (Real.exp (B * (D.S * T))) ∂Q := by
        refine lintegral_mono fun ω => ?_
        rw [hid, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (hRle ω)) (Real.exp_pos _).le)
    _ = ENNReal.ofReal (Real.exp (B * (D.S * T))) := by
        have hm : Measurable (fun ω => ENNReal.ofReal
            (Real.exp (emtY D n (fun k => 2 * c k) (2 ^ n) ω))) :=
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (emtY_meas' D n _ _))
        rw [lintegral_mul_const _ hm, emt_chain, one_mul]
lemma emt_delta_tendsto (T : ℝ) : Tendsto (fun n : ℕ => T / 2 ^ n) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul T
  simpa [div_eq_mul_inv, inv_pow] using this
lemma emt_cells (hT : 0 < T) (n : ℕ) (F : ℕ → ℝ → ℝ) (H : ℝ → ℝ) (ε : ℝ)
    (hF : ∀ k < 2 ^ n, IntervalIntegrable (F k) volume (emtT T n k) (emtT T n (k + 1)))
    (hH : IntervalIntegrable H volume 0 T)
    (hb : ∀ k < 2 ^ n, ∀ s ∈ Set.Icc (emtT T n k) (emtT T n (k + 1)), |F k s - H s| ≤ ε) :
    |∑ k ∈ Finset.range (2 ^ n), (∫ s in emtT T n k..emtT T n (k + 1), F k s) -
      ∫ s in (0 : ℝ)..T, H s| ≤ ε * T := by
  have hle : ∀ k, emtT T n k ≤ emtT T n (k + 1) := fun k => by
    rw [emtT_succ]; have : 0 < T / 2 ^ n := by positivity
    linarith
  have hHk : ∀ k < 2 ^ n, IntervalIntegrable H volume (emtT T n k) (emtT T n (k + 1)) := by
    intro k hk
    refine hH.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · exact Set.Icc_subset_uIcc (emtT_mem hT hk.le)
    · exact Set.Icc_subset_uIcc (emtT_mem hT hk)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := emtT T n) hHk
  rw [emtT_zero, emtT_top] at hsum
  rw [← hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range (2 ^ n), |(∫ s in emtT T n k..emtT T n (k + 1), F k s) -
        ∫ s in emtT T n k..emtT T n (k + 1), H s|
      ≤ ∑ k ∈ Finset.range (2 ^ n), ε * (T / 2 ^ n) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [← intervalIntegral.integral_sub (hF k hk') (hHk k hk')]
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := emtT T n k) (b := emtT T n (k + 1)) (C := ε) (f := fun s => F k s - H s)
          (fun s hs => by
            rw [Set.uIoc_of_le (hle k)] at hs
            rw [Real.norm_eq_abs]
            exact hb k hk' s ⟨hs.1.le, hs.2⟩)
        rw [Real.norm_eq_abs] at h
        have e : |emtT T n (k + 1) - emtT T n k| = T / 2 ^ n := by
          rw [emtT_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
        rw [e] at h
        exact h
    _ = ε * T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; field_simp
lemma emt_sbp (D : MD T 𝓕 Q) (n : ℕ) (κ : ℝ) (ω : Ω) :
    ∑ k ∈ Finset.range (2 ^ n), (-κ * (T - emtT T n k)) *
        (D.M (emtG D n (k + 1)) ω - D.M (emtG D n k) ω) =
      -κ * ∑ k ∈ Finset.range (2 ^ n), T / 2 ^ n * (D.M (emtG D n (k + 1)) ω - D.M D.t0 ω) := by
  set m : ℕ → ℝ := fun k => D.M (emtG D n k) ω - D.M D.t0 ω with hm
  set f : ℕ → ℝ := fun k => (T - emtT T n k) * m k with hf
  have hterm : ∀ k, (-κ * (T - emtT T n k)) * (D.M (emtG D n (k + 1)) ω - D.M (emtG D n k) ω) =
      -κ * (T / 2 ^ n * m (k + 1)) + -κ * (f (k + 1) - f k) := by
    intro k
    simp only [hm, hf, emtT_succ]
    ring
  simp_rw [hterm]
  have h0 : f (2 ^ n) = 0 := by simp [hf, emtT_top]
  have h1 : f 0 = 0 := by simp [hf, hm, emtG_zero]
  have hs2 : ∑ k ∈ Finset.range (2 ^ n), -κ * (f (k + 1) - f k) = -κ * (f (2 ^ n) - f 0) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub]
  rw [Finset.sum_add_distrib, hs2, h0, h1, ← Finset.mul_sum]
  simp [hm]
lemma emt_partA (D : MD T 𝓕 Q) (ω : Ω) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 ^ n),
        T / 2 ^ n * (D.M (emtG D n (k + 1)) ω - D.M D.t0 ω)) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, (D.M (D.pr s) ω - D.M D.t0 ω))) := by
  have hT := D.hT
  set h : ℝ → ℝ := fun s => D.M (D.pr s) ω - D.M D.t0 ω with hh
  have hc : Continuous h :=
    ((D.cont ω).comp (continuous_projIcc (h := D.hT.le))).sub continuous_const
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
    hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδh⟩ := huc (ε / (2 * T)) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (emt_delta_tendsto T)) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hΔ : T / 2 ^ n < δ := by
    have := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
    exact this
  have key := emt_cells hT n (fun k _ => h (emtT T n (k + 1))) h (ε / (2 * T))
    (fun k _ => intervalIntegrable_const) (hc.intervalIntegrable _ _) (by
      intro k hk s hs
      have hm1 := emtT_mem hT (Nat.succ_le_of_lt hk)
      have hm0 := emtT_mem hT hk.le
      have hsI : s ∈ Set.Icc 0 T := ⟨hm0.1.trans hs.1, hs.2.trans hm1.2⟩
      have hd : dist (emtT T n (k + 1)) s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.2])]
        have := hs.1; rw [emtT_succ] at hs ⊢; linarith
      exact (hδh _ hm1 _ hsI hd).le)
  have e : ∑ k ∈ Finset.range (2 ^ n), (∫ s in emtT T n k..emtT T n (k + 1),
      (fun k _ => h (emtT T n (k + 1))) k s) =
      ∑ k ∈ Finset.range (2 ^ n), T / 2 ^ n * (D.M (emtG D n (k + 1)) ω - D.M D.t0 ω) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlen : emtT T n (k + 1) - emtT T n k = T / 2 ^ n := by rw [emtT_succ]; ring
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rfl
  rw [e] at key
  rw [Real.dist_eq]
  calc _ ≤ ε / (2 * T) * T := key
    _ < ε := by field_simp; linarith
lemma emt_partB (D : MD T 𝓕 Q) (κ : ℝ) (ω : Ω) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 ^ n),
        (-κ * (T - emtT T n k)) ^ 2 / 2 * (D.A (emtG D n (k + 1)) ω - D.A (emtG D n k) ω)) atTop
      (𝓝 (κ ^ 2 / 2 * ∫ s in (0 : ℝ)..T, (T - s) ^ 2 * D.a (D.pr s) ω)) := by
  have hT := D.hT
  have hS : 0 ≤ D.S := (D.a_nonneg D.t0 ω).trans (D.a_le D.t0 ω)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (((emt_delta_tendsto T).const_mul (κ ^ 2 * T * D.S * T)).trans (by simp))
  rw [Real.dist_eq, ← intervalIntegral.integral_const_mul]
  have key := emt_cells hT n (fun k s => (-κ * (T - emtT T n k)) ^ 2 / 2 * D.a (D.pr s) ω)
    (fun s => κ ^ 2 / 2 * ((T - s) ^ 2 * D.a (D.pr s) ω)) (κ ^ 2 * T * (T / 2 ^ n) * D.S)
    (fun k _ => (lexp_a_ii D ω _ _).const_mul _)
    (((lexp_a_ii D ω 0 T).continuousOn_mul (g := fun s => (T - s) ^ 2)
      (by fun_prop)).const_mul _) (by
      intro k hk s hs
      have hm1 := emtT_mem hT (Nat.succ_le_of_lt hk)
      have hm0 := emtT_mem hT hk.le
      have ha0 := D.a_nonneg (D.pr s) ω
      have ha1 := D.a_le (D.pr s) ω
      have hs1 := hs.1
      have hs2 := hs.2
      have hsT : s ≤ T := le_trans hs.2 hm1.2
      rw [emtT_succ] at hs2
      have e : (-κ * (T - emtT T n k)) ^ 2 / 2 * D.a (D.pr s) ω -
          κ ^ 2 / 2 * ((T - s) ^ 2 * D.a (D.pr s) ω) =
          κ ^ 2 / 2 * ((s - emtT T n k) * (2 * T - emtT T n k - s)) * D.a (D.pr s) ω := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (by positivity : 0 ≤ κ ^ 2 / 2)]
      have hp : |(s - emtT T n k) * (2 * T - emtT T n k - s)| ≤ T / 2 ^ n * (2 * T) := by
        rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hm1.2, hm0.1])]
        exact mul_le_mul (by linarith) (by linarith [hm0.1, hm0.2]) (by linarith [hm1.2])
          (by positivity)
      calc κ ^ 2 / 2 * |(s - emtT T n k) * (2 * T - emtT T n k - s)| * D.a (D.pr s) ω
          ≤ κ ^ 2 / 2 * (T / 2 ^ n * (2 * T)) * D.S := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) ha1 ha0
            positivity
        _ = κ ^ 2 * T * (T / 2 ^ n) * D.S := by ring)
  have e : ∑ k ∈ Finset.range (2 ^ n),
      (∫ s in emtT T n k..emtT T n (k + 1), (-κ * (T - emtT T n k)) ^ 2 / 2 * D.a (D.pr s) ω) =
      ∑ k ∈ Finset.range (2 ^ n),
        (-κ * (T - emtT T n k)) ^ 2 / 2 * (D.A (emtG D n (k + 1)) ω - D.A (emtG D n k) ω) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [intervalIntegral.integral_const_mul, lexp_A_sub, emtG_coe D (Nat.succ_le_of_lt hk'),
      emtG_coe D hk'.le]
  rw [e] at key
  calc _ ≤ κ ^ 2 * T * (T / 2 ^ n) * D.S * T := key
    _ = κ ^ 2 * T * D.S * T * (T / 2 ^ n) := by ring
theorem expmart_lin [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (κ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-κ * (∫ s in (0 : ℝ)..T, (D.M (D.pr s) ω - D.M D.t0 ω)) -
      κ ^ 2 / 2 * ∫ s in (0 : ℝ)..T, (T - s) ^ 2 * D.a (D.pr s) ω)) ∂Q = 1 := by
  set c : ℕ → ℕ → ℝ := fun n k => -κ * (T - emtT T n k) with hcdef
  have hconv : ∀ ω, Tendsto (fun n => emtY D n (c n) (2 ^ n) ω) atTop
      (𝓝 (-κ * (∫ s in (0 : ℝ)..T, (D.M (D.pr s) ω - D.M D.t0 ω)) -
        κ ^ 2 / 2 * ∫ s in (0 : ℝ)..T, (T - s) ^ 2 * D.a (D.pr s) ω)) := by
    intro ω
    have e : ∀ n, emtY D n (c n) (2 ^ n) ω =
        -κ * (∑ k ∈ Finset.range (2 ^ n), T / 2 ^ n * (D.M (emtG D n (k + 1)) ω - D.M D.t0 ω)) -
        ∑ k ∈ Finset.range (2 ^ n),
          (-κ * (T - emtT T n k)) ^ 2 / 2 * (D.A (emtG D n (k + 1)) ω - D.A (emtG D n k) ω) := by
      intro n
      rw [emtY, Finset.sum_sub_distrib, ← emt_sbp]
    simp_rw [e]
    exact ((emt_partA D ω).const_mul (-κ)).sub (emt_partB D κ ω)
  refine emt_ui (fun n ω => Real.exp (emtY D n (c n) (2 ^ n) ω)) _
    (Real.exp (κ ^ 2 * T ^ 2 * (D.S * T)))
    (fun n ω => (Real.exp_pos _).le) (fun n => Real.measurable_exp.comp (emtY_meas' D n _ _))
    (fun ω => (Real.continuous_exp.tendsto _).comp (hconv ω))
    (fun n => emt_chain D n (c n) _) (fun n => emt_L2 D n (c n) _ fun k hk => ?_)
  have hm := emtT_mem D.hT hk.le
  have h0 : 0 ≤ T - emtT T n k := by linarith [hm.2]
  have h1 : T - emtT T n k ≤ T := by linarith [hm.1]
  simp only [hcdef]
  rw [mul_pow, neg_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _)
end MD
end DRF
end Pack_ExpMart

section Pack_Glue
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
section helpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
theorem prog_comp {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {u : Set.Icc (0 : ℝ) T → Ω → β} (hu : IsStronglyProgressive 𝓕 u) {g : ℝ × β → ℝ}
    (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun t ω => g ((t : ℝ), u t ω)) := by
  intro i
  have h1 := (hu i).measurable
  exact (hg.comp ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
    h1)).stronglyMeasurable
theorem prog_det {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    {g : ℝ → β} (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun t (_ : Ω) => g (t : ℝ)) := by
  intro i
  exact (hg.comp (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)))
    |>.stronglyMeasurable
theorem prog_section {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ}
    (hT : 0 ≤ T)
    {u : Set.Icc (0 : ℝ) T → Ω → β} (hu : IsStronglyProgressive 𝓕 u) (ω : Ω) :
    Measurable (fun s : ℝ => u (Set.projIcc 0 T hT s) ω) := by
  have h1 := (hu ⟨T, hT, le_rfl⟩).measurable
  have h3 : Measurable (fun p : Set.Iic (⟨T, hT, le_rfl⟩ : Set.Icc (0 : ℝ) T) => u p ω) :=
    h1.comp measurable_prodMk_right
  have h2 : Measurable (fun s : ℝ =>
      (⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).2.2⟩ : Set.Iic (⟨T, hT, le_rfl⟩ :
        Set.Icc (0 : ℝ) T))) := by
    refine Measurable.subtype_mk ?_
    exact (continuous_projIcc).measurable
  exact h3.comp h2
theorem ii_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ s, |f s| ≤ B) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun hf.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  simp only [Real.norm_eq_abs]
  exact (hb s).trans (le_abs_self B)
end helpers
theorem sigSq_nonneg (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    0 ≤ sigSq P b := by
  unfold sigSq
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (le_trans P.hε.le (hb j).1)
theorem sigSq_le (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    sigSq P b ≤ ∑ j, P.σ j ^ 2 := by
  unfold sigSq
  exact Finset.sum_le_sum fun j _ => by
    have := (hb j).2
    nlinarith [sq_nonneg (P.σ j)]
theorem sum_alpha_abs (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ effortA P) :
    |∑ i, a i| ≤ ∑ i, P.μ i * P.Amax := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (ha i).1)]
  exact Finset.sum_le_sum fun i _ => (ha i).2
theorem measurable_sigSq (P : Params N d) :
    Measurable (fun b : Fin d → ℝ => sigSq P b) := by
  unfold sigSq; fun_prop
theorem X_cont (P : Params N d) (ω : Path P) : Continuous (fun t : Time P => X P t ω) :=
  (show C(Set.Icc (0 : ℝ) P.T, ℝ) from ω).continuous
theorem X_meas (P : Params N d) (t : Time P) : Measurable (X P t) :=
  measurable_iff_comap_le.2 (le_iSup (fun t : Time P =>
    MeasurableSpace.comap (X P t) (inferInstance : MeasurableSpace ℝ)) t)
theorem X_meas_filt (P : Params N d) (t : Time P) : Measurable[filt P t] (X P t) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun (s : Time P) (_ : s ≤ t) =>
    MeasurableSpace.comap (X P s) (inferInstance : MeasurableSpace ℝ)) t le_rfl)
theorem Xr_cont (P : Params N d) (ω : Path P) : Continuous (fun s : ℝ => Xr P s ω) :=
  (X_cont P ω).comp continuous_projIcc
theorem alpha_section_meas (P : Params N d) (ν : Control P) (ω : Path P) :
    Measurable (fun s : ℝ => ∑ i, ν.αr s ω i) :=
  prog_section (𝓕 := filt P) P.hT.le
    (prog_comp (g := fun x : ℝ × (Fin N → ℝ) => ∑ i, x.2 i) ν.α_prog (by fun_prop)) ω
theorem alpha_ii (P : Params N d) (ν : Control P) (ω : Path P) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ∑ i, ν.αr s ω i) volume a b :=
  ii_of_bdd (alpha_section_meas P ν ω) (fun s => sum_alpha_abs P (ν.α_mem _ _)) a b
theorem driftInt_cont (P : Params N d) (ν : Control P) (ω : Path P) :
    Continuous (fun t : ℝ => driftInt P ν t ω) :=
  intervalIntegral.continuous_primitive (alpha_ii P ν ω) 0
noncomputable def Mc (P : Params N d) (ν : Control P) (t : Time P) (ω : Path P) : ℝ :=
  X P t ω - P.X₀ + driftInt P ν t ω
theorem Mc_cont (P : Params N d) (ν : Control P) (ω : Path P) :
    Continuous (fun t : Time P => Mc P ν t ω) :=
  ((X_cont P ω).sub continuous_const).add ((driftInt_cont P ν ω).comp continuous_subtype_val)
noncomputable def mdOf (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) : DRF.MD P.T (filt P) Q where
  hT := P.hT
  M := Mc P ν
  a := fun t ω => sigSq P (ν.β t ω)
  S := ∑ j, P.σ j ^ 2
  cont := Mc_cont P ν
  a_nonneg := fun t ω => sigSq_nonneg P (ν.β_mem t ω)
  a_le := fun t ω => sigSq_le P (ν.β_mem t ω)
  a_prog := prog_comp (g := fun x : ℝ × (Fin d → ℝ) => sigSq P x.2) ν.β_prog
    ((measurable_sigSq P).comp measurable_snd)
  mart := h.mart_drift
  mart2 := h.mart_qv
@[simp] theorem mdOf_M (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) (t : Time P) (ω : Path P) :
    (mdOf P ν Q h).M t ω = X P t ω - P.X₀ + driftInt P ν t ω := rfl
@[simp] theorem mdOf_a (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) (t : Time P) (ω : Path P) :
    (mdOf P ν Q h).a t ω = sigSq P (ν.β t ω) := rfl
@[simp] theorem mdOf_S (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) : (mdOf P ν Q h).S = ∑ j, P.σ j ^ 2 := rfl
theorem mdOf_pr (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) (s : ℝ) : (mdOf P ν Q h).pr s = Set.projIcc 0 P.T P.hT.le s := rfl
theorem mdOf_t0 (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) : (mdOf P ν Q h).t0 = t0 P := rfl
noncomputable def cellIdx (T : ℝ) (n : ℕ) (t : ℝ) : ℕ := ⌈t * 2 ^ n / T⌉₊ - 1
theorem measurable_cellIdx (T : ℝ) (n : ℕ) : Measurable (cellIdx T n) := by
  unfold cellIdx
  exact (measurable_from_nat (f := fun k : ℕ => k - 1)).comp
    (Measurable.nat_ceil (by fun_prop))
noncomputable def stepControl (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ)
    (b : ℕ → Fin d → ℝ) (ha : ∀ k, a k ∈ effortA P) (hb : ∀ k, b k ∈ effortB P) :
    Control P where
  α t _ := a (cellIdx P.T n t)
  β t _ := b (cellIdx P.T n t)
  α_mem _ _ := ha _
  β_mem _ _ := hb _
  α_prog := prog_det (g := fun t => a (cellIdx P.T n t))
    ((measurable_from_nat (f := a)).comp (measurable_cellIdx P.T n))
  β_prog := prog_det (g := fun t => b (cellIdx P.T n t))
    ((measurable_from_nat (f := b)).comp (measurable_cellIdx P.T n))
noncomputable def gam (P : Params N d) (s : ℝ) : ℝ :=
  -P.h - rho P * delta P ^ 2 * (P.T - s) ^ 2
noncomputable def gfun (P : Params N d) (s : ℝ) (a : Fin N → ℝ) (b : Fin d → ℝ) : ℝ :=
  delta P * (P.T - s) * (∑ i, a i) + cost P a b + P.h / 2 * sigSq P b +
    rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2 * sigSq P b
end FBX
end DemandResponse.FirstBest
end Pack_Glue

section Pack_Pathwise
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
theorem pwd_int_primitive (φ : ℝ → ℝ) (T : ℝ) (hφ : IntervalIntegrable φ volume 0 T) :
    ∫ s in (0 : ℝ)..T, (∫ r in (0 : ℝ)..s, φ r) = ∫ s in (0 : ℝ)..T, (T - s) * φ s := by
  have hD := hφ.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
  have hf : AbsolutelyContinuousOnInterval (fun x : ℝ => x - T) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  have key := hf.integral_mul_deriv_eq_deriv_mul hD
  have h1 : ∫ x in (0 : ℝ)..T, (x - T) * deriv (fun x => ∫ v in (0 : ℝ)..x, φ v) x =
      ∫ x in (0 : ℝ)..T, (x - T) * φ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hφ.ae_hasDerivAt_integral] with x hx hx'
    rw [(hx (Set.uIoc_subset_uIcc hx') 0 Set.left_mem_uIcc).deriv]
  have h2 : deriv (fun x : ℝ => x - T) = fun _ => 1 := by
    funext x; simp
  rw [h1, h2] at key
  simp only [sub_self, zero_mul, intervalIntegral.integral_same, mul_zero, one_mul,
    zero_sub] at key
  have h3 : ∫ s in (0 : ℝ)..T, (T - s) * φ s = -∫ x in (0 : ℝ)..T, (x - T) * φ x := by
    rw [← intervalIntegral.integral_neg]
    congr 1; funext x; ring
  rw [h3, key]
  ring
theorem pwd_c1_bdd (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ effortA P) :
    0 ≤ c1 P a ∧ c1 P a ≤ (1 / 2) * ∑ i, (P.μ i * P.Amax) ^ 2 / P.μ i := by
  unfold c1
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (P.hμ i).le)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    refine div_le_div_of_nonneg_right ?_ (P.hμ i).le
    exact pow_le_pow_left₀ (ha i).1 (ha i).2 2
theorem pwd_c2_bdd (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    0 ≤ c2 P b ∧ c2 P b ≤ ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹ := by
  unfold c2
  have hc : ∀ j, 0 ≤ P.σ j ^ 2 / P.lam j := fun j => div_nonneg (sq_nonneg _) (P.hlam j).le
  have hb0 : ∀ j, 0 < b j := fun j => lt_of_lt_of_le P.hε (hb j).1
  have hi1 : ∀ j, 0 ≤ (b j)⁻¹ - 1 := fun j => by
    have := one_le_inv₀ (hb0 j) |>.2 (hb j).2
    linarith
  have hi2 : ∀ j, (b j)⁻¹ - 1 ≤ P.ε⁻¹ := fun j => by
    have := inv_anti₀ P.hε (hb j).1
    linarith
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hi1 j)
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi2 j) (hc j)
theorem pwd_cost_meas2 (P : Params N d) :
    Measurable (fun p : (Fin N → ℝ) × (Fin d → ℝ) => cost P p.1 p.2) := by
  unfold cost c1 c2
  refine Measurable.add ?_ ?_
  · exact (Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).pow_const 2).div_const _).const_mul _
  · exact (Finset.measurable_sum _ fun j _ =>
      ((((measurable_pi_apply j).comp measurable_snd).inv).sub_const 1).const_mul _).const_mul _
theorem pwd_alpha_meas (P : Params N d) (ν : Control P) (ω : Path P) :
    Measurable (fun s : ℝ => ν.αr s ω) :=
  prog_section (𝓕 := filt P) P.hT.le ν.α_prog ω
theorem pwd_beta_meas (P : Params N d) (ν : Control P) (ω : Path P) :
    Measurable (fun s : ℝ => ν.βr s ω) :=
  prog_section (𝓕 := filt P) P.hT.le ν.β_prog ω
theorem pwd_cost_meas (P : Params N d) (ν : Control P) (ω : Path P) :
    Measurable (fun s : ℝ => cost P (ν.αr s ω) (ν.βr s ω)) := by
  have h := (pwd_cost_meas2 P).comp ((pwd_alpha_meas P ν ω).prodMk (pwd_beta_meas P ν ω))
  exact h
theorem pwd_cost_ii (P : Params N d) (ν : Control P) (ω : Path P) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => cost P (ν.αr s ω) (ν.βr s ω)) volume a b := by
  refine ii_of_bdd (pwd_cost_meas P ν ω)
    (B := (1 / 2) * ∑ i, (P.μ i * P.Amax) ^ 2 / P.μ i +
      (1 / 2) * ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹) (fun s => ?_) a b
  have h1 := pwd_c1_bdd P (ν.α_mem (Set.projIcc 0 P.T P.hT.le s) ω)
  have h2 := pwd_c2_bdd P (ν.β_mem (Set.projIcc 0 P.T P.hT.le s) ω)
  unfold cost Control.αr Control.βr
  rw [abs_of_nonneg (by linarith)]
  linarith
theorem pwd_u_ii (P : Params N d) (ν : Control P) (ω : Path P) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => sigSq P (ν.βr s ω)) volume a b := by
  have hβ : Measurable (fun s : ℝ => ν.βr s ω) :=
    prog_section (𝓕 := filt P) P.hT.le ν.β_prog ω
  refine ii_of_bdd ((measurable_sigSq P).comp hβ) (B := ∑ j, P.σ j ^ 2) (fun s => ?_) a b
  have h0 := sigSq_nonneg P (ν.β_mem (Set.projIcc 0 P.T P.hT.le s) ω)
  have h1 := sigSq_le P (ν.β_mem (Set.projIcc 0 P.T P.hT.le s) ω)
  change |sigSq P (ν.β (Set.projIcc 0 P.T P.hT.le s) ω)| ≤ _
  rw [abs_of_nonneg h0]
  exact h1
theorem gamma_identity (P : Params N d) (ν : Control P) (ω : Path P) :
    -rho P * ((∫ s in (0 : ℝ)..P.T, (delta P * Xr P s ω - cost P (ν.αr s ω) (ν.βr s ω))) -
        P.h / 2 * qvInt P ν P.T ω) =
      (-(rho P * delta P) *
          (∫ s in (0 : ℝ)..P.T, (Mc P ν (Set.projIcc 0 P.T P.hT.le s) ω - Mc P ν (t0 P) ω)) -
        (rho P * delta P) ^ 2 / 2 * ∫ s in (0 : ℝ)..P.T, (P.T - s) ^ 2 * sigSq P (ν.βr s ω)) +
      (-(rho P * delta P * P.T * X P (t0 P) ω) +
        rho P * ∫ s in (0 : ℝ)..P.T, gfun P s (ν.αr s ω) (ν.βr s ω)) := by
  set φ : ℝ → ℝ := fun s => ∑ i, ν.αr s ω i with hφdef
  set u : ℝ → ℝ := fun s => sigSq P (ν.βr s ω) with hudef
  set cs : ℝ → ℝ := fun s => cost P (ν.αr s ω) (ν.βr s ω) with hcsdef
  have hφ : IntervalIntegrable φ volume 0 P.T := alpha_ii P ν ω 0 P.T
  have hu : IntervalIntegrable u volume 0 P.T := pwd_u_ii P ν ω 0 P.T
  have hc : IntervalIntegrable cs volume 0 P.T := pwd_cost_ii P ν ω 0 P.T
  have hX : IntervalIntegrable (fun s => Xr P s ω) volume 0 P.T :=
    (Xr_cont P ω).intervalIntegrable _ _
  have hD : IntervalIntegrable (fun s => driftInt P ν s ω) volume 0 P.T :=
    (driftInt_cont P ν ω).intervalIntegrable _ _
  have hTφ : IntervalIntegrable (fun s => (P.T - s) * φ s) volume 0 P.T :=
    hφ.continuousOn_mul (by fun_prop)
  have hTu : IntervalIntegrable (fun s => (P.T - s) ^ 2 * u s) volume 0 P.T :=
    hu.continuousOn_mul (by fun_prop)
  have hIM : (∫ s in (0 : ℝ)..P.T, (Mc P ν (Set.projIcc 0 P.T P.hT.le s) ω - Mc P ν (t0 P) ω)) =
      (∫ s in (0 : ℝ)..P.T, Xr P s ω) - P.T * X P (t0 P) ω +
        ∫ s in (0 : ℝ)..P.T, driftInt P ν s ω := by
    have heq : Set.EqOn (fun s => Mc P ν (Set.projIcc 0 P.T P.hT.le s) ω - Mc P ν (t0 P) ω)
        (fun s => (Xr P s ω - X P (t0 P) ω) + driftInt P ν s ω) (Set.uIcc 0 P.T) := by
      intro s hs
      rw [Set.uIcc_of_le P.hT.le] at hs
      have hcoe : ((Set.projIcc 0 P.T P.hT.le s : Time P) : ℝ) = s := by
        rw [Set.projIcc_of_mem _ hs]
      have h0 : driftInt P ν ((t0 P : Time P) : ℝ) ω = 0 := by
        simp [driftInt, t0]
      simp only [Mc, Xr, hcoe, h0]
      ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add (hX.sub
      intervalIntegrable_const) hD, intervalIntegral.integral_sub hX intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hID : ∫ s in (0 : ℝ)..P.T, driftInt P ν s ω = ∫ s in (0 : ℝ)..P.T, (P.T - s) * φ s :=
    pwd_int_primitive φ P.T hφ
  have hIg : ∫ s in (0 : ℝ)..P.T, gfun P s (ν.αr s ω) (ν.βr s ω) =
      delta P * (∫ s in (0 : ℝ)..P.T, (P.T - s) * φ s) + (∫ s in (0 : ℝ)..P.T, cs s) +
        P.h / 2 * (∫ s in (0 : ℝ)..P.T, u s) +
        rho P * delta P ^ 2 / 2 * ∫ s in (0 : ℝ)..P.T, (P.T - s) ^ 2 * u s := by
    have hg : (fun s => gfun P s (ν.αr s ω) (ν.βr s ω)) = fun s =>
        delta P * ((P.T - s) * φ s) + cs s + P.h / 2 * u s +
          rho P * delta P ^ 2 / 2 * ((P.T - s) ^ 2 * u s) := by
      funext s; simp only [gfun, hφdef, hudef, hcsdef]; ring
    rw [hg, intervalIntegral.integral_add (((hTφ.const_mul _).add hc).add (hu.const_mul _))
        (hTu.const_mul _),
      intervalIntegral.integral_add ((hTφ.const_mul _).add hc) (hu.const_mul _),
      intervalIntegral.integral_add (hTφ.const_mul _) hc,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hL : ∫ s in (0 : ℝ)..P.T, (delta P * Xr P s ω - cost P (ν.αr s ω) (ν.βr s ω)) =
      delta P * (∫ s in (0 : ℝ)..P.T, Xr P s ω) - ∫ s in (0 : ℝ)..P.T, cs s := by
    rw [intervalIntegral.integral_sub (hX.const_mul _) hc, intervalIntegral.integral_const_mul]
  have hq : qvInt P ν P.T ω = ∫ s in (0 : ℝ)..P.T, u s := rfl
  rw [hL, hq, hIM, hIg, hID]
  ring
end FBX
end DemandResponse.FirstBest
end Pack_Pathwise

section Pack_Determ
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
noncomputable def pwdFm (P : Params N d) (z : ℝ) (a : Fin N → ℝ) : ℝ := (∑ i, a i) * z + c1 P a
noncomputable def pwdGv (P : Params N d) (γ : ℝ) (b : Fin d → ℝ) : ℝ := c2 P b - γ * sigSq P b
noncomputable def pwdKm (P : Params N d) : ℝ := ∑ i, P.μ i * P.Amax
noncomputable def pwdS (P : Params N d) : ℝ := ∑ j, P.σ j ^ 2
theorem pwdKm_nonneg (P : Params N d) : 0 ≤ pwdKm P :=
  Finset.sum_nonneg fun i _ => (mul_pos (P.hμ i) P.hAmax).le
theorem pwdS_nonneg (P : Params N d) : 0 ≤ pwdS P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem pwd_aHat_mem (P : Params N d) (z : ℝ) : aHat P z ∈ effortA P :=
  ((prop2_1_best_response P).1 z).1
theorem pwd_bHat_mem (P : Params N d) (γ : ℝ) : bHat P γ ∈ effortB P :=
  ((prop2_1_best_response P).2.1 γ).1
theorem pwd_Hm_eq (P : Params N d) (z : ℝ) : Hm P z = -pwdFm P z (aHat P z) := by
  have h := (prop2_1_best_response P).1 z
  unfold Hm
  congr 1
  apply IsLeast.csInf_eq
  refine ⟨⟨aHat P z, h.1, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact h.2 a ha
theorem pwd_Fm_ge (P : Params N d) (z : ℝ) {a : Fin N → ℝ} (ha : a ∈ effortA P) :
    -Hm P z ≤ pwdFm P z a := by
  rw [pwd_Hm_eq, neg_neg]
  exact ((prop2_1_best_response P).1 z).2 a ha
theorem pwd_Hv_eq (P : Params N d) (γ : ℝ) : Hv P γ = -(1 / 2) * pwdGv P γ (bHat P γ) :=
  (prop2_1_best_response P).2.2.2 γ
theorem pwd_Gv_ge (P : Params N d) (γ : ℝ) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    -2 * Hv P γ ≤ pwdGv P γ b := by
  rw [pwd_Hv_eq]
  have := ((prop2_1_best_response P).2.1 γ).2 b hb
  unfold pwdGv
  linarith
theorem pwd_gfun_split (P : Params N d) (s : ℝ) (a : Fin N → ℝ) (b : Fin d → ℝ) :
    gfun P s a b = pwdFm P (delta P * (P.T - s)) a + 1 / 2 * pwdGv P (gam P s) b := by
  unfold gfun pwdFm pwdGv cost gam
  ring
theorem pwd_mbar_eq (P : Params N d) (s : ℝ) :
    mbar P s = Hm P (delta P * (P.T - s)) + Hv P (gam P s) := rfl
theorem gfun_ge (P : Params N d) (s : ℝ) {a : Fin N → ℝ} (ha : a ∈ effortA P)
    {b : Fin d → ℝ} (hb : b ∈ effortB P) : -mbar P s ≤ gfun P s a b := by
  rw [pwd_gfun_split, pwd_mbar_eq]
  have h1 := pwd_Fm_ge P (delta P * (P.T - s)) ha
  have h2 := pwd_Gv_ge P (gam P s) hb
  linarith
theorem gfun_opt (P : Params N d) (s : ℝ) :
    gfun P s (aHat P (delta P * (P.T - s))) (bHat P (gam P s)) = -mbar P s := by
  rw [pwd_gfun_split, pwd_mbar_eq, pwd_Hm_eq, pwd_Hv_eq]
  ring
theorem pwd_Fm_shift (P : Params N d) (z z' : ℝ) {a : Fin N → ℝ} (ha : a ∈ effortA P) :
    pwdFm P z a ≤ pwdFm P z' a + pwdKm P * |z - z'| := by
  unfold pwdFm
  have h := sum_alpha_abs P ha
  have e : (∑ i, a i) * z = (∑ i, a i) * z' + (∑ i, a i) * (z - z') := by ring
  have h2 : (∑ i, a i) * (z - z') ≤ pwdKm P * |z - z'| := by
    calc (∑ i, a i) * (z - z') ≤ |(∑ i, a i) * (z - z')| := le_abs_self _
      _ = |∑ i, a i| * |z - z'| := abs_mul _ _
      _ ≤ pwdKm P * |z - z'| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
  linarith
theorem pwd_Gv_shift (P : Params N d) (γ γ' : ℝ) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    pwdGv P γ b ≤ pwdGv P γ' b + pwdS P * |γ - γ'| := by
  unfold pwdGv
  have h0 := sigSq_nonneg P hb
  have h1 := sigSq_le P hb
  have e : γ * sigSq P b = γ' * sigSq P b + (γ - γ') * sigSq P b := by ring
  have h2 : -((γ - γ') * sigSq P b) ≤ pwdS P * |γ - γ'| := by
    calc -((γ - γ') * sigSq P b) ≤ |(γ - γ') * sigSq P b| := neg_le_abs _
      _ = |γ - γ'| * sigSq P b := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ |γ - γ'| * pwdS P := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = pwdS P * |γ - γ'| := mul_comm _ _
  linarith
theorem pwd_Hm_lip (P : Params N d) (z z' : ℝ) : -Hm P z ≤ -Hm P z' + pwdKm P * |z - z'| := by
  refine le_trans (pwd_Fm_ge P z (pwd_aHat_mem P z')) ?_
  rw [pwd_Hm_eq P z', neg_neg]
  exact pwd_Fm_shift P z z' (pwd_aHat_mem P z')
theorem pwd_Hv_lip (P : Params N d) (γ γ' : ℝ) :
    -2 * Hv P γ ≤ -2 * Hv P γ' + pwdS P * |γ - γ'| := by
  refine le_trans (pwd_Gv_ge P γ (pwd_bHat_mem P γ')) ?_
  rw [pwd_Hv_eq P γ']
  have := pwd_Gv_shift P γ γ' (pwd_bHat_mem P γ')
  linarith
theorem pwd_Hm_cont (P : Params N d) : Continuous (Hm P) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨pwdKm P, pwdKm_nonneg P⟩) fun z z' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  change |Hm P z - Hm P z'| ≤ pwdKm P * |z - z'|
  rw [abs_le]
  have h1 := pwd_Hm_lip P z z'
  have h2 := pwd_Hm_lip P z' z
  rw [abs_sub_comm z' z] at h2
  constructor <;> linarith
theorem pwd_Hv_cont (P : Params N d) : Continuous (Hv P) := by
  have hS : 0 ≤ pwdS P / 2 := by have := pwdS_nonneg P; linarith
  refine (LipschitzWith.of_dist_le_mul (K := ⟨pwdS P / 2, hS⟩) fun z z' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  change |Hv P z - Hv P z'| ≤ pwdS P / 2 * |z - z'|
  rw [abs_le]
  have h1 := pwd_Hv_lip P z z'
  have h2 := pwd_Hv_lip P z' z
  rw [abs_sub_comm z' z] at h2
  constructor <;> nlinarith
theorem mbar_cont (P : Params N d) : Continuous (mbar P) := by
  have h1 : Continuous (fun s : ℝ => Hm P (delta P * (P.T - s))) :=
    (pwd_Hm_cont P).comp (by fun_prop)
  have h2 : Continuous (fun s : ℝ => Hv P (gam P s)) :=
    (pwd_Hv_cont P).comp (by unfold gam; fun_prop)
  exact h1.add h2
theorem pwd_rho_nonneg (P : Params N d) : 0 ≤ rho P := by
  unfold rho
  have := P.hr; have := P.hp
  positivity
theorem pwd_gam_lip (P : Params N d) {s s' : ℝ} (hs : s ∈ Set.Icc 0 P.T)
    (hs' : s' ∈ Set.Icc 0 P.T) :
    |gam P s - gam P s'| ≤ rho P * delta P ^ 2 * (2 * P.T) * |s - s'| := by
  have e : gam P s - gam P s' = rho P * delta P ^ 2 * ((s - s') * (2 * P.T - s - s')) := by
    unfold gam; ring
  rw [e, abs_mul (rho P * delta P ^ 2), abs_mul (s - s'),
    abs_of_nonneg (mul_nonneg (pwd_rho_nonneg P) (sq_nonneg _))]
  have h3 : |2 * P.T - s - s'| ≤ 2 * P.T := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  have h4 : 0 ≤ rho P * delta P ^ 2 := mul_nonneg (pwd_rho_nonneg P) (sq_nonneg _)
  calc rho P * delta P ^ 2 * (|s - s'| * |2 * P.T - s - s'|)
      ≤ rho P * delta P ^ 2 * (|s - s'| * (2 * P.T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) h4
    _ = rho P * delta P ^ 2 * (2 * P.T) * |s - s'| := by ring
theorem gfun_near_opt (P : Params N d) : ∃ L : ℝ, 0 ≤ L ∧ ∀ s s' : ℝ, s ∈ Set.Icc 0 P.T →
    s' ∈ Set.Icc 0 P.T →
    gfun P s (aHat P (delta P * (P.T - s'))) (bHat P (gam P s')) ≤ -mbar P s + L * |s - s'| := by
  refine ⟨2 * pwdKm P * |delta P| + pwdS P * (rho P * delta P ^ 2 * (2 * P.T)), ?_, ?_⟩
  · have := pwdKm_nonneg P; have := pwdS_nonneg P; have := pwd_rho_nonneg P; have := P.hT
    positivity
  intro s s' hs hs'
  set z := delta P * (P.T - s) with hzdef
  set z' := delta P * (P.T - s') with hz'def
  have e1 : pwdFm P z (aHat P z') ≤ -Hm P z + 2 * pwdKm P * |z - z'| := by
    have h1 := pwd_Fm_shift P z z' (pwd_aHat_mem P z')
    have h2 := pwd_Hm_lip P z' z
    rw [pwd_Hm_eq P z', neg_neg] at h2
    rw [abs_sub_comm z' z] at h2
    rw [pwd_Hm_eq P z] at h2 ⊢
    linarith
  have e2 : pwdGv P (gam P s) (bHat P (gam P s')) ≤
      -2 * Hv P (gam P s) + 2 * pwdS P * |gam P s - gam P s'| := by
    have h1 := pwd_Gv_shift P (gam P s) (gam P s') (pwd_bHat_mem P (gam P s'))
    have h2 := pwd_Hv_lip P (gam P s') (gam P s)
    rw [abs_sub_comm (gam P s') (gam P s)] at h2
    have h3 := pwd_Hv_eq P (gam P s')
    linarith
  have hz : |z - z'| = |delta P| * |s - s'| := by
    rw [hzdef, hz'def, show delta P * (P.T - s) - delta P * (P.T - s') = delta P * (s' - s) by ring,
      abs_mul, abs_sub_comm]
  have hγ := pwd_gam_lip P hs hs'
  have hS := pwdS_nonneg P
  have hγ2 := mul_le_mul_of_nonneg_left hγ hS
  rw [pwd_gfun_split, pwd_mbar_eq]
  rw [hz] at e1
  nlinarith
end FBX
end DemandResponse.FirstBest
end Pack_Determ

section Pack_Brownian
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
section BMLemmas
open LevyStochCalc.Brownian
variable {Ω' : Type} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
set_option warn.classDefReducibility false in
def bm_G (B : BrownianMotion P') (w : ℝ) : MeasurableSpace Ω' :=
  ⨆ j ∈ Set.Iic w, MeasurableSpace.comap (B.W j) inferInstance
theorem bm_G_le (B : BrownianMotion P') (w : ℝ) : bm_G B w ≤ mΩ' :=
  iSup₂_le fun j _ => (B.measurable_eval j).comap_le
theorem bm_G_mono (B : BrownianMotion P') {w w' : ℝ} (h : w ≤ w') : bm_G B w ≤ bm_G B w' :=
  iSup₂_mono' fun j hj => ⟨j, le_trans (Set.mem_Iic.1 hj) h, le_rfl⟩
theorem bm_meas_W (B : BrownianMotion P') {j w : ℝ} (h : j ≤ w) :
    Measurable[bm_G B w] (B.W j) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic w) =>
    MeasurableSpace.comap (B.W j) inferInstance) j h)
theorem bm_incr_meas (B : BrownianMotion P') (w v : ℝ) :
    Measurable (fun ω => B.W v ω - B.W w ω) :=
  (B.measurable_eval v).sub (B.measurable_eval w)
theorem bm_incr_law (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w < v) :
    P'.map (fun ω => B.W v ω - B.W w ω) = gaussianReal 0 (Real.toNNReal (v - w)) := by
  rw [B.increment_gaussian hw hwv]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ v - w)]
  rfl
theorem bm_incr_int (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) :
    ∫ ω, (B.W v ω - B.W w ω) ∂P' = 0 := by
  rcases hwv.lt_or_eq with h | h
  · have hm := bm_incr_law B hw h
    have : ∫ ω, (B.W v ω - B.W w ω) ∂P' = ∫ x, x ∂(P'.map (fun ω => B.W v ω - B.W w ω)) := by
      rw [integral_map (f := fun x : ℝ => x) (bm_incr_meas B w v).aemeasurable
        measurable_id'.aestronglyMeasurable]
    rw [this, hm, integral_id_gaussianReal]
  · subst h; simp
theorem bm_incr_sq (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) :
    ∫ ω, (B.W v ω - B.W w ω) ^ 2 ∂P' = v - w := by
  rcases hwv.lt_or_eq with h | h
  · have hm := bm_incr_law B hw h
    have : ∫ ω, (B.W v ω - B.W w ω) ^ 2 ∂P'
        = ∫ x, x ^ 2 ∂(P'.map (fun ω => B.W v ω - B.W w ω)) := by
      rw [integral_map (bm_incr_meas B w v).aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
    rw [this, hm]
    have h1 := variance_id_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal (v - w))
    rw [variance_of_integral_eq_zero aemeasurable_id (by
      have := integral_id_gaussianReal (μ := (0:ℝ)) (v := Real.toNNReal (v - w))
      simp at this ⊢)] at h1
    simp only [id] at h1
    rw [h1, Real.coe_toNNReal _ (by linarith)]
  · subst h; simp
theorem bm_incr_memLp (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) :
    MemLp (fun ω => B.W v ω - B.W w ω) 2 P' := by
  rcases hwv.lt_or_eq with h | h
  · have hm := bm_incr_law B hw h
    have h2 : MemLp id 2 (P'.map (fun ω => B.W v ω - B.W w ω)) := by
      rw [hm]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (bm_incr_meas B w v).aemeasurable).1 h2
  · subst h; simp
theorem bm_indep (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w < v)
    {Z : Ω' → ℝ} (hZ : Measurable[bm_G B w] Z) :
    IndepFun Z (fun ω => B.W v ω - B.W w ω) P' := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (B.joint_increment_independent hw hwv) hZ.comap_le
theorem bm_mean (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v)
    {Z : Ω' → ℝ} (hZ : Measurable[bm_G B w] Z) :
    ∫ ω, Z ω * (B.W v ω - B.W w ω) ∂P' = 0 := by
  rcases hwv.lt_or_eq with h | h
  · rw [(bm_indep B hw h hZ).integral_fun_mul_eq_mul_integral
      (hZ.mono (bm_G_le B w) le_rfl).aestronglyMeasurable
      (bm_incr_meas B w v).aestronglyMeasurable]
    rw [bm_incr_int B hw hwv, mul_zero]
  · subst h; simp
theorem bm_sq (B : BrownianMotion P') {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v)
    {Z : Ω' → ℝ} (hZ : Measurable[bm_G B w] Z) :
    ∫ ω, Z ω * (B.W v ω - B.W w ω) ^ 2 ∂P' = (∫ ω, Z ω ∂P') * (v - w) := by
  rcases hwv.lt_or_eq with h | h
  · have hi : IndepFun Z (fun ω => (B.W v ω - B.W w ω) ^ 2) P' :=
      (bm_indep B hw h hZ).comp measurable_id (continuous_pow 2).measurable
    rw [hi.integral_fun_mul_eq_mul_integral
      (hZ.mono (bm_G_le B w) le_rfl).aestronglyMeasurable
      ((bm_incr_meas B w v).pow_const 2).aestronglyMeasurable]
    rw [bm_incr_sq B hw hwv]
  · subst h; simp
end BMLemmas
section Cells
open LevyStochCalc.Brownian
variable {Ω' : Type} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
def bm_cl (q : ℕ → ℝ) (k : ℕ) (r : ℝ) : ℝ := max (q k) (min (q (k + 1)) r)
noncomputable def bm_N (B : BrownianMotion P') (q c : ℕ → ℝ) (K : ℕ) (r : ℝ) (ω : Ω') : ℝ :=
  ∑ k ∈ Finset.range K, c k * (B.W (min (q (k + 1)) r) ω - B.W (min (q k) r) ω)
noncomputable def bm_x (B : BrownianMotion P') (q c : ℕ → ℝ) (k : ℕ) (s t : ℝ) (ω : Ω') : ℝ :=
  c k * (B.W (bm_cl q k t) ω - B.W (bm_cl q k s) ω)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {q : ℕ → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hqm : Monotone q)
include hq0 hqm
theorem bm_cl_mono (k : ℕ) {s t : ℝ} (h : s ≤ t) : bm_cl q k s ≤ bm_cl q k t :=
  max_le_max le_rfl (min_le_min le_rfl h)
theorem bm_cl_nonneg (k : ℕ) (r : ℝ) : 0 ≤ bm_cl q k r := le_max_of_le_left (hq0 k)
theorem bm_cl_ge (k : ℕ) (r : ℝ) : q k ≤ bm_cl q k r := le_max_left _ _
theorem bm_cl_le (k : ℕ) (r : ℝ) : bm_cl q k r ≤ q (k + 1) :=
  max_le (hqm (Nat.le_succ k)) (min_le_left _ _)
theorem bm_cl_cases (k : ℕ) {s t : ℝ} (h : s ≤ t) :
    bm_cl q k s = bm_cl q k t ∨ s ≤ bm_cl q k s := by
  by_cases h' : q (k + 1) ≤ s
  · left
    simp [bm_cl, min_eq_left h', min_eq_left (h'.trans h)]
  · right
    replace h' := (not_le.mp h')
    simp only [bm_cl, min_eq_right h'.le]
    exact le_max_right _ _
theorem bm_term_eq (B : BrownianMotion P') (k : ℕ) (r : ℝ) (ω : Ω') :
    B.W (min (q (k + 1)) r) ω - B.W (min (q k) r) ω = B.W (bm_cl q k r) ω - B.W (q k) ω := by
  have hk : q k ≤ q (k + 1) := hqm (Nat.le_succ k)
  rcases le_total r (q k) with h | h
  · have h1 : min (q (k + 1)) r = r := min_eq_right (h.trans hk)
    have h2 : min (q k) r = r := min_eq_right h
    have h3 : bm_cl q k r = q k := by simp [bm_cl, h1, h]
    rw [h1, h2, h3]; simp
  · have h2 : min (q k) r = q k := min_eq_left h
    have h3 : bm_cl q k r = min (q (k + 1)) r := max_eq_right (le_min hk h)
    rw [h2, h3]
theorem bm_N_sub (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) (s t : ℝ) (ω : Ω') :
    bm_N B q c K t ω - bm_N B q c K s ω = ∑ k ∈ Finset.range K, bm_x B q c k s t ω := by
  simp only [bm_N, bm_x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bm_term_eq hq0 hqm B k t ω, bm_term_eq hq0 hqm B k s ω]
  ring
theorem bm_x_meas (B : BrownianMotion P') (c : ℕ → ℝ) (k : ℕ) {s t w : ℝ} (hst : s ≤ t)
    (hw : bm_cl q k t ≤ w) : Measurable[bm_G B w] (bm_x B q c k s t) :=
  ((bm_meas_W B hw).sub (bm_meas_W B ((bm_cl_mono hq0 hqm k hst).trans hw))).const_mul _
theorem bm_x_memLp (B : BrownianMotion P') (c : ℕ → ℝ) (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    MemLp (bm_x B q c k s t) 2 P' :=
  (bm_incr_memLp B (bm_cl_nonneg hq0 hqm k s) (bm_cl_mono hq0 hqm k hst)).const_mul _
theorem bm_N_meas (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) {r w : ℝ} (hrw : r ≤ w) :
    Measurable[bm_G B w] (bm_N B q c K r) := by
  unfold bm_N
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((bm_meas_W B ((min_le_right _ _).trans hrw)).sub
    (bm_meas_W B ((min_le_right _ _).trans hrw))).const_mul _
theorem bm_N_memLp (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) (r : ℝ) :
    MemLp (bm_N B q c K r) 2 P' := by
  have : bm_N B q c K r = fun ω => ∑ k ∈ Finset.range K,
      c k * (B.W (bm_cl q k r) ω - B.W (q k) ω) := by
    funext ω; unfold bm_N
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bm_term_eq hq0 hqm B k r ω]
  rw [this]
  refine memLp_finsetSum _ fun k _ => ?_
  exact (bm_incr_memLp B (hq0 k) (bm_cl_ge hq0 hqm k r)).const_mul _
theorem bm_x_int (B : BrownianMotion P') (c : ℕ → ℝ) (k : ℕ) {s t w : ℝ} (hst : s ≤ t)
    (hsw : s ≤ w) (Z : Ω' → ℝ) (hZ : Measurable[bm_G B w] Z)
    (hw : w ≤ bm_cl q k s ∨ bm_cl q k s = bm_cl q k t) :
    ∫ ω, Z ω * bm_x B q c k s t ω ∂P' = 0 := by
  rcases hw with hw | hw
  · have h := bm_mean B (bm_cl_nonneg hq0 hqm k s) (bm_cl_mono hq0 hqm k hst)
      (hZ.mono (bm_G_mono B hw) le_rfl)
    simp only [bm_x]
    have : (fun ω => Z ω * (c k * (B.W (bm_cl q k t) ω - B.W (bm_cl q k s) ω)))
        = fun ω => c k * (Z ω * (B.W (bm_cl q k t) ω - B.W (bm_cl q k s) ω)) := by
      funext ω; ring
    rw [this, integral_const_mul, h, mul_zero]
  · simp [bm_x, hw]
theorem bm_N_mean (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) {s t : ℝ} (hst : s ≤ t)
    (Z : Ω' → ℝ) (hZ : Measurable[bm_G B s] Z) (hZ2 : MemLp Z 2 P') :
    ∫ ω, Z ω * (bm_N B q c K t ω - bm_N B q c K s ω) ∂P' = 0 := by
  simp_rw [bm_N_sub hq0 hqm B c K s t, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun k _ => ?_
    refine bm_x_int hq0 hqm B c k hst le_rfl Z hZ ?_
    rcases bm_cl_cases hq0 hqm k hst with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro k _
    exact hZ2.integrable_mul (bm_x_memLp hq0 hqm B c k hst)
theorem bm_xx_int (B : BrownianMotion P') (c : ℕ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (Z : Ω' → ℝ) (hZ : Measurable[bm_G B s] Z) (k l : ℕ) (hkl : k < l) :
    ∫ ω, (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω ∂P' = 0 := by
  have hZ' : Measurable[bm_G B (max s (q l))] (fun ω => Z ω * bm_x B q c k s t ω) := by
    refine (hZ.mono (bm_G_mono B (le_max_left _ _)) le_rfl).mul ?_
    refine bm_x_meas hq0 hqm B c k hst ?_
    exact ((bm_cl_le hq0 hqm k t).trans (hqm hkl)).trans (le_max_right _ _)
  refine bm_x_int hq0 hqm B c l hst (le_max_left _ _) _ hZ' ?_
  rcases bm_cl_cases hq0 hqm l hst with h | h
  · exact Or.inr h
  · exact Or.inl (max_le h (bm_cl_ge hq0 hqm l s))
theorem bm_xx_diag (B : BrownianMotion P') (c : ℕ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (Z : Ω' → ℝ) (hZ : Measurable[bm_G B s] Z) (k : ℕ) :
    ∫ ω, (Z ω * bm_x B q c k s t ω) * bm_x B q c k s t ω ∂P'
      = c k ^ 2 * ((∫ ω, Z ω ∂P') * (bm_cl q k t - bm_cl q k s)) := by
  have : (fun ω => (Z ω * bm_x B q c k s t ω) * bm_x B q c k s t ω)
      = fun ω => c k ^ 2 * (Z ω * (B.W (bm_cl q k t) ω - B.W (bm_cl q k s) ω) ^ 2) := by
    funext ω; simp only [bm_x]; ring
  rw [this, integral_const_mul]
  rcases bm_cl_cases hq0 hqm k hst with h | h
  · simp [h]
  · rw [bm_sq B (bm_cl_nonneg hq0 hqm k s) (bm_cl_mono hq0 hqm k hst)
      (hZ.mono (bm_G_mono B h) le_rfl)]
theorem bm_N_sq (B : BrownianMotion P') (c : ℕ → ℝ) (K : ℕ) {s t : ℝ} (hst : s ≤ t)
    (Z : Ω' → ℝ) (hZ : Measurable[bm_G B s] Z) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * (bm_N B q c K t ω ^ 2 - bm_N B q c K s ω ^ 2) ∂P'
      = (∫ ω, Z ω ∂P') * ∑ k ∈ Finset.range K, c k ^ 2 * (bm_cl q k t - bm_cl q k s) := by
  have hZm : Measurable Z := hZ.mono (bm_G_le B s) le_rfl
  have hZinf : MemLp Z ⊤ P' := memLp_top_of_bound hZm.aestronglyMeasurable C
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC ω)
  have hZx : ∀ k, MemLp (fun ω => Z ω * bm_x B q c k s t ω) 2 P' := fun k =>
    (bm_x_memLp hq0 hqm B c k hst).mul' hZinf
  have hpt : ∀ ω, Z ω * (bm_N B q c K t ω ^ 2 - bm_N B q c K s ω ^ 2)
      = (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω)
        + 2 * ((Z ω * bm_N B q c K s ω) * (bm_N B q c K t ω - bm_N B q c K s ω)) := by
    intro ω
    have h1 : bm_N B q c K t ω ^ 2 - bm_N B q c K s ω ^ 2
        = (bm_N B q c K t ω - bm_N B q c K s ω) ^ 2
          + 2 * (bm_N B q c K s ω * (bm_N B q c K t ω - bm_N B q c K s ω)) := by ring
    have h2 : Z ω * (bm_N B q c K t ω - bm_N B q c K s ω) ^ 2
        = ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω := by
      rw [bm_N_sub hq0 hqm B c K s t ω, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h1, mul_add, h2]; ring
  simp_rw [hpt]
  have hI1 : ∀ k l, Integrable (fun ω => (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω) P' :=
    fun k l => (hZx k).integrable_mul (bm_x_memLp hq0 hqm B c l hst)
  have hZN : MemLp (fun ω => Z ω * bm_N B q c K s ω) 2 P' :=
    (bm_N_memLp hq0 hqm B c K s).mul' hZinf
  have hI2 : Integrable (fun ω => (Z ω * bm_N B q c K s ω) *
      (bm_N B q c K t ω - bm_N B q c K s ω)) P' :=
    hZN.integrable_mul ((bm_N_memLp hq0 hqm B c K t).sub (bm_N_memLp hq0 hqm B c K s))
  rw [integral_add (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI1 k l)
    (hI2.const_mul 2), integral_const_mul]
  rw [bm_N_mean hq0 hqm B c K hst (fun ω => Z ω * bm_N B q c K s ω)
    (hZ.mul (bm_N_meas hq0 hqm B c K le_rfl)) hZN, mul_zero,
    add_zero, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI1 k l]
  have hkl : ∀ k ∈ Finset.range K, ∫ ω, ∑ l ∈ Finset.range K,
      (Z ω * bm_x B q c k s t ω) * bm_x B q c l s t ω ∂P'
      = c k ^ 2 * ((∫ ω, Z ω ∂P') * (bm_cl q k t - bm_cl q k s)) := by
    intro k hk
    rw [integral_finsetSum _ fun l _ => hI1 k l]
    rw [Finset.sum_eq_single_of_mem k hk]
    · exact bm_xx_diag hq0 hqm B c hst Z hZ k
    · intro l _ hlk
      rcases lt_or_gt_of_ne hlk with h | h
      · have := bm_xx_int hq0 hqm B c hst Z hZ l k h
        rw [← this]
        congr 1; funext ω; simp only [bm_x]; ring
      · exact bm_xx_int hq0 hqm B c hst Z hZ k l h
  rw [Finset.sum_congr rfl hkl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
end Cells
section Grid
noncomputable def bm_q (P : Params N d) (n k : ℕ) : ℝ := k * P.T / 2 ^ n
theorem bm_q_nonneg (P : Params N d) (n k : ℕ) : 0 ≤ bm_q P n k := by
  unfold bm_q; have := P.hT; positivity
theorem bm_q_mono (P : Params N d) (n : ℕ) : Monotone (bm_q P n) := by
  intro i j hij
  unfold bm_q
  have := P.hT
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  gcongr
theorem bm_q_zero (P : Params N d) (n : ℕ) : bm_q P n 0 = 0 := by simp [bm_q]
theorem bm_q_last (P : Params N d) (n : ℕ) : bm_q P n (2 ^ n) = P.T := by
  unfold bm_q; push_cast; field_simp
theorem bm_cellIdx_eq (P : Params N d) (n k : ℕ) {x : ℝ} (h1 : bm_q P n k < x)
    (h2 : x ≤ bm_q P n (k + 1)) : cellIdx P.T n x = k := by
  have hT := P.hT
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  unfold bm_q at h1 h2
  have e1 : (k : ℝ) * P.T < x * 2 ^ n := (div_lt_iff₀ hp).1 h1
  have e2 : x * 2 ^ n ≤ ((k + 1 : ℕ) : ℝ) * P.T := (le_div_iff₀ hp).1 h2
  have hc : ⌈x * 2 ^ n / P.T⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [lt_div_iff₀ hT]; simpa using e1
    · rw [div_le_iff₀ hT]; exact e2
  unfold cellIdx
  rw [hc]; simp
theorem bm_clampT_coe (P : Params N d) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ P.T) :
    ((Set.projIcc 0 P.T P.hT.le x : Set.Icc (0 : ℝ) P.T) : ℝ) = x := by
    rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
theorem bm_step_int (P : Params N d) (n : ℕ) (f : ℕ → ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ P.T) :
    ∫ s in (0 : ℝ)..t, f (cellIdx P.T n (Set.projIcc 0 P.T P.hT.le s : ℝ))
      = ∑ k ∈ Finset.range (2 ^ n), f k * (min (bm_q P n (k + 1)) t - min (bm_q P n k) t) := by
  set a : ℕ → ℝ := fun k => min (bm_q P n k) t with ha
  have ha0 : a 0 = 0 := by simp [ha, bm_q_zero, ht0]
  have haN : a (2 ^ n) = t := by simp [ha, bm_q_last, htT]
  have hle : ∀ k, a k ≤ a (k + 1) := fun k =>
    min_le_min (bm_q_mono P n (Nat.le_succ k)) le_rfl
  have key : ∀ k, Set.EqOn (fun s => f (cellIdx P.T n (Set.projIcc 0 P.T P.hT.le s : ℝ))) (fun _ => f k)
      (Set.Ioc (a k) (a (k + 1))) := by
    intro k s hs
    simp only [ha, Set.mem_Ioc, le_min_iff, min_lt_iff] at hs
    obtain ⟨h1, h2, h3⟩ := hs
    have hqk : bm_q P n k < s := by
      rcases h1 with h | h
      · exact h
      · exact absurd h3 (not_le.2 h)
    have hs0 : 0 ≤ s := (bm_q_nonneg P n k).trans hqk.le
    simp only
    rw [bm_clampT_coe P hs0 (h3.trans htT), bm_cellIdx_eq P n k hqk h2]
  have hint : ∀ k < 2 ^ n, IntervalIntegrable (fun s => f (cellIdx P.T n (Set.projIcc 0 P.T P.hT.le s : ℝ)))
      MeasureTheory.volume (a k) (a (k + 1)) := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle k)]
    exact (integrableOn_const (C := f k) (by simp)).congr_fun (key k).symm measurableSet_Ioc
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_congr_ae (g := fun _ => f k)
    (Filter.Eventually.of_forall fun x hx => by
      rw [Set.uIoc_of_le (hle k)] at hx
      exact key k hx)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  simp only [ha]; ring
end Grid
section Path
open LevyStochCalc.Brownian
variable {Ω' : Type} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
def bm_bad (B : BrownianMotion P') : Set Ω' :=
  toMeasurable P' {ω | ¬ Continuous (fun t => B.W t ω)}
theorem bm_bad_meas (B : BrownianMotion P') : MeasurableSet (bm_bad B) :=
  measurableSet_toMeasurable _ _
theorem bm_bad_null (B : BrownianMotion P') : P' (bm_bad B) = 0 := by
  rw [bm_bad, measure_toMeasurable]; exact ae_iff.1 B.continuous_paths
theorem bm_cont_of_not_bad (B : BrownianMotion P') {ω : Ω'} (h : ω ∉ bm_bad B) :
    Continuous (fun t => B.W t ω) := by
  by_contra hc; exact h (subset_toMeasurable _ _ hc)
set_option warn.classDefReducibility false in
def bm_nullSigma (P' : Measure Ω') (m : MeasurableSpace Ω') : MeasurableSpace Ω' where
  MeasurableSet' := fun A => ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[P'] A'
  measurableSet_empty := ⟨∅, MeasurableSet.empty, Filter.EventuallyEq.rfl⟩
  measurableSet_compl := fun A ⟨A', h1, h2⟩ => ⟨A'ᶜ, h1.compl, h2.compl⟩
  measurableSet_iUnion := fun f hf => by
    choose g hg1 hg2 using hf
    exact ⟨⋃ i, g i, m.measurableSet_iUnion g hg1, Filter.EventuallyEq.countable_iUnion hg2⟩
theorem bm_modnull (m : MeasurableSpace Ω') (Nn : Set Ω') (hN0 : P' Nn = 0)
    (A : Set Ω') (hA : MeasurableSet[m ⊔ MeasurableSpace.generateFrom {Nn}] A) :
    ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[P'] A' := by
  have hle : m ⊔ MeasurableSpace.generateFrom {Nn} ≤ @bm_nullSigma Ω' mΩ' P' m := by
    refine sup_le (fun A hA => show ∃ A', MeasurableSet[m] A' ∧ A =ᵐ[P'] A' from
      ⟨A, hA, Filter.EventuallyEq.rfl⟩) ?_
    refine MeasurableSpace.generateFrom_le fun t ht => ?_
    rw [Set.mem_singleton_iff] at ht
    rw [ht]
    exact show ∃ A', MeasurableSet[m] A' ∧ Nn =ᵐ[P'] A' from
      ⟨∅, @MeasurableSet.empty _ m, ae_eq_empty.2 hN0⟩
  exact hle A hA
def bm_e (a : ℕ → Fin N → ℝ) (k : ℕ) : ℝ := ∑ i, a k i
noncomputable def bm_c (P : Params N d) (b : ℕ → Fin d → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (sigSq P (b k))
noncomputable def bm_cum (P : Params N d) (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), f k * (min (bm_q P n (k + 1)) t - min (bm_q P n k) t)
theorem bm_cum_cont (P : Params N d) (n : ℕ) (f : ℕ → ℝ) : Continuous (bm_cum P n f) := by
  unfold bm_cum
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    ((continuous_const.min continuous_id).sub (continuous_const.min continuous_id))
noncomputable def bm_raw (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (t : ℝ) (ω : Ω') : ℝ :=
  P.X₀ - bm_cum P n (bm_e a) t + bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω
theorem bm_raw_cont (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') {ω : Ω'} (h : ω ∉ bm_bad B) :
    Continuous (fun t : Set.Icc (0 : ℝ) P.T => bm_raw P n a b B t ω) := by
  have hc := bm_cont_of_not_bad B h
  have : Continuous (fun t : ℝ => bm_raw P n a b B t ω) := by
    unfold bm_raw bm_N
    refine (continuous_const.sub (bm_cum_cont P n _)).add ?_
    exact continuous_finsetSum _ fun k _ => continuous_const.mul
      ((hc.comp (continuous_const.min continuous_id)).sub
        (hc.comp (continuous_const.min continuous_id)))
  exact this.comp continuous_subtype_val
open Classical in
noncomputable def bm_path (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (ω : Ω') : Path P :=
  show C(Set.Icc (0 : ℝ) P.T, ℝ) from
  if h : ω ∈ bm_bad B then ContinuousMap.const _ P.X₀
  else ⟨fun t => bm_raw P n a b B t ω, bm_raw_cont P n a b B h⟩
open Classical in
theorem bm_path_apply (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (ω : Ω') (t : Set.Icc (0 : ℝ) P.T) :
    X P t (bm_path P n a b B ω) = if ω ∈ bm_bad B then P.X₀ else bm_raw P n a b B t ω := by
  unfold bm_path
  split_ifs <;> rfl
theorem bm_path_eval_meas (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (t : Set.Icc (0 : ℝ) P.T) {w : ℝ} (htw : (t : ℝ) ≤ w) :
    Measurable[bm_G B w ⊔ MeasurableSpace.generateFrom {bm_bad B}]
      (fun ω => X P t (bm_path P n a b B ω)) := by
  classical
  have e : (fun ω => X P t (bm_path P n a b B ω))
      = fun ω => if ω ∈ bm_bad B then P.X₀ else bm_raw P n a b B t ω := by
    funext ω; exact bm_path_apply P n a b B ω t
  rw [e]
  refine Measurable.ite ?_ measurable_const ?_
  · exact (le_sup_right : MeasurableSpace.generateFrom {bm_bad B} ≤ _) _
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  · have h1 : Measurable[bm_G B w] (fun ω => bm_raw P n a b B t ω) := by
      unfold bm_raw
      exact (bm_N_meas (bm_q_nonneg P n) (bm_q_mono P n) B _ _ htw).const_add _
    exact h1.mono le_sup_left le_rfl
theorem bm_sup_le (B : BrownianMotion P') (w : ℝ) :
    bm_G B w ⊔ MeasurableSpace.generateFrom {bm_bad B} ≤ mΩ' :=
  sup_le (bm_G_le B w) (MeasurableSpace.generateFrom_le fun t ht => by
    rw [Set.mem_singleton_iff] at ht; subst ht; exact bm_bad_meas B)
theorem bm_path_meas (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') : Measurable (bm_path P n a b B) := by
  refine measurable_iff_comap_le.2 ?_
  show MeasurableSpace.comap _ (⨆ t : Set.Icc (0 : ℝ) P.T,
    MeasurableSpace.comap (X P t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  exact ((bm_path_eval_meas P n a b B t le_rfl).mono (bm_sup_le B t) le_rfl).comap_le
theorem bm_path_filt (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (B : BrownianMotion P') (i : Set.Icc (0 : ℝ) P.T) :
    Measurable[bm_G B i ⊔ MeasurableSpace.generateFrom {bm_bad B}, filt P i]
      (bm_path P n a b B) := by
  refine measurable_iff_comap_le.2 ?_
  show MeasurableSpace.comap _ (⨆ (s : Set.Icc (0 : ℝ) P.T) (_ : s ≤ i),
    MeasurableSpace.comap (X P s) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun s => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hs => ?_
  rw [MeasurableSpace.comap_comp]
  exact (bm_path_eval_meas P n a b B s (Subtype.coe_le_coe.2 hs)).comap_le
theorem bm_mart (P : Params N d) (B : BrownianMotion P') (Y : Ω' → Path P) (hY : Measurable Y)
    (hYf : ∀ i : Set.Icc (0 : ℝ) P.T,
      Measurable[bm_G B i ⊔ MeasurableSpace.generateFrom {bm_bad B}, filt P i] Y)
    (F : Set.Icc (0 : ℝ) P.T → Path P → ℝ)
    (hF : ∀ t, StronglyMeasurable[filt P t] (F t))
    (G : Set.Icc (0 : ℝ) P.T → Ω' → ℝ) (hFG : ∀ t, ∀ᵐ ω ∂P', F t (Y ω) = G t ω)
    (hG : ∀ t, Integrable (G t) P')
    (hGeq : ∀ i j : Set.Icc (0 : ℝ) P.T, i ≤ j → ∀ A, MeasurableSet[bm_G B i] A →
      ∫ ω in A, G j ω ∂P' = ∫ ω in A, G i ω ∂P') :
    Martingale F (filt P) (P'.map Y) := by
  have : IsProbabilityMeasure (P'.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hFsm : ∀ t, StronglyMeasurable (F t) := fun t => (hF t).mono ((filt P).le t)
  have hFint : ∀ t, Integrable (F t) (P'.map Y) := fun t =>
    (integrable_map_measure (hFsm t).aestronglyMeasurable hY.aemeasurable).2
      ((hG t).congr (by filter_upwards [hFG t] with ω h; exact h.symm))
  refine ⟨fun t => hF t, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((filt P).le i) (hFint j)
    (fun s _ _ => (hFint i).integrableOn) ?_ (hF i).aestronglyMeasurable).symm
  intro S hS _
  have hSm : MeasurableSet S := (filt P).le i S hS
  have e1 : ∫ ω in Y ⁻¹' S, F i (Y ω) ∂P' = ∫ ω in Y ⁻¹' S, G i ω ∂P' :=
    setIntegral_congr_ae (hY hSm) (by filter_upwards [hFG i] with ω h _; exact h)
  have e2 : ∫ ω in Y ⁻¹' S, F j (Y ω) ∂P' = ∫ ω in Y ⁻¹' S, G j ω ∂P' :=
    setIntegral_congr_ae (hY hSm) (by filter_upwards [hFG j] with ω h _; exact h)
  rw [setIntegral_map hSm (hFsm i).aestronglyMeasurable hY.aemeasurable,
    setIntegral_map hSm (hFsm j).aestronglyMeasurable hY.aemeasurable, e1, e2]
  obtain ⟨A', hA', hAA⟩ := bm_modnull (bm_G B i) (bm_bad B) (bm_bad_null B) _
    (hYf i hS)
  rw [setIntegral_congr_set hAA, setIntegral_congr_set hAA]
  exact (hGeq i j hij A' hA').symm
end Path
section Adm
open LevyStochCalc.Brownian
variable {Ω' : Type} [mΩ' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
theorem bm_min_sub {q : ℕ → ℝ} (hqm : Monotone q) (k : ℕ) (r : ℝ) :
    min (q (k + 1)) r - min (q k) r = bm_cl q k r - q k := by
  have hk : q k ≤ q (k + 1) := hqm (Nat.le_succ k)
  rcases le_total r (q k) with h | h
  · rw [min_eq_right (h.trans hk), min_eq_right h]
    simp [bm_cl, min_eq_right (h.trans hk), h]
  · simp only [bm_cl]
    rw [min_eq_left h, max_eq_right (le_min hk h)]
theorem bm_alpha_int (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ effortA P) (hb : ∀ k, b k ∈ effortB P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : Path P) :
    (∫ s in (0 : ℝ)..(t : ℝ), ∑ i, (stepControl P n a b ha hb).α (Set.projIcc 0 P.T P.hT.le s) ω i)
      = bm_cum P n (bm_e a) t :=
  bm_step_int P n (bm_e a) t.2.1 t.2.2
theorem bm_qv_eq (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ effortA P) (hb : ∀ k, b k ∈ effortB P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : Path P) :
    qvInt P (stepControl P n a b ha hb) t ω = bm_cum P n (fun k => sigSq P (b k)) t :=
  bm_step_int P n (fun k => sigSq P (b k)) t.2.1 t.2.2
theorem bm_dc_eq (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ effortA P) (hb : ∀ k, b k ∈ effortB P) (t : Set.Icc (0 : ℝ) P.T) :
    Mc P (stepControl P n a b ha hb) t
      = fun ω => X P t ω - P.X₀ + bm_cum P n (bm_e a) t := by
  funext ω
  unfold Mc driftInt Control.αr
  rw [bm_alpha_int]
theorem bm_dc_path (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ effortA P) (hb : ∀ k, b k ∈ effortB P) (B : BrownianMotion P')
    (t : Set.Icc (0 : ℝ) P.T) {ω : Ω'} (h : ω ∉ bm_bad B) :
    Mc P (stepControl P n a b ha hb) t (bm_path P n a b B ω)
      = bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω := by
  rw [bm_dc_eq]
  beta_reduce
  rw [bm_path_apply, if_neg h]
  unfold bm_raw; ring
theorem bm_ae_not_bad (B : BrownianMotion P') : ∀ᵐ ω ∂P', ω ∉ bm_bad B :=
  ae_iff.2 (by simpa using bm_bad_null B)
theorem bm_setInt (A : Set Ω') (hA : MeasurableSet A) (g : Ω' → ℝ) :
    ∫ ω in A, g ω ∂P' = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * g ω ∂P' := by
  rw [← integral_indicator hA]
  congr 1; funext ω
  by_cases h : ω ∈ A <;> simp [h]
theorem bm_ind_meas (B : BrownianMotion P') {w : ℝ} {A : Set Ω'} (hA : MeasurableSet[bm_G B w] A) :
    Measurable[bm_G B w] (A.indicator (fun _ => (1 : ℝ))) :=
  measurable_const.indicator hA
theorem bm_ind_bdd (A : Set Ω') (ω : Ω') : |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
  by_cases h : ω ∈ A <;> simp [h]
theorem bm_adm (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ effortA P) (hb : ∀ k, b k ∈ effortB P) (B : BrownianMotion P') :
    Admissible P (stepControl P n a b ha hb) (P'.map (bm_path P n a b B)) := by
  have hY := bm_path_meas P n a b B
  have hq0 := bm_q_nonneg P n
  have hqm := bm_q_mono P n
  have huu : ∀ k, 0 ≤ sigSq P (b k) := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (P.hε.le.trans ((hb k) j).1)
  have hNi : ∀ t : ℝ, Integrable (bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t) P' := fun t =>
    (bm_N_memLp hq0 hqm B _ _ t).integrable (by norm_num)
  refine ⟨Measure.isProbabilityMeasure_map hY.aemeasurable, ?_, ?_, ?_⟩
  · 
    refine (ae_map_iff hY.aemeasurable
      (measurableSet_eq_fun ((X_meas_filt P (t0 P)).mono ((filt P).le _) le_rfl)
        measurable_const)).2 ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [bm_path_apply]
    split_ifs
    · rfl
    · have h0 : ((t0 P : Set.Icc (0 : ℝ) P.T) : ℝ) = 0 := rfl
      simp only [bm_raw, bm_cum, bm_N, h0]
      simp [min_eq_right (hq0 _)]
  · 
    refine bm_mart P B _ hY (bm_path_filt P n a b B) _ (fun t => ?_)
      (fun t => bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t) (fun t => ?_) (fun t => hNi t) ?_
    · change StronglyMeasurable[filt P t] (Mc P (stepControl P n a b ha hb) t)
      rw [bm_dc_eq]
      exact (((X_meas_filt P t).sub_const _).add_const _).stronglyMeasurable
    · filter_upwards [bm_ae_not_bad B] with ω h
      exact bm_dc_path P n a b ha hb B t h
    · intro i j hij A hA
      have hAm : MeasurableSet A := bm_G_le B i A hA
      have hm := bm_N_mean hq0 hqm B (bm_c P b) (2 ^ n) (Subtype.coe_le_coe.2 hij)
        (A.indicator (fun _ => (1 : ℝ))) (bm_ind_meas B hA)
        (MemLp.of_bound (measurable_const.indicator hAm).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using bm_ind_bdd A ω))
      rw [← sub_eq_zero, ← integral_sub (hNi j).integrableOn (hNi i).integrableOn,
        bm_setInt A hAm]
      exact hm
  · 
    refine bm_mart P B _ hY (bm_path_filt P n a b B) _ (fun t => ?_)
      (fun t ω => bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω ^ 2
        - bm_cum P n (fun k => sigSq P (b k)) t) (fun t => ?_)
      (fun t => ((bm_N_memLp hq0 hqm B _ _ t).integrable_sq).sub (integrable_const _)) ?_
    · have e : (fun ω => Mc P (stepControl P n a b ha hb) t ω ^ 2
          - qvInt P (stepControl P n a b ha hb) t ω)
          = fun ω => (X P t ω - P.X₀ + bm_cum P n (bm_e a) t) ^ 2
            - bm_cum P n (fun k => sigSq P (b k)) t := by
        funext ω; rw [bm_dc_eq, bm_qv_eq]
      change StronglyMeasurable[filt P t] (fun ω => Mc P (stepControl P n a b ha hb) t ω ^ 2
          - qvInt P (stepControl P n a b ha hb) t ω)
      rw [e]
      exact ((((X_meas_filt P t).sub_const _).add_const _).pow_const 2
        |>.sub_const _).stronglyMeasurable
    · filter_upwards [bm_ae_not_bad B] with ω h
      show Mc P (stepControl P n a b ha hb) t (bm_path P n a b B ω) ^ 2
          - qvInt P (stepControl P n a b ha hb) t (bm_path P n a b B ω) = _
      rw [bm_dc_path P n a b ha hb B t h, bm_qv_eq]
    · intro i j hij A hA
      have hAm : MeasurableSet A := bm_G_le B i A hA
      have hsq := bm_N_sq hq0 hqm B (bm_c P b) (2 ^ n) (Subtype.coe_le_coe.2 hij)
        (A.indicator (fun _ => (1 : ℝ))) (bm_ind_meas B hA) 1 (bm_ind_bdd A)
      have hU : ∑ k ∈ Finset.range (2 ^ n), bm_c P b k ^ 2
          * (bm_cl (bm_q P n) k j - bm_cl (bm_q P n) k i)
          = bm_cum P n (fun k => sigSq P (b k)) j
            - bm_cum P n (fun k => sigSq P (b k)) i := by
        unfold bm_cum
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [bm_c, Real.sq_sqrt (huu k), bm_min_sub hqm k j, bm_min_sub hqm k i]
        ring
      have hone : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P' = P'.real A :=
        integral_indicator_one hAm
      rw [hU, hone] at hsq
      have hI : ∀ t : ℝ, Integrable (fun ω => bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω ^ 2) P' :=
        fun t => (bm_N_memLp hq0 hqm B _ _ t).integrable_sq
      have key : ∀ t : ℝ, ∫ ω in A, (bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω ^ 2
          - bm_cum P n (fun k => sigSq P (b k)) t) ∂P'
          = ∫ ω in A, bm_N B (bm_q P n) (bm_c P b) (2 ^ n) t ω ^ 2 ∂P'
            - P'.real A * bm_cum P n (fun k => sigSq P (b k)) t := fun t => by
        rw [integral_sub (hI t).integrableOn (integrable_const _).integrableOn,
          setIntegral_const, smul_eq_mul]
      have hdiff : ∫ ω in A, bm_N B (bm_q P n) (bm_c P b) (2 ^ n) j ω ^ 2 ∂P'
          - ∫ ω in A, bm_N B (bm_q P n) (bm_c P b) (2 ^ n) i ω ^ 2 ∂P'
          = P'.real A * (bm_cum P n (fun k => sigSq P (b k)) j
            - bm_cum P n (fun k => sigSq P (b k)) i) := by
        rw [← integral_sub (hI j).integrableOn (hI i).integrableOn, bm_setInt A hAm]
        exact hsq
      rw [key j, key i]
      linarith
end Adm
theorem exists_adm_step (P : Params N d) (n : ℕ) (a : ℕ → Fin N → ℝ) (b : ℕ → Fin d → ℝ)
    (ha : ∀ k, a k ∈ effortA P) (hb : ∀ k, b k ∈ effortB P) :
    ∃ Q : Measure (Path P), Admissible P (stepControl P n a b ha hb) Q := by
  obtain ⟨Ω', mΩ', P', hP', ⟨B⟩⟩ := LevyStochCalc.Brownian.BrownianMotion.exists_readable.{0}
  exact ⟨_, bm_adm P n a b ha hb B⟩
end FBX
end DemandResponse.FirstBest
end Pack_Brownian

section Pack_Upper
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
theorem ulmU_rho_pos (P : Params N d) : 0 < rho P := by
  unfold rho
  have := P.hr
  have := P.hp
  positivity
theorem ulmU_c1_bounds (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ effortA P) :
    0 ≤ c1 P a ∧ c1 P a ≤ (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 := by
  unfold c1
  constructor
  · exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (P.hμ i).le)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    rw [div_le_iff₀ (P.hμ i)]
    have h1 := (ha i).1
    have h2 := (ha i).2
    calc a i ^ 2 ≤ (P.μ i * P.Amax) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = P.μ i * P.Amax ^ 2 * P.μ i := by ring
theorem ulmU_c2_bounds (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    0 ≤ c2 P b ∧ c2 P b ≤ ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹ := by
  unfold c2
  have key : ∀ j, 0 ≤ (b j)⁻¹ - 1 ∧ (b j)⁻¹ - 1 ≤ P.ε⁻¹ := by
    intro j
    have h1 := (hb j).1
    have h2 := (hb j).2
    have hbpos : 0 < b j := lt_of_lt_of_le P.hε h1
    have hεi : 0 < P.ε⁻¹ := inv_pos.mpr P.hε
    constructor
    · have : 1 ≤ (b j)⁻¹ := (one_le_inv₀ hbpos).mpr h2
      linarith
    · have : (b j)⁻¹ ≤ P.ε⁻¹ := inv_anti₀ P.hε h1
      linarith
  have hc : ∀ j, 0 ≤ P.σ j ^ 2 / P.lam j := fun j => div_nonneg (sq_nonneg _) (P.hlam j).le
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (key j).1
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (key j).2 (hc j)
noncomputable def ulmUK (P : Params N d) : ℝ :=
  |delta P| * P.T * ∑ i, P.μ i * P.Amax + (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 +
    (1 / 2) * ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹ +
    (P.h / 2 + rho P * delta P ^ 2 * P.T ^ 2 / 2) * ∑ j, P.σ j ^ 2
theorem ulmU_gfun_bdd (P : Params N d) {s : ℝ} (hs : s ∈ Set.Icc 0 P.T)
    {a : Fin N → ℝ} (ha : a ∈ effortA P) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    |gfun P s a b| ≤ ulmUK P := by
  have hA := sum_alpha_abs P ha
  have hc1 := ulmU_c1_bounds P ha
  have hc2 := ulmU_c2_bounds P hb
  have hs0 := sigSq_nonneg P hb
  have hs1 := sigSq_le P hb
  have hρ := ulmU_rho_pos P
  have hts : |P.T - s| ≤ P.T := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hts2 : (P.T - s) ^ 2 ≤ P.T ^ 2 := by
    have h0 : 0 ≤ P.T - s := by linarith [hs.2]
    nlinarith [hs.1, hs.2]
  have h1 : |delta P * (P.T - s) * (∑ i, a i)| ≤ |delta P| * P.T * ∑ i, P.μ i * P.Amax := by
    rw [abs_mul, abs_mul]
    have := P.hT
    gcongr
  have hY0 : 0 ≤ P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2 := by
    have := P.hh
    positivity
  have hY1 : P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2 ≤
      P.h / 2 + rho P * delta P ^ 2 * P.T ^ 2 / 2 := by
    have : rho P * delta P ^ 2 * (P.T - s) ^ 2 ≤ rho P * delta P ^ 2 * P.T ^ 2 :=
      mul_le_mul_of_nonneg_left hts2 (by positivity)
    linarith
  have hYS : (P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2) * sigSq P b ≤
      (P.h / 2 + rho P * delta P ^ 2 * P.T ^ 2 / 2) * ∑ j, P.σ j ^ 2 :=
    mul_le_mul hY1 hs1 hs0 (le_trans hY0 hY1)
  have hYS0 : 0 ≤ (P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2) * sigSq P b :=
    mul_nonneg hY0 hs0
  have hg : gfun P s a b = delta P * (P.T - s) * (∑ i, a i) + c1 P a + (1 / 2) * c2 P b +
      (P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2) * sigSq P b := by
    unfold gfun cost; ring
  rw [hg, abs_le]
  rw [abs_le] at h1
  unfold ulmUK
  constructor <;> nlinarith [h1.1, h1.2, hc1.1, hc1.2, hc2.1, hc2.2, hYS, hYS0]
theorem ulmU_gfun_meas (P : Params N d) :
    Measurable (fun x : ℝ × (Fin N → ℝ) × (Fin d → ℝ) => gfun P x.1 x.2.1 x.2.2) := by
  unfold gfun cost c1 c2 sigSq
  fun_prop
theorem ulmU_gfun_ii (P : Params N d) {g : ℝ → Fin N → ℝ} {k : ℝ → Fin d → ℝ}
    (hg : Measurable g) (hk : Measurable k) (hgA : ∀ s, g s ∈ effortA P)
    (hkB : ∀ s, k s ∈ effortB P) :
    IntervalIntegrable (fun s => gfun P s (g s) (k s)) volume 0 P.T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le P.hT.le]
  refine Measure.integrableOn_of_bounded (M := ulmUK P) (by simp) ?_ ?_
  · exact ((ulmU_gfun_meas P).comp (measurable_id.prodMk (hg.prodMk hk))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs]
    exact ulmU_gfun_bdd P hs (hgA s) (hkB s)
theorem ulmU_gfun_ii_ctrl (P : Params N d) (ν : Control P) (ω : Path P) :
    IntervalIntegrable (fun s => gfun P s (ν.αr s ω) (ν.βr s ω)) volume 0 P.T :=
  ulmU_gfun_ii P (prog_section (𝓕 := filt P) P.hT.le ν.α_prog ω)
    (prog_section (𝓕 := filt P) P.hT.le ν.β_prog ω) (fun _ => ν.α_mem _ _) (fun _ => ν.β_mem _ _)
noncomputable def ulmUZ (P : Params N d) (ν : Control P) (ω : Path P) : ℝ :=
  -(rho P * delta P) *
      (∫ s in (0 : ℝ)..P.T, (Mc P ν (Set.projIcc 0 P.T P.hT.le s) ω - Mc P ν (t0 P) ω)) -
    (rho P * delta P) ^ 2 / 2 * ∫ s in (0 : ℝ)..P.T, (P.T - s) ^ 2 * sigSq P (ν.βr s ω)
theorem ulmU_Z_one (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (ulmUZ P ν ω)) ∂Q = 1 := by
  have := h.isProb
  exact DRF.MD.expmart_lin (mdOf P ν Q h) (rho P * delta P)
theorem ulmU_lower_exp (P : Params N d) (ν : Control P) (ω : Path P)
    (hω : X P (t0 P) ω = P.X₀) :
    -rho P * vbarA6 P 0 P.X₀ ≤
      -(rho P * delta P * P.T * X P (t0 P) ω) +
        rho P * ∫ s in (0 : ℝ)..P.T, gfun P s (ν.αr s ω) (ν.βr s ω) := by
  rw [hω]
  have hint_m : IntervalIntegrable (mbar P) volume 0 P.T :=
    (mbar_cont P).intervalIntegrable _ _
  have hmono : ∫ s in (0 : ℝ)..P.T, -mbar P s ≤
      ∫ s in (0 : ℝ)..P.T, gfun P s (ν.αr s ω) (ν.βr s ω) :=
    intervalIntegral.integral_mono_on P.hT.le hint_m.neg (ulmU_gfun_ii_ctrl P ν ω)
      (fun s _ => gfun_ge P s (ν.α_mem _ _) (ν.β_mem _ _))
  rw [intervalIntegral.integral_neg] at hmono
  have hρ := ulmU_rho_pos P
  have := mul_le_mul_of_nonneg_left hmono hρ.le
  unfold vbarA6
  simp only [sub_zero]
  linarith
theorem upper_pair (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) :
    ENNReal.ofReal (Real.exp (-rho P * vbarA6 P 0 P.X₀)) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-rho P *
        ((∫ s in (0 : ℝ)..P.T, (delta P * Xr P s ω - cost P (ν.αr s ω) (ν.βr s ω))) -
          P.h / 2 * qvInt P ν P.T ω))) ∂Q := by
  have hZ := ulmU_Z_one P ν Q h
  have hae : ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (ulmUZ P ν ω)) *
      ENNReal.ofReal (Real.exp (-rho P * vbarA6 P 0 P.X₀)) ≤
      ENNReal.ofReal (Real.exp (-rho P *
        ((∫ s in (0 : ℝ)..P.T, (delta P * Xr P s ω - cost P (ν.αr s ω) (ν.βr s ω))) -
          P.h / 2 * qvInt P ν P.T ω))) := by
    filter_upwards [h.init] with ω hω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [gamma_identity P ν ω]
    have := ulmU_lower_exp P ν ω hω
    unfold ulmUZ at *
    linarith
  calc ENNReal.ofReal (Real.exp (-rho P * vbarA6 P 0 P.X₀))
      = (∫⁻ ω, ENNReal.ofReal (Real.exp (ulmUZ P ν ω)) ∂Q) *
          ENNReal.ofReal (Real.exp (-rho P * vbarA6 P 0 P.X₀)) := by rw [hZ, one_mul]
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (ulmUZ P ν ω)) *
          ENNReal.ofReal (Real.exp (-rho P * vbarA6 P 0 P.X₀)) ∂Q :=
        (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := lintegral_mono_ae hae
end FBX
end DemandResponse.FirstBest
end Pack_Upper

section Pack_Lower
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
theorem ulmL_rho_pos (P : Params N d) : 0 < rho P := by
  unfold rho
  have := P.hr
  have := P.hp
  positivity
theorem ulmL_c1_bounds (P : Params N d) {a : Fin N → ℝ} (ha : a ∈ effortA P) :
    0 ≤ c1 P a ∧ c1 P a ≤ (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 := by
  unfold c1
  constructor
  · exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (P.hμ i).le)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    rw [div_le_iff₀ (P.hμ i)]
    have h1 := (ha i).1
    have h2 := (ha i).2
    calc a i ^ 2 ≤ (P.μ i * P.Amax) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = P.μ i * P.Amax ^ 2 * P.μ i := by ring
theorem ulmL_c2_bounds (P : Params N d) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    0 ≤ c2 P b ∧ c2 P b ≤ ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹ := by
  unfold c2
  have key : ∀ j, 0 ≤ (b j)⁻¹ - 1 ∧ (b j)⁻¹ - 1 ≤ P.ε⁻¹ := by
    intro j
    have h1 := (hb j).1
    have h2 := (hb j).2
    have hbpos : 0 < b j := lt_of_lt_of_le P.hε h1
    have hεi : 0 < P.ε⁻¹ := inv_pos.mpr P.hε
    constructor
    · have : 1 ≤ (b j)⁻¹ := (one_le_inv₀ hbpos).mpr h2
      linarith
    · have : (b j)⁻¹ ≤ P.ε⁻¹ := inv_anti₀ P.hε h1
      linarith
  have hc : ∀ j, 0 ≤ P.σ j ^ 2 / P.lam j := fun j => div_nonneg (sq_nonneg _) (P.hlam j).le
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (key j).1
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (key j).2 (hc j)
noncomputable def ulmLK (P : Params N d) : ℝ :=
  |delta P| * P.T * ∑ i, P.μ i * P.Amax + (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 +
    (1 / 2) * ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹ +
    (P.h / 2 + rho P * delta P ^ 2 * P.T ^ 2 / 2) * ∑ j, P.σ j ^ 2
theorem ulmL_gfun_bdd (P : Params N d) {s : ℝ} (hs : s ∈ Set.Icc 0 P.T)
    {a : Fin N → ℝ} (ha : a ∈ effortA P) {b : Fin d → ℝ} (hb : b ∈ effortB P) :
    |gfun P s a b| ≤ ulmLK P := by
  have hA := sum_alpha_abs P ha
  have hc1 := ulmL_c1_bounds P ha
  have hc2 := ulmL_c2_bounds P hb
  have hs0 := sigSq_nonneg P hb
  have hs1 := sigSq_le P hb
  have hρ := ulmL_rho_pos P
  have hts : |P.T - s| ≤ P.T := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hts2 : (P.T - s) ^ 2 ≤ P.T ^ 2 := by
    have h0 : 0 ≤ P.T - s := by linarith [hs.2]
    nlinarith [hs.1, hs.2]
  have h1 : |delta P * (P.T - s) * (∑ i, a i)| ≤ |delta P| * P.T * ∑ i, P.μ i * P.Amax := by
    rw [abs_mul, abs_mul]
    have := P.hT
    gcongr
  have hY0 : 0 ≤ P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2 := by
    have := P.hh
    positivity
  have hY1 : P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2 ≤
      P.h / 2 + rho P * delta P ^ 2 * P.T ^ 2 / 2 := by
    have : rho P * delta P ^ 2 * (P.T - s) ^ 2 ≤ rho P * delta P ^ 2 * P.T ^ 2 :=
      mul_le_mul_of_nonneg_left hts2 (by positivity)
    linarith
  have hYS : (P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2) * sigSq P b ≤
      (P.h / 2 + rho P * delta P ^ 2 * P.T ^ 2 / 2) * ∑ j, P.σ j ^ 2 :=
    mul_le_mul hY1 hs1 hs0 (le_trans hY0 hY1)
  have hYS0 : 0 ≤ (P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2) * sigSq P b :=
    mul_nonneg hY0 hs0
  have hg : gfun P s a b = delta P * (P.T - s) * (∑ i, a i) + c1 P a + (1 / 2) * c2 P b +
      (P.h / 2 + rho P * delta P ^ 2 * (P.T - s) ^ 2 / 2) * sigSq P b := by
    unfold gfun cost; ring
  rw [hg, abs_le]
  rw [abs_le] at h1
  unfold ulmLK
  constructor <;> nlinarith [h1.1, h1.2, hc1.1, hc1.2, hc2.1, hc2.2, hYS, hYS0]
theorem ulmL_gfun_meas (P : Params N d) :
    Measurable (fun x : ℝ × (Fin N → ℝ) × (Fin d → ℝ) => gfun P x.1 x.2.1 x.2.2) := by
  unfold gfun cost c1 c2 sigSq
  fun_prop
theorem ulmL_gfun_ii (P : Params N d) {g : ℝ → Fin N → ℝ} {k : ℝ → Fin d → ℝ}
    (hg : Measurable g) (hk : Measurable k) (hgA : ∀ s, g s ∈ effortA P)
    (hkB : ∀ s, k s ∈ effortB P) :
    IntervalIntegrable (fun s => gfun P s (g s) (k s)) volume 0 P.T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le P.hT.le]
  refine Measure.integrableOn_of_bounded (M := ulmLK P) (by simp) ?_ ?_
  · exact ((ulmL_gfun_meas P).comp (measurable_id.prodMk (hg.prodMk hk))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs]
    exact ulmL_gfun_bdd P hs (hgA s) (hkB s)
theorem ulmL_gfun_ii_ctrl (P : Params N d) (ν : Control P) (ω : Path P) :
    IntervalIntegrable (fun s => gfun P s (ν.αr s ω) (ν.βr s ω)) volume 0 P.T :=
  ulmL_gfun_ii P (prog_section (𝓕 := filt P) P.hT.le ν.α_prog ω)
    (prog_section (𝓕 := filt P) P.hT.le ν.β_prog ω) (fun _ => ν.α_mem _ _) (fun _ => ν.β_mem _ _)
noncomputable def ulmLZ (P : Params N d) (ν : Control P) (ω : Path P) : ℝ :=
  -(rho P * delta P) *
      (∫ s in (0 : ℝ)..P.T, (Mc P ν (Set.projIcc 0 P.T P.hT.le s) ω - Mc P ν (t0 P) ω)) -
    (rho P * delta P) ^ 2 / 2 * ∫ s in (0 : ℝ)..P.T, (P.T - s) ^ 2 * sigSq P (ν.βr s ω)
theorem ulmL_Z_one (P : Params N d) (ν : Control P) (Q : Measure (Path P))
    (h : Admissible P ν Q) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (ulmLZ P ν ω)) ∂Q = 1 := by
  have := h.isProb
  exact DRF.MD.expmart_lin (mdOf P ν Q h) (rho P * delta P)
theorem ulmL_lower_exp (P : Params N d) (ν : Control P) (ω : Path P)
    (hω : X P (t0 P) ω = P.X₀) :
    -rho P * vbarA6 P 0 P.X₀ ≤
      -(rho P * delta P * P.T * X P (t0 P) ω) +
        rho P * ∫ s in (0 : ℝ)..P.T, gfun P s (ν.αr s ω) (ν.βr s ω) := by
  rw [hω]
  have hint_m : IntervalIntegrable (mbar P) volume 0 P.T :=
    (mbar_cont P).intervalIntegrable _ _
  have hmono : ∫ s in (0 : ℝ)..P.T, -mbar P s ≤
      ∫ s in (0 : ℝ)..P.T, gfun P s (ν.αr s ω) (ν.βr s ω) :=
    intervalIntegral.integral_mono_on P.hT.le hint_m.neg (ulmL_gfun_ii_ctrl P ν ω)
      (fun s _ => gfun_ge P s (ν.α_mem _ _) (ν.β_mem _ _))
  rw [intervalIntegral.integral_neg] at hmono
  have hρ := ulmL_rho_pos P
  have := mul_le_mul_of_nonneg_left hmono hρ.le
  unfold vbarA6
  simp only [sub_zero]
  linarith
theorem ulmL_cell (P : Params N d) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 P.T) :
    0 ≤ (cellIdx P.T n s : ℝ) * P.T / 2 ^ n ∧ (cellIdx P.T n s : ℝ) * P.T / 2 ^ n ≤ s ∧
      s - (cellIdx P.T n s : ℝ) * P.T / 2 ^ n ≤ P.T / 2 ^ n := by
  have hT := P.hT
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  unfold cellIdx
  have hx0 : 0 ≤ s * 2 ^ n / P.T := by have := hs.1; positivity
  have hs_eq : s = (s * 2 ^ n / P.T) * P.T / 2 ^ n := by field_simp
  generalize s * 2 ^ n / P.T = x at hx0 hs_eq
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · subst h0
    have hs0 : s = 0 := by rw [hs_eq]; simp
    subst hs0
    simp only [Nat.ceil_zero, zero_tsub, Nat.cast_zero, zero_mul, zero_div, le_refl, sub_zero,
      true_and]
    positivity
  · have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1]; simp
    rw [hcast]
    have hlt := Nat.ceil_lt_add_one hx0
    have hle := Nat.le_ceil x
    have hc1' : (1 : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hc1
    refine ⟨?_, ?_, ?_⟩
    · exact div_nonneg (mul_nonneg (by linarith) hT.le) h2.le
    · rw [hs_eq]
      apply div_le_div_of_nonneg_right _ h2.le
      apply mul_le_mul_of_nonneg_right _ hT.le
      linarith
    · rw [hs_eq, ← sub_div]
      apply div_le_div_of_nonneg_right _ h2.le
      nlinarith [mul_le_mul_of_nonneg_right hle hT.le]
noncomputable def ulmLt (P : Params N d) (n k : ℕ) : ℝ := (k : ℝ) * P.T / 2 ^ n
noncomputable def ulmLa (P : Params N d) (n : ℕ) (k : ℕ) : Fin N → ℝ :=
  aHat P (delta P * (P.T - ulmLt P n k))
noncomputable def ulmLb (P : Params N d) (n : ℕ) (k : ℕ) : Fin d → ℝ :=
  bHat P (gam P (ulmLt P n k))
theorem ulmL_a_mem (P : Params N d) (n k : ℕ) : ulmLa P n k ∈ effortA P :=
  ((prop2_1_best_response P).1 _).1
theorem ulmL_b_mem (P : Params N d) (n k : ℕ) : ulmLb P n k ∈ effortB P :=
  ((prop2_1_best_response P).2.1 _).1
noncomputable def ulmLg (P : Params N d) (n : ℕ) (s : ℝ) : ℝ :=
  gfun P s (ulmLa P n (cellIdx P.T n (Set.projIcc 0 P.T P.hT.le s)))
    (ulmLb P n (cellIdx P.T n (Set.projIcc 0 P.T P.hT.le s)))
theorem ulmL_g_ii (P : Params N d) (n : ℕ) :
    IntervalIntegrable (ulmLg P n) volume 0 P.T := by
  have hc : Measurable (fun s : ℝ => cellIdx P.T n (Set.projIcc 0 P.T P.hT.le s)) :=
    (measurable_cellIdx P.T n).comp (continuous_subtype_val.comp continuous_projIcc).measurable
  exact ulmL_gfun_ii P ((measurable_from_nat (f := ulmLa P n)).comp hc)
    ((measurable_from_nat (f := ulmLb P n)).comp hc) (fun _ => ulmL_a_mem P n _)
    (fun _ => ulmL_b_mem P n _)
theorem ulmL_g_int_le (P : Params N d) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ s s' : ℝ, s ∈ Set.Icc 0 P.T → s' ∈ Set.Icc 0 P.T →
      gfun P s (aHat P (delta P * (P.T - s'))) (bHat P (gam P s')) ≤ -mbar P s + L * |s - s'|)
    (n : ℕ) :
    ∫ s in (0 : ℝ)..P.T, ulmLg P n s ≤
      -(∫ s in (0 : ℝ)..P.T, mbar P s) + L * (P.T / 2 ^ n) * P.T := by
  have hint_m : IntervalIntegrable (mbar P) volume 0 P.T :=
    (mbar_cont P).intervalIntegrable _ _
  have hmono : ∫ s in (0 : ℝ)..P.T, ulmLg P n s ≤
      ∫ s in (0 : ℝ)..P.T, (-mbar P s + L * (P.T / 2 ^ n)) := by
    refine intervalIntegral.integral_mono_on P.hT.le (ulmL_g_ii P n)
      (hint_m.neg.add intervalIntegrable_const) (fun s hs => ?_)
    have hp : ((Set.projIcc 0 P.T P.hT.le s : Set.Icc (0 : ℝ) P.T) : ℝ) = s := by
      rw [Set.projIcc_of_mem P.hT.le hs]
    obtain ⟨c0, c1, c2⟩ := ulmL_cell P n hs
    have hmem : (cellIdx P.T n s : ℝ) * P.T / 2 ^ n ∈ Set.Icc 0 P.T :=
      ⟨c0, le_trans c1 hs.2⟩
    have key := hL s _ hs hmem
    have habs : |s - (cellIdx P.T n s : ℝ) * P.T / 2 ^ n| ≤ P.T / 2 ^ n := by
      rw [abs_of_nonneg (by linarith)]; exact c2
    unfold ulmLg ulmLa ulmLb ulmLt
    rw [hp]
    calc _ ≤ -mbar P s + L * |s - (cellIdx P.T n s : ℝ) * P.T / 2 ^ n| := key
      _ ≤ -mbar P s + L * (P.T / 2 ^ n) := by gcongr
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (f := fun s => -mbar P s) (g := fun _ => L * (P.T / 2 ^ n))
    hint_m.neg intervalIntegrable_const,
    intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul]
  ring
theorem ulmL_value (P : Params N d) (n : ℕ) (Q : Measure (Path P))
    (h : Admissible P (stepControl P n (ulmLa P n) (ulmLb P n) (ulmL_a_mem P n)
      (ulmL_b_mem P n)) Q) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-rho P *
        ((∫ s in (0 : ℝ)..P.T, (delta P * Xr P s ω -
          cost P ((stepControl P n (ulmLa P n) (ulmLb P n) (ulmL_a_mem P n)
            (ulmL_b_mem P n)).αr s ω)
            ((stepControl P n (ulmLa P n) (ulmLb P n) (ulmL_a_mem P n) (ulmL_b_mem P n)).βr s ω))) -
          P.h / 2 * qvInt P (stepControl P n (ulmLa P n) (ulmLb P n) (ulmL_a_mem P n)
            (ulmL_b_mem P n)) P.T ω))) ∂Q =
      ENNReal.ofReal (Real.exp (-(rho P * delta P * P.T * P.X₀) +
        rho P * ∫ s in (0 : ℝ)..P.T, ulmLg P n s)) := by
  set ν := stepControl P n (ulmLa P n) (ulmLb P n) (ulmL_a_mem P n) (ulmL_b_mem P n)
  have hZ := ulmL_Z_one P ν Q h
  have hae : ∀ᵐ ω ∂Q, ENNReal.ofReal (Real.exp (-rho P *
        ((∫ s in (0 : ℝ)..P.T, (delta P * Xr P s ω - cost P (ν.αr s ω) (ν.βr s ω))) -
          P.h / 2 * qvInt P ν P.T ω))) =
      ENNReal.ofReal (Real.exp (ulmLZ P ν ω)) *
        ENNReal.ofReal (Real.exp (-(rho P * delta P * P.T * P.X₀) +
          rho P * ∫ s in (0 : ℝ)..P.T, ulmLg P n s)) := by
    filter_upwards [h.init] with ω hω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, gamma_identity P ν ω, hω]
    rfl
  rw [lintegral_congr_ae hae, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hZ, one_mul]
theorem lower_bound (P : Params N d) :
    ((-Real.exp (-rho P * vbarA6 P 0 P.X₀) : ℝ) : EReal) ≤ Vbar P := by
  obtain ⟨L, hL0, hL⟩ := gfun_near_opt P
  have hρ := ulmL_rho_pos P
  set w0 := -rho P * vbarA6 P 0 P.X₀ with hw0
  set K := rho P * L * P.T * P.T with hK
  have hn : ∀ n : ℕ, ((-Real.exp (w0 + K * (1 / 2 : ℝ) ^ n) : ℝ) : EReal) ≤ Vbar P := by
    intro n
    obtain ⟨Q, hQ⟩ := exists_adm_step P n (ulmLa P n) (ulmLb P n) (ulmL_a_mem P n)
      (ulmL_b_mem P n)
    set ν := stepControl P n (ulmLa P n) (ulmLb P n) (ulmL_a_mem P n) (ulmL_b_mem P n)
    have hmem : (-(((∫⁻ ω, ENNReal.ofReal (Real.exp (-rho P *
        ((∫ s in (0 : ℝ)..P.T, (delta P * Xr P s ω - cost P (ν.αr s ω) (ν.βr s ω))) -
          P.h / 2 * qvInt P ν P.T ω))) ∂Q) : ENNReal) : EReal)) ≤ Vbar P :=
      le_sSup ⟨ν, Q, hQ, rfl⟩
    rw [ulmL_value P n Q hQ, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le,
      ← EReal.coe_neg] at hmem
    refine le_trans ?_ hmem
    apply EReal.coe_le_coe_iff.mpr
    apply neg_le_neg
    apply Real.exp_le_exp.mpr
    have hI := ulmL_g_int_le P hL0 hL n
    have hpow : P.T / 2 ^ n = P.T * (1 / 2 : ℝ) ^ n := by
      rw [one_div_pow]; ring
    rw [hpow] at hI
    have := mul_le_mul_of_nonneg_left hI hρ.le
    rw [hw0, hK]
    unfold vbarA6
    simp only [sub_zero]
    nlinarith [this]
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : Continuous (fun x : ℝ => ((-Real.exp (w0 + K * x) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp
      ((Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))).neg)
  have h2 := (hc.tendsto 0).comp h1
  simp only [mul_zero, add_zero] at h2
  exact le_of_tendsto' h2 hn
end FBX
end DemandResponse.FirstBest
end Pack_Lower

section Pack_Main
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.FirstBest
namespace FBX
variable {N d : ℕ}
theorem propA3_main (P : Params N d) :
    Vbar P = ((-Real.exp (-rho P * vbarA6 P 0 P.X₀) : ℝ) : EReal) := by
  refine le_antisymm ?_ (lower_bound P)
  refine sSup_le ?_
  rintro v ⟨ν, Q, hQ, rfl⟩
  have hI := upper_pair P ν Q hQ
  refine (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hI)).trans
    (le_of_eq ?_)
  rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le, EReal.coe_neg]
end FBX
end DemandResponse.FirstBest
end Pack_Main

open DemandResponse.FirstBest in
theorem solution {N d : ℕ} (P : Params N d) :
    Vbar P = ((-Real.exp (-rho P * vbarA6 P 0 P.X₀) : ℝ) : EReal) :=
  DemandResponse.FirstBest.FBX.propA3_main P
