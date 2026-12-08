-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_cash_predecessor_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:47:59.715482+00:00
-- url     : https://prove2.me/submissions/210d675e-dbed-497b-ab4a-8f18e6cab9b0

import Theorems.hex_a4.hex_be.Thm_LoeffenRenaud2010_Bridges_actual_dividend_stieltjes_cell_mass
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_87.hex_f6.Thm_LoeffenRenaud2010_Bridges_right_endpoint_discounted_cell_sandwich
import Theorems.hex_e6.hex_db.Thm_LoeffenRenaud2010_Bridges_endpoint_discount_partition_total
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (w : Ω)
    (q h : ℝ) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0)
    (k : ℕ) (hstep : ∀ i < k, (u (i+1):ℝ)-(u i:ℝ) ≤ h) :
    let μ := dividendMeasure D w
    let V := ∫⁻ t in Icc (0:ℝ) (u k:ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂μ
    let C := rightLimit D 0 w+∑ i ∈ Finset.range k,
      Real.exp (-q*(u (i+1):ℝ))*(rightLimit D (u (i+1)) w-rightLimit D (u i) w)
    Real.exp (-q*h)*V.toReal ≤ C ∧ C ≤ V.toReal := by
  let μ := dividendMeasure D w
  let f := fun t => ENNReal.ofReal (Real.exp (-q*t))
  let Z := Icc (0:ℝ) (0:ℝ)
  let A := Ioc (0:ℝ) (u k:ℝ)
  let V := ∫⁻ t in Icc (0:ℝ) (u k:ℝ), f t ∂μ
  let I := fun i => Ioc (u i:ℝ) (u (i+1):ℝ)
  let C := fun i => ENNReal.ofReal (Real.exp (-q*(u (i+1):ℝ)))*μ (I i)
  let r := ENNReal.ofReal (Real.exp (-q*h))
  have hM : μ (Icc (0:ℝ) (u k:ℝ)) < ⊤ := by
    change μ (Icc (0:ℝ) (u k:ℝ)) < ⊤
    rw [avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD w]
    exact ENNReal.ofReal_lt_top
  have hV : V < ⊤ := by
    refine lt_of_le_of_lt ?_ hM
    rw [← mul_one (μ _),mul_comm,← Measure.restrict_apply_univ,← lintegral_const]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    simpa [f,mul_comm] using (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht.1 (neg_nonpos.mpr hq))))
  have hZ : (∫⁻ t in Z, f t ∂μ)=ENNReal.ofReal (rightLimit D 0 w) := by
    have H : ∀ t ∈ Z, f t = 1 := fun t ht => by
      have h0 : t=0 := le_antisymm ht.2 ht.1
      simp [f,h0]
    rw [setLIntegral_congr_fun measurableSet_Icc H,lintegral_const,one_mul,
      Measure.restrict_apply_univ]
    exact avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD w 0
  have hPart : (∫⁻ t in A, f t ∂μ)=∑ i ∈ Finset.range k, ∫⁻ t in I i, f t ∂μ := by
    have H := LoeffenRenaud2010.Bridges.endpoint_discount_partition_total μ f
      (fun i => (u i:ℝ)) (fun i j hij => NNReal.coe_le_coe.mpr (hu hij)) k
    simpa only [hu0,NNReal.coe_zero,I,A] using H
  have hZA : Z ∪ A = Icc (0:ℝ) (u k:ℝ) := by
    ext t
    change t ∈ Icc (0:ℝ) (0:ℝ) ∪ Ioc 0 (u k:ℝ) ↔ _
    simp only [mem_union,mem_Icc,mem_Ioc]
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans (NNReal.coe_nonneg _)⟩
      · exact ⟨h.1.le,h.2⟩
    · intro h
      by_cases ht : 0<t
      · exact Or.inr ⟨ht,h.2⟩
      · exact Or.inl ⟨h.1,not_lt.mp ht⟩
  have hd : Disjoint Z A := Set.disjoint_left.mpr (fun t hz ha => ha.1.not_ge hz.2)
  have he : V = ENNReal.ofReal (rightLimit D 0 w)+
      ∑ i ∈ Finset.range k, ∫⁻ t in I i, f t ∂μ := by
    dsimp [V]
    rw [← hZA,lintegral_union measurableSet_Ioc hd,hZ,hPart]
  have hUpper : ENNReal.ofReal (rightLimit D 0 w)+∑ i ∈ Finset.range k, C i ≤ V := by
    rw [he]
    gcongr with i hi
    exact (LoeffenRenaud2010.Bridges.right_endpoint_discounted_cell_sandwich μ q (u i:ℝ)
      (u (i+1):ℝ) h hq (NNReal.coe_le_coe.mpr (hu (Nat.le_succ i))) (hstep i (Finset.mem_range.mp hi))).2
  have hLower : r*V ≤ ENNReal.ofReal (rightLimit D 0 w)+∑ i ∈ Finset.range k, C i := by
    rw [he,mul_add,Finset.mul_sum]
    have hr : r ≤ 1 := by
      simpa [r,mul_comm] using ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh (neg_nonpos.mpr hq)))
    gcongr with i hi
    · exact mul_le_of_le_one_left (by positivity) hr
    · exact (LoeffenRenaud2010.Bridges.right_endpoint_discounted_cell_sandwich μ q (u i:ℝ)
      (u (i+1):ℝ) h hq (NNReal.coe_le_coe.mpr (hu (Nat.le_succ i))) (hstep i (Finset.mem_range.mp hi))).1
  have hC (i : ℕ) : C i = ENNReal.ofReal
      (Real.exp (-q*(u (i+1):ℝ))*(rightLimit D (u (i+1)) w-rightLimit D (u i) w)) := by
    dsimp [C,μ,I]
    rw [LoeffenRenaud2010.Bridges.actual_dividend_stieltjes_cell_mass D hD w _ _ (hu (Nat.le_succ i)),
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hR (t : ℝ≥0) : 0 ≤ rightLimit D t w := by
    have H := avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD w t
    have H0 := hD.2.1 w (show (0:ℝ≥0) ≤ t from zero_le)
    change D 0 w ≤ D t w at H0
    rw [hD.1 w] at H0
    exact H0.trans (dividendStrategy_le_rightLimit D hD w t)
  have hMono (i : ℕ) : rightLimit D (u i) w ≤ rightLimit D (u (i+1)) w := by
    have H := measure_mono (Icc_subset_Icc (show (0:ℝ) ≤ 0 from le_rfl)
      (NNReal.coe_le_coe.mpr (hu (Nat.le_succ i)))) (μ := μ)
    rw [show μ (Icc (0:ℝ) (u i:ℝ)) = _ from
      avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD w _,
      show μ (Icc (0:ℝ) (u (i+1):ℝ)) = _ from
      avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD w _] at H
    exact (ENNReal.ofReal_le_ofReal_iff (hR _)).mp H
  let E := ENNReal.ofReal (rightLimit D 0 w)+∑ i ∈ Finset.range k, C i
  have hER : E.toReal = rightLimit D 0 w+∑ i ∈ Finset.range k,
      Real.exp (-q*(u (i+1):ℝ))*(rightLimit D (u (i+1)) w-rightLimit D (u i) w) := by
    dsimp [E]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hV.ne ((le_add_of_nonneg_left bot_le).trans hUpper)),
      ENNReal.toReal_ofReal (hR 0),ENNReal.toReal_sum]
    · apply congrArg (fun r : ℝ => rightLimit D 0 w+r)
      apply Finset.sum_congr rfl
      intro i hi
      rw [hC,ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hMono i)))]
    · intro i hi
      rw [hC]
      exact ENNReal.ofReal_ne_top
  constructor
  · have h' := ENNReal.toReal_mono (ne_top_of_le_ne_top hV.ne hUpper) hLower
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),hER] at h'
    exact h'
  · have h' := ENNReal.toReal_mono hV.ne hUpper
    rw [hER] at h'
    exact h'
