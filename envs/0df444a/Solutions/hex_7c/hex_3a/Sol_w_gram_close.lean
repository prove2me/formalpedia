-- Prove2me | solution 1 for w_gram_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:02.953065+00:00
-- url     : https://prove2.me/submissions/ee70514a-13f1-47cc-85cf-f6c8c315f7e2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_cb.hex_28.Thm_formB_close
public import Theorems.hex_c8.hex_f7.Thm_mass_close
public import Theorems.hex_19.hex_d4.Thm_integral_sq_le_of_close
public import Theorems.hex_a0.hex_5b.Thm_eigen_formB
public import Theorems.hex_c7.hex_c3.Thm_integral_sq_eig_le
public import Theorems.hex_40.hex_79.Thm_DiskNice_green_first
public import Theorems.hex_b5.hex_df.Thm_greenPot_test


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (horth : ∀ i < m, ∀ l < m, ⟪e i, e l⟫_ℝ = if i = l then 1 else 0)
    (heig : ∀ i < m, greenOp hw.meas hw.bound (e i) = μ i • e i ∧ 0 < μ i)
    {i l : ℕ} (hi : i < m) (hl : l < m) {qi ql : ℂ → ℝ}
    (hqi : qi ∈ testFunctions (ball (0 : ℂ) 1)) (hql : ql ∈ testFunctions (ball (0 : ℂ) 1))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hdi : ∫ x in ball (0 : ℂ) 1, (qi x - a x * e i x) ^ 2 ≤ δ ^ 2)
    (hdl : ∫ x in ball (0 : ℂ) 1, (ql x - a x * e l x) ^ 2 ≤ δ ^ 2) :
    |(∫ x in ball (0 : ℂ) 1, gradInner (fderiv ℝ (greenPot qi) x) (fderiv ℝ (greenPot ql) x)) -
        if i = l then μ i else 0| ≤ gramConst A * δ ∧
    |(∫ x in ball (0 : ℂ) 1, a x ^ 2 * greenPot qi x * greenPot ql x) -
        if i = l then μ i ^ 2 else 0| ≤ gramConst A * δ := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hw.bound 0 (mem_ball_self one_pos))
  obtain ⟨T1, T2⟩ := eigen_formB hw horth heig hi hl
  have hFi : MemLp (fun x => a x * e i x) 2 (volume.restrict (ball (0 : ℂ) 1)) := memLp_mul_weight hw.meas hw.bound (Lp.memLp _)
  have hFl : MemLp (fun x => a x * e l x) 2 (volume.restrict (ball (0 : ℂ) 1)) := memLp_mul_weight hw.meas hw.bound (Lp.memLp _)
  have hFim : StronglyMeasurable (fun x => a x * e i x) :=
    hw.meas.stronglyMeasurable.mul (Lp.stronglyMeasurable _)
  have hFlm : StronglyMeasurable (fun x => a x * e l x) :=
    hw.meas.stronglyMeasurable.mul (Lp.stronglyMeasurable _)
  have hFib := integral_sq_eig_le hw (e := e i) (by rw [horth i hi i hi, if_pos rfl])
  have hFlb := integral_sq_eig_le hw (e := e l) (by rw [horth l hl l hl, if_pos rfl])
  have hqiL := test_memLp hqi
  have hqlL := test_memLp hql
  have hqib := integral_sq_le_of_close hqiL hFi hFib hδ1 hδ0 hdi
  have hqlb := integral_sq_le_of_close hqlL hFl hFlb hδ1 hδ0 hdl
  have hB := formB_close hFi hFl hqiL hqlL hFim hqi.1.continuous.stronglyMeasurable hA0
    (Real.sqrt_nonneg _) hδ0 hFlb hqib hdi hdl
  have hM := mass_close hw.meas hw.bound hFi hFl hqiL hqlL hFim hFlm
    hqi.1.continuous.stronglyMeasurable hql.1.continuous.stronglyMeasurable hA0
    (Real.sqrt_nonneg _) hδ0 hFib hqlb hdi hdl
  obtain ⟨hni, -, hgi⟩ := greenPot_test hqi
  obtain ⟨hnl, hLl, hgl⟩ := greenPot_test hql
  have E1 : ∫ x in ball (0 : ℂ) 1, gradInner (fderiv ℝ (greenPot qi) x)
      (fderiv ℝ (greenPot ql) x) = formB ql qi := by
    rw [hni.green_first hnl, formB, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [hLl x hx, hgi]; ring
  have M1 : ∫ x in ball (0 : ℂ) 1, a x ^ 2 * greenPot qi x * greenPot ql x =
      ∫ x in ball (0 : ℂ) 1, (a x * greenPotD qi x) * (a x * greenPotD ql x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hgi, hgl]; ring
  have hκ : 0 ≤ √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const * (√(2 * A ^ 2 + 2) + A) :=
    by positivity
  have hκ' : 0 ≤ (A * √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const) ^ 2 *
      (√(2 * A ^ 2 + 2) + A) := by positivity
  constructor
  · rw [E1, ← T1]
    refine hB.trans ?_
    unfold gramConst
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hκ') hδ0
  · rw [M1, ← T2]
    refine hM.trans ?_
    unfold gramConst
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hκ) hδ0
