-- Prove2me | solution 1 for DynThreshRD.sparse_window_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:20:24.692006+00:00
-- url     : https://prove2.me/submissions/7fd969a4-fb38-43f2-90ef-4c6c80f26e35

import Definitions.hex_e8.hex_a9.Def_DynThreshRD_SparseStatistics
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
private lemma mb : Measurable bump := by unfold bump; fun_prop
private lemma bn (x : ℝ) : 0 ≤ bump x := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
private lemma wr {t : ℕ} (ha : active t) : 0 < width t ∧ width t < 1/2 := by
  refine ⟨pow_pos (by norm_num) _,?_⟩
  have ep (k : ℕ) : 0 < epoch k := by cases k <;> simp [epoch]
  have ht : 1 < t := by
    obtain ⟨k,rfl⟩ := ha
    cases k with
    | zero => decide
    | succ k =>
      unfold epoch
      apply one_lt_pow₀ (by decide) (by have := ep k; omega)
  simpa [width] using pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) ht
private lemma base_int (G : ℝ → ℝ) (t : ℕ) (ha : active t) (hG : ∀ u, 1 < |u| → G u=0) :
    (∫ x, G (x/width t) ∂base) = width t * ∫ u, G u := by
  unfold base
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa [abs_of_pos (wr ha).1] using Measure.integral_comp_div G (width t)
  · intro x hx
    apply hG
    rw [abs_div,abs_of_pos (wr ha).1,lt_div_iff₀ (wr ha).1,one_mul]
    rcases lt_or_ge x 0 with hl | hr
    · rw [abs_of_neg hl]
      have : x ≤ -(1/2:ℝ) := by by_contra! h; exact hx ⟨h,by linarith⟩
      linarith [(wr ha).2]
    · rw [abs_of_nonneg hr]
      have : 1/2 < x := by by_contra! h; exact hx ⟨by linarith,h⟩
      linarith [(wr ha).2]
private lemma lift_int (ν : Measure ℝ) (hv : ν univ ≤ 1) (F : EReal → ℝ) (mF : Measurable F)
    (hF : ∃ C, ∀ x, ‖F x‖ ≤ C) (hb : F ⊥ = 0) :
    (∫ x, F x ∂extendBottom ν) = ∫ x : ℝ, F x ∂ν := by
  haveI : IsFiniteMeasure ν := ⟨hv.trans_lt (by norm_num)⟩
  obtain ⟨C,hC⟩ := hF
  have hi {μ : Measure EReal} [IsFiniteMeasure μ] : Integrable F μ :=
    Integrable.of_bound mF.aestronglyMeasurable C (.of_forall hC)
  unfold extendBottom
  rw [integral_add_measure hi ((hi (μ := Measure.dirac ⊥)).smul_measure (by finiteness)),integral_map measurable_coe_real_ereal.aemeasurable mF.aestronglyMeasurable,
    integral_smul_measure,integral_dirac,hb,smul_zero,add_zero]

theorem solution (t : ℕ) (ha : active t) (b : Bool) (F : ℝ → ℝ) (mF : Measurable F)
    (hB : ∃ C, ∀ u, |F u| ≤ C) (hs : ∀ u, 1 < |u| → F u = 0) :
    (∫ x, (if x = (⊥ : EReal) then 0 else F (x.toReal / width t)) ∂scheduled (groupLabel t b)) =
      width t * ∫ u, profile b u * F u := by
  classical
  let H (x : EReal) := if x = ⊥ then 0 else F (x.toReal / width t)
  have mH : Measurable H := Measurable.ite (measurableSet_singleton _) measurable_const (mF.comp (measurable_ereal_toReal.div_const _))
  obtain ⟨C,hC⟩ := hB
  have hH : ∃ C, ∀ x, ‖H x‖ ≤ C := ⟨max 0 C,fun x => by unfold H; split_ifs <;> simp only [Real.norm_eq_abs,abs_zero]; exacts [le_max_left _ _,(hC _).trans (le_max_right _ _)]⟩
  have hbot : H ⊥ = 0 := if_pos rfl
  have he (x : ℝ) : H x = F (x/width t) := by simp [H]
  change (∫ x, H x ∂scheduled (groupLabel t b)) = _
  cases b
  · have hh : scheduled (groupLabel t false) = extendBottom base := by
      unfold scheduled groupLabel; apply if_neg; simp
    rw [hh,lift_int base (by simp) H mH hH hbot]
    simp_rw [he]; simpa [profile] using base_int F t ha hs
  · have hh : scheduled (groupLabel t true) = extendBottom (ordinary t) := by
      unfold scheduled groupLabel
      have h1 : (2*t+Bool.true.toNat)/2 = t := by simp; omega
      have h2 : (2*t+Bool.true.toNat)%2 = 1 := by simp
      rw [h1,if_pos ⟨ha,h2⟩]
    rw [hh,lift_int _ (ordinary_mass_le t) H mH hH hbot]
    simp_rw [he]
    unfold ordinary
    have mw : Measurable (weight t) := ENNReal.measurable_ofReal.comp (mb.comp (measurable_id.div_const _))
    rw [integral_withDensity_eq_integral_toReal_smul mw (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [weight,ENNReal.toReal_ofReal (bn _),smul_eq_mul,profile,if_true] using base_int (fun u => bump u * F u) t ha (fun u hu => by rw [hs u hu,mul_zero])
