-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_upper_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:52:12.521455+00:00
-- url     : https://prove2.me/submissions/bc2b9624-7722-4e26-adb6-3c566b141f32

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_a2.hex_11.Thm_ProbabilityTheory_IsBrownianReal_reflection
import Theorems.hex_37.hex_17.Thm_DynPrincipalAgent_HJB_exp_bounded_unit_mean
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ₀_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma dh_strictMono (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMono (deriv (M.h θ s)) := by
  have hΛ := Λ₀_pos M hM
  apply strictMono_of_deriv_pos
  intro α
  exact lt_of_lt_of_le (by positivity) (hM.h_deriv2 θ s hs α).1

lemma dh_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    deriv (M.h θ s) 0 = 0 := by
  have hmin : IsLocalMin (M.h θ s) 0 := Filter.Eventually.of_forall (fun α => by
    rw [hM.h_zero θ s hs]; exact hM.h_nonneg θ s hs α)
  exact hmin.deriv_eq_zero

lemma Ih_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.Ih θ s 0 = 0 := by
  have hinj := (dh_strictMono M hM θ hs).injective
  unfold Model.Ih
  conv_lhs => rw [← dh_zero M hM θ hs]
  exact Function.leftInverse_invFun hinj 0

lemma H_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.H θ s 0 = 0 := by
  unfold Model.H
  rw [Ih_zero M hM θ hs, hM.h_zero θ s hs]; ring

lemma f_strictMonoOn (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMonoOn (M.f θ s) (Iic M.C₀) := by
  have hΛ := Λ₀_pos M hM
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (hM.f_diff θ s hs).1.continuous.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    exact lt_of_lt_of_le (by positivity) (hM.f_deriv_ge θ s hs x (le_of_lt hx))

/-- `f'(η) ≥ f'(C₀) + (C₀ - η)/Λ₀` for `η ≤ C₀`. -/
lemma df_lower (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    deriv (M.f θ s) M.C₀ + (M.C₀ - η) / M.Λ₀ ≤ deriv (M.f θ s) η := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set g : ℝ → ℝ := fun y => deriv (M.f θ s) y + y / M.Λ₀ with hg
  have hgd : ∀ y, HasDerivAt g (deriv (deriv (M.f θ s)) y + 1 / M.Λ₀) y := by
    intro y
    have h1 := (hd2 y).hasDerivAt
    have h2 := (hasDerivAt_id y).div_const M.Λ₀
    have := h1.add h2
    simp only [id] at this
    exact this
  have hanti : AntitoneOn g (Iic M.C₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt).continuousOn
    · exact fun y _ => (hgd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hgd y).deriv]
      have := hM.f_deriv2_le θ s hs y (le_of_lt hy)
      have : -1 / M.Λ₀ + 1 / M.Λ₀ = 0 := by ring
      linarith
  have := hanti hη (le_refl M.C₀) hη
  simp only [g] at this
  have e : (M.C₀ - η) / M.Λ₀ = M.C₀ / M.Λ₀ - η / M.Λ₀ := by ring
  linarith

/-- Quadratic bound: `f(η) ≤ f(C₀) - (C₀ - η)^2 / (2 Λ₀)` for `η ≤ C₀`. -/
lemma f_quad (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.f θ s η ≤ M.f θ s M.C₀ - (M.C₀ - η) ^ 2 / (2 * M.Λ₀) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set ψ : ℝ → ℝ := fun y => M.f θ s y + (M.C₀ - y) ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.f θ s) y - (M.C₀ - y) / M.Λ₀) y := by
    intro y
    have h1 := (hd1 y).hasDerivAt
    have h2 : HasDerivAt (fun y => (M.C₀ - y) ^ 2 / (2 * M.Λ₀))
        (2 * (M.C₀ - y) ^ 1 * (-1) / (2 * M.Λ₀)) y := by
      have := ((hasDerivAt_id y).const_sub M.C₀).pow 2
      simpa using this.div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact (h1.add h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn ψ (Iic M.C₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt).continuousOn
    · exact fun y _ => (hψd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hψd y).deriv]
      have h1 := df_lower M hM θ hs (le_of_lt hy)
      have h2 := hM.f_deriv_ge θ s hs M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      linarith
  have := hmono hη (le_refl M.C₀) hη
  simp only [ψ, sub_self] at this
  have h0 : (0:ℝ) ^ 2 / (2 * M.Λ₀) = 0 := by simp
  linarith

lemma f_continuous (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    Continuous (M.f θ s) := (hM.f_diff θ s hs).1.continuous

/-- Existence of a preimage `η ≤ C₀` of any `y ≤ f(C₀)`. -/
lemma f_surj (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : ∃ η, η ≤ M.C₀ ∧ M.f θ s η = y := by
  have hΛ := Λ₀_pos M hM
  set η₀ := M.C₀ - Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) with hη₀
  have hsq : 0 ≤ Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) := Real.sqrt_nonneg _
  have hle : η₀ ≤ M.C₀ := by linarith
  have hfη₀ : M.f θ s η₀ ≤ y := by
    have := f_quad M hM θ hs hle
    have e : (M.C₀ - η₀) ^ 2 = 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
      rw [hη₀, sub_sub_cancel, Real.sq_sqrt (by nlinarith)]
    rw [e] at this
    have : 2 * M.Λ₀ * (M.f θ s M.C₀ - y) / (2 * M.Λ₀) = M.f θ s M.C₀ - y := by
      field_simp
    linarith
  obtain ⟨η, hη, hfη⟩ := intermediate_value_Icc hle (f_continuous M hM θ hs).continuousOn
    ⟨hfη₀, hy⟩
  exact ⟨η, hη.2, hfη⟩

lemma If_spec (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : M.If θ s y ≤ M.C₀ ∧ M.f θ s (M.If θ s y) = y := by
  obtain ⟨η, hη, hfη⟩ := f_surj M hM θ hs hy
  refine ⟨(Function.invFun (fun η : Set.Iic M.C₀ => M.f θ s η) y).2, ?_⟩
  have := @Function.invFun_eq (Set.Iic M.C₀) ℝ ⟨⟨M.C₀, Set.mem_Iic.mpr le_rfl⟩⟩
    (fun η : Set.Iic M.C₀ => M.f θ s η) y ⟨⟨η, hη⟩, hfη⟩
  exact this

lemma If_sq (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) :
    (M.C₀ - M.If θ s y) ^ 2 ≤ 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  have := f_quad M hM θ hs h1
  rw [h2] at this
  have h3 : (M.C₀ - M.If θ s y) ^ 2 / (2 * M.Λ₀) ≤ M.f θ s M.C₀ - y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h3

lemma If_le_iff (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y a : ℝ}
    (hy : y ≤ M.f θ s M.C₀) (ha : a ≤ M.C₀) :
    M.If θ s y ≤ a ↔ y ≤ M.f θ s a := by
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  conv_rhs => rw [← h2]
  exact ((f_strictMonoOn M hM θ hs).le_iff_le h1 ha).symm


/-! ### The deterministic contract (3.6) -/

section Eta
variable (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

/-- `ε_n = (L̄ - x)/n`. -/
noncomputable def eps : ℝ := (M.Lbar θ t - x) / n

lemma eps_nonneg (hx : x ≤ M.Lbar θ t) : 0 ≤ eps M θ t x n := by
  unfold eps; apply div_nonneg <;> [linarith; positivity]

lemma eta_b1 {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s < t + eps M θ t x n) :
    M.eta36 θ t x n s = M.If θ s (M.f θ s M.C₀ - n) := by
  unfold Model.eta36; rw [if_pos ⟨h1, h2⟩]

lemma eta_b2 {s : ℝ} (h1 : (t:ℝ) + eps M θ t x n ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s = M.C₀ := by
  unfold Model.eta36
  rw [if_neg (fun h => by unfold eps at h1; linarith [h.2]), if_pos ⟨h1, h2⟩]

lemma s_mem_of (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) : s ∈ Icc (0:ℝ) M.T :=
  ⟨le_trans (NNReal.coe_nonneg t) h1, by linarith⟩

lemma f_eta_b1 (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) :
    M.f θ s (M.eta36 θ t x n s) = M.f θ s M.C₀ - n := by
  rw [eta_b1 M θ t x n h1 h2]
  exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2

lemma eta_le (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s ≤ M.C₀ := by
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  · rw [eta_b2 M θ t x n h h2]

lemma eta_ge (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.C₀ - Real.sqrt (2 * M.Λ₀ * n) ≤ M.eta36 θ t x n s := by
  have hΛ := Λ₀_pos M hM
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    have hs := s_mem_of M θ t x n hε h1 h
    have hy : M.f θ s M.C₀ - n ≤ M.f θ s M.C₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := If_sq M hM θ hs hy
    have h3 : M.C₀ - M.If θ s (M.f θ s M.C₀ - n) ≤ Real.sqrt (2 * M.Λ₀ * n) := by
      rw [show M.f θ s M.C₀ - (M.f θ s M.C₀ - n) = (n:ℝ) by ring] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  · rw [eta_b2 M θ t x n h h2]
    linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma If_measSet (hM : M.A22) (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (0:ℝ) M.T) (g : ℝ → ℝ)
    (hg : Measurable g) (hgle : ∀ s ∈ A, g s ≤ M.f θ s M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {s | M.If θ s (g s) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hs; exact le_trans (If_spec M hM θ (hAT hs) (hgle s hs)).1 ha
    rw [this]; exact hA
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A ∩ {s | g s ≤ M.f θ s a} := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hs; exact If_le_iff M hM θ (hAT hs) (hgle s hs) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma f_meas_s (hM : M.A22) {a : ℝ} : Measurable (fun s => M.f θ s a) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma eta_measurable (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    Measurable (fun s : ℝ => M.eta36 θ t x n s) := by
  apply measurable_of_Iic
  intro a
  set e := eps M θ t x n with he
  have key : (fun s : ℝ => M.eta36 θ t x n s) ⁻¹' Iic a =
      (Ico (t:ℝ) (t + e) ∩ {s | M.If θ s (M.f θ s M.C₀ - n) ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ Icc ((t:ℝ) + e) M.T) ∩ {_s | M.C₀ ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ (Icc ((t:ℝ) + e) M.T)ᶜ) ∩ {_s | (0:ℝ) ≤ a}) := by
    ext s
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_compl_iff,
      mem_setOf_eq, Model.eta36, he, eps]
    split_ifs <;> tauto
  rw [key]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · refine If_measSet M θ hM _ measurableSet_Ico ?_ _ ?_ ?_ a
    · intro s hs; exact s_mem_of M θ t x n hε hs.1 hs.2
    · exact (f_meas_s M θ hM).sub measurable_const
    · intro s _; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc).inter
      (by by_cases h : M.C₀ ≤ a <;> simp [h])
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc.compl).inter
      (by by_cases h : (0:ℝ) ≤ a <;> simp [h])


lemma f_eta_eq (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {r : ℝ} (h1 : (t:ℝ) ≤ r)
    (h2 : r ≤ M.T) :
    M.f θ r (M.eta36 θ t x n r) =
      M.f θ r M.C₀ - (if r < t + eps M θ t x n then (n:ℝ) else 0) := by
  split_ifs with h
  · exact f_eta_b1 M θ t x n hM hε h1 h
  · rw [eta_b2 M θ t x n (not_lt.1 h) h2]; ring

lemma f_C₀_bound (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : |M.f θ r M.C₀| ≤ M.Λ₀ := by
  have hΛ := Λ₀_pos M hM
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  have : 0 < 1 / M.Λ₀ := by positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  rw [abs_le]; constructor <;> linarith

lemma intOn_fC₀ (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r M.C₀) (Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (f_meas_s M θ hM).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr =>
    by rw [Real.norm_eq_abs]; exact f_C₀_bound M θ hM ⟨le_trans ha hr.1, le_trans hr.2 hb⟩

lemma intOn_feta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {a b : ℝ} (ha : (t:ℝ) ≤ a)
    (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc a b) := by
  have hmeas : Measurable (fun r => M.f θ r (M.eta36 θ t x n r)) :=
    hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk (eta_measurable M θ t x n hM hε)))
  refine Measure.integrableOn_of_bounded (M := M.Λ₀ + n) (by simp) hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have hr1 : (t:ℝ) ≤ r := le_trans ha hr.1
  have hr2 : r ≤ M.T := le_trans hr.2 hb
  rw [Real.norm_eq_abs, f_eta_eq M θ t x n hM hε hr1 hr2]
  have hb' := f_C₀_bound M θ hM ⟨le_trans (NNReal.coe_nonneg t) hr1, hr2⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> rw [abs_le] at hb' ⊢ <;> constructor <;> linarith [hb'.1, hb'.2]

lemma int_f_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ}
    (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
      (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) - n * (min s (t + eps M θ t x n) - t) := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  rcases lt_or_ge s (t + e) with hs | hs
  · rw [min_eq_left hs.le]
    have : ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t:ℝ) s, (M.f θ r M.C₀ - n) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      exact f_eta_b1 M θ t x n hM hε hr.1 (lt_of_le_of_lt hr.2 hs)
    have h3 := integral_sub (μ := volume.restrict (Icc (t:ℝ) s)) (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2)
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [this, h3, setIntegral_const, Real.volume_real_Icc_of_le h1, smul_eq_mul]
    ring
  · rw [min_eq_right hs]
    have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) s = Icc (t:ℝ) s :=
      Set.Ico_union_Icc_eq_Icc (by linarith) hs
    have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) s) :=
      Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
    have hI1 : IntegrableOn (fun r => M.f θ r M.C₀) (Ico (t:ℝ) (t + e)) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hI2 : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t + e) s) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    have hJ1 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Ico (t:ℝ) (t + e)) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hJ2 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc (t + e) s) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    rw [← hU, setIntegral_union hD measurableSet_Icc hJ1 hJ2, setIntegral_union hD measurableSet_Icc hI1 hI2]
    have e1 : ∫ r in Ico (t:ℝ) (t + e), M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Ico (t:ℝ) (t + e), (M.f θ r M.C₀ - n) :=
      setIntegral_congr_fun measurableSet_Ico fun r hr => f_eta_b1 M θ t x n hM hε hr.1 hr.2
    have e2 : ∫ r in Icc (t + e) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t + e) s, M.f θ r M.C₀ :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by
        rw [eta_b2 M θ t x n hr.1 (le_trans hr.2 h2)]
    have h3 := integral_sub (μ := volume.restrict (Ico (t:ℝ) (t + e))) hI1
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [e1, e2, h3, setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
    ring

end Eta

end L34
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L25

open L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma dh_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    |a| / M.Λ₀ ≤ |deriv (M.h θ s) a| ∧ |deriv (M.h θ s) a| ≤ M.Λ₀ * |a| := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  -- g(a) = Λ₀ a - h'(a) and k(a) = h'(a) - a/Λ₀ are monotone
  have hg : Monotone (fun a => M.Λ₀ * a - deriv (M.h θ s) a) := by
    apply monotone_of_deriv_nonneg
    · exact ((differentiable_id.const_mul _).sub hd2)
    · intro y
      have h1 : HasDerivAt (fun a => M.Λ₀ * a - deriv (M.h θ s) a)
          (M.Λ₀ * 1 - deriv (deriv (M.h θ s)) y) y :=
        ((hasDerivAt_id y).const_mul M.Λ₀).sub (hd2 y).hasDerivAt
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).2]
  have hk : Monotone (fun a => deriv (M.h θ s) a - a / M.Λ₀) := by
    apply monotone_of_deriv_nonneg
    · exact hd2.sub (differentiable_id.div_const _)
    · intro y
      have h1 : HasDerivAt (fun a => deriv (M.h θ s) a - a / M.Λ₀)
          (deriv (deriv (M.h θ s)) y - 1 / M.Λ₀) y :=
        (hd2 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).1]
  have h0 := dh_zero M hM θ hs
  rcases le_total 0 a with ha | ha
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : 0 ≤ a / M.Λ₀ := div_nonneg ha hΛ.le
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : a / M.Λ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hΛ.le
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    have e : -a / M.Λ₀ = -(a / M.Λ₀) := by ring
    rw [e]
    constructor <;> nlinarith

lemma dh_surj (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    ∃ a, deriv (M.h θ s) a = z := by
  have hΛ := Λ₀_pos M hM
  have hcont : Continuous (deriv (M.h θ s)) := (hM.h_diff θ s hs).2.continuous
  have hmono := dh_strictMono M hM θ hs
  have h0 := dh_zero M hM θ hs
  -- at a = Λ₀ |z| the derivative is ≥ |z|, at a = -Λ₀ |z| it is ≤ -|z|
  have hp : z ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
    have := (dh_bounds M θ hM hs (M.Λ₀ * |z|)).1
    have hpos : 0 ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
      rw [← h0]; exact hmono.monotone (by positivity)
    rw [abs_of_nonneg hpos, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [le_abs_self z]
  have hn : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ z := by
    have := (dh_bounds M θ hM hs (-(M.Λ₀ * |z|))).1
    have hneg : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ 0 := by
      rw [← h0]; exact hmono.monotone (by
        have : 0 ≤ M.Λ₀ * |z| := by positivity
        linarith)
    rw [abs_of_nonpos hneg, abs_neg, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [neg_abs_le z]
  have hle : -(M.Λ₀ * |z|) ≤ M.Λ₀ * |z| := by
    have : 0 ≤ M.Λ₀ * |z| := by positivity
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn, hp⟩
  exact ⟨a, ha⟩

lemma dh_Ih (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    deriv (M.h θ s) (M.Ih θ s z) = z :=
  Function.invFun_eq (dh_surj M θ hM hs z)

lemma Ih_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z| ≤ M.Λ₀ * |z| := by
  have hΛ := Λ₀_pos M hM
  have := (dh_bounds M θ hM hs (M.Ih θ s z)).1
  rw [dh_Ih M θ hM hs z, div_le_iff₀ hΛ] at this
  linarith

lemma h_lower (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    a ^ 2 / (2 * M.Λ₀) ≤ M.h θ s a := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  set ψ : ℝ → ℝ := fun a => M.h θ s a - a ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.h θ s) y - y / M.Λ₀) y := by
    intro y
    have h2 : HasDerivAt (fun a => a ^ 2 / (2 * M.Λ₀)) (2 * y ^ 1 * 1 / (2 * M.Λ₀)) y := by
      simpa using ((hasDerivAt_id y).pow 2).div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact ((hd1 y).hasDerivAt.sub h2).congr_deriv (by field_simp)
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt
  have hdiff : Differentiable ℝ ψ := fun y => (hψd y).differentiableAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM.h_zero θ s hs]
  have hb := fun y => dh_bounds M θ hM hs y
  have key : 0 ≤ ψ a := by
    rcases le_total 0 a with ha | ha
    · have hm : MonotoneOn ψ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Ici] at hy
        rw [(hψd y).deriv]
        have hy0 : 0 ≤ y := le_of_lt hy
        have hpos : 0 ≤ deriv (M.h θ s) y := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonneg hy0, abs_of_nonneg hpos] at this
        linarith
      have := hm (le_refl (0:ℝ)) ha ha
      rwa [hψ0] at this
    · have hm : AntitoneOn ψ (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Iic] at hy
        rw [(hψd y).deriv]
        have hy0 : y ≤ 0 := le_of_lt hy
        have hneg : deriv (M.h θ s) y ≤ 0 := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonpos hy0, abs_of_nonpos hneg] at this
        have e : -y / M.Λ₀ = -(y / M.Λ₀) := by ring
        linarith
      have := hm ha (le_refl (0:ℝ)) ha
      rwa [hψ0] at this
  simp only [ψ] at key
  linarith

/-- `|z|² ≤ 2 Λ₀³ h(I^h(z))`. -/
lemma z_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * M.h θ s (M.Ih θ s z) := by
  have hΛ := Λ₀_pos M hM
  set a := M.Ih θ s z
  have h1 := (dh_bounds M θ hM hs a).2
  rw [dh_Ih M θ hM hs z] at h1
  have h2 := h_lower M θ hM hs a
  have h3 : z ^ 2 ≤ M.Λ₀ ^ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z) h1
    rw [← sq_abs z, ← sq_abs a]; nlinarith [sq_abs z, sq_abs a]
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- `C₀ - η ≤ Λ₀ (f(C₀) - f(η))` for `η ≤ C₀`. -/
lemma C₀_sub_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.C₀ - η ≤ M.Λ₀ * (M.f θ s M.C₀ - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, -⟩ := hM.f_diff θ s hs
  have hm : MonotoneOn (fun y => M.f θ s y - y / M.Λ₀) (Iic M.C₀) := by
    have hd : ∀ y, HasDerivAt (fun y => M.f θ s y - y / M.Λ₀) (deriv (M.f θ s) y - 1 / M.Λ₀) y :=
      fun y => (hd1 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Iic] at hy
    rw [(hd y).deriv]
    linarith [hM.f_deriv_ge θ s hs y (le_of_lt hy)]
  have := hm hη (le_refl M.C₀) hη
  simp only at this
  have e : (M.C₀ - η) = M.Λ₀ * (M.C₀ / M.Λ₀ - η / M.Λ₀) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hΛ.le

/-- `η² ≤ (2 C₀² + 4 Λ₀)(1 - f(η))` for `η ≤ C₀`. -/
lemma eta_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    η ^ 2 ≤ (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  have hq := f_quad M hM θ hs hη
  have hfC := hM.f_le θ s hs M.C₀ le_rfl
  have hfη := hM.f_le θ s hs η hη
  have : 0 < 1 / M.Λ₀ := by positivity
  have e : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  have h1 : (M.C₀ - η) ^ 2 ≤ 2 * M.Λ₀ * (- M.f θ s η) := by
    have : (M.C₀ - η) ^ 2 / (2 * M.Λ₀) ≤ - M.f θ s η := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : η ^ 2 ≤ 2 * M.C₀ ^ 2 + 2 * (M.C₀ - η) ^ 2 := by nlinarith [sq_nonneg (M.C₀ + (M.C₀ - η))]
  have h3 : 0 ≤ 2 * M.C₀ ^ 2 := by positivity
  nlinarith

end L25
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q47i

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- A lower bound for a set integral that holds without integrability (the junk value is `0`). -/
lemma int_ge {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hf : ∀ r ∈ Icc a b, -c ≤ f r) :
    -(c * (b - a)) ≤ ∫ r in Icc a b, f r := by
  by_cases hi : IntegrableOn f (Icc a b)
  · have := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne (C := -c)) hi
      measurableSet_Icc hf
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul] at this
    linarith
  · rw [integral_undef hi]; nlinarith

/-- An upper bound for a set integral that holds without integrability. -/
lemma int_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hf : ∀ r ∈ Icc a b, f r ≤ c) :
    ∫ r in Icc a b, f r ≤ c * (b - a) := by
  have := int_ge hab hc (f := fun r => -f r) fun r hr => by linarith [hf r hr]
  rw [integral_neg] at this; linarith

/-- **Proof of Lemma 4.7, p. 42: the case split on `{τ ≤ t + δ}` and `{τ > t + δ}`.** Let `g` be bounded
by `K` on `[0, T]` with a nondecreasing modulus of continuity `ρ₀`, let `t + 2δ ≤ T`, and let the
payoff of the contract of Lemma 4.7 on a path be
`P = g(τ) + ∫_t^τ [I^h(θ; s, 1) − C₀] ds` if `τ ≤ T − δ`, and
`P = ∫_t^{T−δ} [I^h(θ; s, 1) − C₀] ds − ∫_{T−δ}^T η̄_s ds` otherwise, with `η̄ ≤ C₀`.
Then for every probability measure `μ`,
`𝔼^μ[(g(t) − P)^+] ≤ ρ₀(δ) + (Λ₀ + C₀) δ + (2K + (Λ₀ + 2C₀) T) μ(τ > t + δ)`. -/
theorem payoff_gap (hM : M.A22) (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0))
    (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) (htδ : t + 2 * δ ≤ M.T)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℝ) (hτ : ∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T) (ηb : Ω → ℝ → ℝ)
    (hηb : ∀ ω, ∀ s ∈ Icc ((M.T : ℝ) - δ) M.T, ηb ω s ≤ M.C₀) :
    ∫⁻ ω, ENNReal.ofReal (g t - (if τ ω ≤ (M.T : ℝ) - δ then
          g (τ ω) + ∫ r in Icc t (τ ω), (M.Ih θ r 1 - M.C₀)
        else (∫ r in Icc t ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r)) ∂μ
      ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ) +
        ENNReal.ofReal (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) * μ {ω | t + δ < τ ω} := by
  have hΛ := L34.Λ₀_pos M hM
  have hC := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK 0 ⟨le_rfl, hT0⟩)
  have hc : 0 ≤ M.Λ₀ + M.C₀ := by linarith
  -- the running reward is bounded below by `−(Λ₀ + C₀)` on `[0, T]`
  have hIh : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M.T →
      -((M.Λ₀ + M.C₀) * (b - a)) ≤ ∫ r in Icc a b, (M.Ih θ r 1 - M.C₀) := by
    intro a b ha hab hb
    refine int_ge hab hc fun r hr => ?_
    have := L25.Ih_bound M θ hM ⟨ha.trans hr.1, hr.2.trans hb⟩ 1
    rw [abs_one, mul_one] at this
    linarith [(abs_le.1 this).1]
  have hρδ : 0 ≤ ρ₀ δ := by
    have h0 := hgρ t ⟨ht, by linarith⟩ t ⟨ht, by linarith⟩
    rw [sub_self, abs_zero, sub_self, abs_zero] at h0
    exact h0.trans (hρ (mem_Ici.2 le_rfl) (mem_Ici.2 hδ.le) hδ.le)
  set A : ℝ := ρ₀ δ + (M.Λ₀ + M.C₀) * δ
  set B : ℝ := 2 * K + (M.Λ₀ + 2 * M.C₀) * M.T
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (g t - (if τ ω ≤ (M.T : ℝ) - δ then
          g (τ ω) + ∫ r in Icc t (τ ω), (M.Ih θ r 1 - M.C₀)
        else (∫ r in Icc t ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r)) ≤
      ENNReal.ofReal A + ENNReal.ofReal B * {ω | t + δ < τ ω}.indicator 1 ω := by
    intro ω
    obtain ⟨h1, h2⟩ := hτ ω
    have hgt := (abs_le.1 (hgK t ⟨ht, by linarith⟩))
    -- the bound valid on every path
    have hall : g t - (if τ ω ≤ (M.T : ℝ) - δ then
          g (τ ω) + ∫ r in Icc t (τ ω), (M.Ih θ r 1 - M.C₀)
        else (∫ r in Icc t ((M.T : ℝ) - δ), (M.Ih θ r 1 - M.C₀)) -
          ∫ r in Icc ((M.T : ℝ) - δ) M.T, ηb ω r) ≤ B := by
      split_ifs with hτT
      · have hgτ := (abs_le.1 (hgK (τ ω) ⟨ht.trans h1, h2⟩))
        have := hIh t (τ ω) ht h1 h2
        have : (M.Λ₀ + M.C₀) * (τ ω - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hc
        nlinarith
      · have := hIh t ((M.T : ℝ) - δ) ht (by linarith) (by linarith)
        have hη := int_le (by linarith : (M.T : ℝ) - δ ≤ M.T) hC.le (hηb ω)
        have : (M.Λ₀ + M.C₀) * ((M.T : ℝ) - δ - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hc
        have : M.C₀ * ((M.T : ℝ) - (M.T - δ)) ≤ M.C₀ * M.T :=
          mul_le_mul_of_nonneg_left (by linarith) hC.le
        nlinarith
    by_cases hS : t + δ < τ ω
    · rw [indicator_of_mem (show ω ∈ {ω | t + δ < τ ω} from hS), Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_le_ofReal hall).trans le_add_self
    · rw [indicator_of_notMem (show ω ∉ {ω | t + δ < τ ω} from hS), mul_zero, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [not_lt] at hS
      have hτT : τ ω ≤ (M.T : ℝ) - δ := by linarith
      rw [if_pos hτT]
      have hg := hgρ t ⟨ht, by linarith⟩ (τ ω) ⟨ht.trans h1, h2⟩
      rw [abs_sub_comm t, abs_of_nonneg (by linarith : 0 ≤ τ ω - t)] at hg
      have hm := hρ (mem_Ici.2 (by linarith : (0 : ℝ) ≤ τ ω - t)) (mem_Ici.2 hδ.le)
        (by linarith : τ ω - t ≤ δ)
      have := hIh t (τ ω) ht h1 h2
      have : (M.Λ₀ + M.C₀) * (τ ω - t) ≤ (M.Λ₀ + M.C₀) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      linarith [(abs_le.1 hg).2]
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal A + ENNReal.ofReal B * {ω | t + δ < τ ω}.indicator 1 ω) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal A + ENNReal.ofReal B * ∫⁻ ω, {ω | t + δ < τ ω}.indicator 1 ω ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        gcongr
        exact lintegral_indicator_one_le _

end Q47i
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
namespace Q47l

/-- Chebyshev for a Brownian value: `P(c ≤ W_δ) ≤ δ / c²`. -/
lemma bm_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (δ : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ W δ ω} ≤ ENNReal.ofReal (δ / c ^ 2) := by
  have hlaw := hW.hasLaw_eval δ
  have hmem : MemLp (W δ) 2 P := by
    have h := memLp_id_gaussianReal (μ := 0) (v := δ) 2
    rw [← hlaw.map_eq] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      hlaw.aemeasurable).1 (by simpa using h)
  have hvar : variance (W δ) P = δ := by
    rw [hlaw.variance_eq, variance_id_gaussianReal]
  have hmean : P[W δ] = 0 := hW.integral_eval δ
  calc P {ω | c ≤ W δ ω} ≤ P {ω | c ≤ |W δ ω - P[W δ]|} := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_setOf_eq, hmean, sub_zero] at hω ⊢
        exact hω.trans (le_abs_self _)
    _ ≤ ENNReal.ofReal (variance (W δ) P / c ^ 2) := meas_ge_le_variance_div_sq hmem hc
    _ = _ := by rw [hvar]

/-- **Maximal tail of Brownian motion** (reflection principle + Chebyshev):
`P(∃ s ∈ [t, t + δ], c ≤ X_s − X_t) ≤ 2δ / c²`. -/
theorem bm_sup_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (t δ : ℝ≥0) (hδ : 0 < δ) {c : ℝ} (hc : 0 < c) :
    P {ω | ∃ s ∈ Icc t (t + δ), c ≤ X s ω - X t ω} ≤ ENNReal.ofReal (2 * δ / c ^ 2) := by
  set W : ℝ≥0 → Ω → ℝ := fun s ω => X (t + s) ω - X t ω with hWdef
  have hW : IsBrownianReal W P := hX.shift t
  have hrefl := hW.reflection (t := δ) (c := c) hδ hc.le
  set A := {ω | (c : EReal) ≤ ⨆ s ≤ δ, (W s ω : EReal)} with hA
  have hsub : {ω | ∃ s ∈ Icc t (t + δ), c ≤ X s ω - X t ω} ⊆ A := by
    rintro ω ⟨s, hs, hcs⟩
    simp only [hA, mem_setOf_eq]
    have hu : s - t ≤ δ := tsub_le_iff_left.2 hs.2
    have hWu : W (s - t) ω = X s ω - X t ω := by
      simp only [hWdef, add_tsub_cancel_of_le hs.1]
    refine le_trans ?_ (le_iSup₂ (f := fun u (_ : u ≤ δ) => (W u ω : EReal)) (s - t) hu)
    rw [hWu]; exact EReal.coe_le_coe_iff.2 hcs
  have hAr : P.real A ≤ 2 * (δ / c ^ 2) := by
    rw [hrefl]
    have h := bm_tail P W hW δ hc
    have : P.real {ω | c ≤ W δ ω} ≤ δ / c ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h
    linarith
  calc P {ω | ∃ s ∈ Icc t (t + δ), c ≤ X s ω - X t ω} ≤ P A := measure_mono hsub
    _ = ENNReal.ofReal (P.real A) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [mul_div_assoc]; exact hAr)

/-- **Lemma 4.7: the upper barrier is reached with small probability.** Under the Girsanov measure
`ℙ^{θ,1}`, the Brownian motion `B^{θ,1}_s = B_s − ∫_t^s I^h(θ; r, 1) dr` rises by `a > Λ₀ δ` on
`[t, t + δ]` with probability at most `e^{Λ₀² T / 2} √(2δ) / (a − Λ₀ δ)`. -/
theorem upper_prob {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t δ : ℝ≥0) (hδ : 0 < δ) (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (a : ℝ) (ha : M.Λ₀ * δ < a) :
    M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I
        {ω | ∃ s ∈ Icc t (t + δ), a ≤ S.B s ω - S.B t ω - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1}
      ≤ ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
          (a - M.Λ₀ * δ)) := by
  have hPprob := S.isProb
  have hΛ := L34.Λ₀_pos M hM
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg _
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have htT : t ≤ M.T := le_trans le_self_add htδ
  have htδ' : (t : ℝ) + δ ≤ M.T := by exact_mod_cast htδ
  set c : ℝ := a - M.Λ₀ * δ with hcdef
  have hc : 0 < c := by simp only [hcdef]; linarith
  -- reduce to an event about `B`
  set E := {ω | ∃ s ∈ Icc t (t + δ), c ≤ S.B s ω - S.B t ω} with hE
  have hsub : {ω | ∃ s ∈ Icc t (t + δ), a ≤ S.B s ω - S.B t ω -
      ∫ r in Icc (t : ℝ) s, M.Ih θ r 1} ⊆ E := by
    rintro ω ⟨s, hs, has⟩
    refine ⟨s, hs, ?_⟩
    have hts : (t : ℝ) ≤ s := by exact_mod_cast hs.1
    have hsδ : (s : ℝ) ≤ t + δ := by exact_mod_cast hs.2
    have hlow := Q47i.int_ge (f := fun r => M.Ih θ r 1) hts hΛ.le (fun r hr => by
      have := L25.Ih_bound M θ hM ⟨ht0.trans hr.1, hr.2.trans (hsδ.trans htδ')⟩ 1
      rw [abs_one, mul_one] at this
      linarith [(abs_le.1 this).1])
    have : M.Λ₀ * ((s : ℝ) - t) ≤ M.Λ₀ * δ := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
    simp only [hcdef]; linarith
  have hPE : S.P E ≤ ENNReal.ofReal (2 * δ / c ^ 2) := bm_sup_tail S.P S.B S.brownian t δ hδ hc
  set E' := toMeasurable S.P E
  have hPE' : S.P E' = S.P E := measure_toMeasurable E
  -- the deterministic quadratic variation
  set A : ℝ := ∫ r in Icc (t : ℝ) M.T, (M.Ih θ ((r.toNNReal : ℝ≥0) : ℝ) 1) ^ 2 with hAdef
  have hA : ∀ ω : Ω, (∫ r in Icc (t : ℝ) M.T,
      (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)) r.toNNReal ω) ^ 2) = A := fun ω => rfl
  have hAle : A ≤ M.Λ₀ ^ 2 * M.T := by
    have h := Q47i.int_le (f := fun r => (M.Ih θ ((r.toNNReal : ℝ≥0) : ℝ) 1) ^ 2)
      (a := (t : ℝ)) (b := M.T) (c := M.Λ₀ ^ 2) (by exact_mod_cast htT) (sq_nonneg _)
      (fun r hr => by
        have hr0 : 0 ≤ r := ht0.trans hr.1
        have hcoe : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
        have := L25.Ih_bound M θ hM (s := ((r.toNNReal : ℝ≥0) : ℝ))
          ⟨by rw [hcoe]; exact hr0, by rw [hcoe]; exact hr.2⟩ 1
        rw [abs_one, mul_one] at this
        have h2 := abs_le.1 this
        nlinarith)
    have : M.Λ₀ ^ 2 * ((M.T : ℝ) - t) ≤ M.Λ₀ ^ 2 * M.T :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  -- the density
  set d : Ω → ℝ := fun ω => Real.exp (I M.T ω - I t ω - (1 / 2) * A) with hd
  have hNm : Measurable (fun ω => I M.T ω - I t ω) :=
    (((hI.2.1 M.T).mono ((S.filt t).le M.T)).measurable).sub
      (((hI.2.1 t).mono ((S.filt t).le t)).measurable)
  have hdm : Measurable d := Real.measurable_exp.comp (hNm.sub measurable_const)
  -- second moment of the density
  set β : ℝ≥0 → Ω → ℝ := fun s ω => 2 * M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)) s ω
  have hβ : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |β r ω| ≤ 2 * M.Λ₀ := by
    intro r _ hr ω
    have := L25.Ih_bound M θ hM ⟨r.2, by exact_mod_cast hr⟩ 1
    rw [abs_one, mul_one] at this
    show |2 * M.Ih θ r 1| ≤ 2 * M.Λ₀
    rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hI2 : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t β) (fun s ω => 2 * I s ω) := by
    have h := ito_smul hI 2
    have heq : startAt t β = fun s ω => 2 * startAt t (M.alpha (fun _ _ => θ)
        (fun _ _ => (1 : ℝ))) s ω := by
      funext s ω; simp only [startAt, β]; split_ifs <;> simp
    rw [heq]; exact h
  have hunit := exp_bounded_unit_mean S t M.T htT β (fun s ω => 2 * I s ω) (2 * M.Λ₀) hβ hI2
  have hβA : ∀ ω, (∫ r in Icc (t : ℝ) M.T, (β r.toNNReal ω) ^ 2) = 4 * A := by
    intro ω
    rw [← hA ω, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    simp only [β]; ring
  have hsq : ∫⁻ ω, ENNReal.ofReal (d ω ^ 2) ∂S.P ≤ ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T)) := by
    calc ∫⁻ ω, ENNReal.ofReal (d ω ^ 2) ∂S.P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * I M.T ω - 2 * I t ω - (1 / 2) *
            ∫ r in Icc (t : ℝ) M.T, (β r.toNNReal ω) ^ 2)) *
            ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T)) ∂S.P := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hβA ω, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hd]
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          push_cast; linarith
      _ = ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hunit, one_mul]
  -- AM–GM with weight `e`
  set K2 : ℝ := Real.exp (M.Λ₀ ^ 2 * M.T / 2) with hK2
  have hK2p : 0 < K2 := Real.exp_pos _
  have hK2sq : Real.exp (M.Λ₀ ^ 2 * M.T) = K2 * K2 := by
    rw [hK2, ← Real.exp_add]; ring_nf
  set s2 : ℝ := Real.sqrt (2 * δ) with hs2
  have hs2p : 0 < s2 := Real.sqrt_pos.2 (by positivity)
  have hs2sq : s2 * s2 = 2 * δ := Real.mul_self_sqrt (by positivity)
  set e : ℝ := s2 / (c * K2) with he
  have hep : 0 < e := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (d ω) ≤
      ENNReal.ofReal (e / 2) * ENNReal.ofReal (d ω ^ 2) + ENNReal.ofReal (1 / (2 * e)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : 0 ≤ (e * d ω - 1) ^ 2 / (2 * e) := by positivity
    have hexp : (e * d ω - 1) ^ 2 / (2 * e) = e / 2 * d ω ^ 2 + 1 / (2 * e) - d ω := by
      field_simp; ring
    linarith
  have hQ : M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I E' =
      ∫⁻ ω in E', ENNReal.ofReal (d ω) ∂S.P := by
    rw [Model.girsanov, withDensity_apply _ (measurableSet_toMeasurable _ _)]
    rfl
  calc _ ≤ M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I E' :=
        measure_mono (hsub.trans (subset_toMeasurable _ _))
    _ = ∫⁻ ω in E', ENNReal.ofReal (d ω) ∂S.P := hQ
    _ ≤ ∫⁻ ω in E', (ENNReal.ofReal (e / 2) * ENNReal.ofReal (d ω ^ 2) +
          ENNReal.ofReal (1 / (2 * e))) ∂S.P := lintegral_mono hpt
    _ = ∫⁻ ω in E', ENNReal.ofReal (e / 2) * ENNReal.ofReal (d ω ^ 2) ∂S.P +
          ENNReal.ofReal (1 / (2 * e)) * S.P E' := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal (e / 2) * ENNReal.ofReal (K2 * K2) +
          ENNReal.ofReal (1 / (2 * e)) * ENNReal.ofReal (2 * δ / c ^ 2) := by
        rw [hPE', ← hK2sq]
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [he]
        field_simp
        rw [← hs2sq]
        ring

end Q47l
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t δ : ℝ≥0) (hδ : 0 < δ) (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (a : ℝ) (ha : M.Λ₀ * δ < a) :
    M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I
        {ω | ∃ s ∈ Icc t (t + δ), a ≤ S.B s ω - S.B t ω - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1}
      ≤ ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
          (a - M.Λ₀ * δ)) :=
  DynPrincipalAgent.HJB.Q47l.upper_prob M θ hM S t δ hδ htδ I hI a ha
