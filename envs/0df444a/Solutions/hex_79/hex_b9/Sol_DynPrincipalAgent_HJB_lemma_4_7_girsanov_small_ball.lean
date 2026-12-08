-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_girsanov_small_ball
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:22:24.899879+00:00
-- url     : https://prove2.me/submissions/d30d7d20-77db-46a9-b9fc-494382738c95

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_7d.hex_9d.Thm_Peng1990_SMP_ito_add
import Theorems.hex_33.hex_22.Thm_Peng1990_SMP_ito_smul
import Theorems.hex_78.hex_42.Thm_Peng1990_SMP_ito_zero
import Theorems.hex_17.hex_7f.Thm_Peng1990_SMP_ito_zero_at_zero
import Theorems.hex_17.hex_b8.Thm_DynPrincipalAgent_HJB_ito_exists_filt
import Theorems.hex_24.hex_1b.Thm_DynPrincipalAgent_HJB_ito_indicator_pullout
import Theorems.hex_07.hex_70.Thm_DynPrincipalAgent_HJB_exp_qv_bounded_unit_mean
import Theorems.hex_cb.hex_aa.Thm_DynPrincipalAgent_HJB_exp_bmo_cond_unit_mean
import Theorems.hex_1f.hex_c6.Thm_DynPrincipalAgent_HJB_lemma_4_7_small_ball_sqrt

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
namespace Q61e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- `λ (f + H) ≤ ½ α² − ½ (α − λ z)²` with `α = I^h(z)`, `λ = Λ₀⁻³`. -/
lemma drift_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) (z : ℝ) :
    (1 / M.Λ₀ ^ 3) * (M.f θ s η + M.H θ s z) ≤
      (1 / 2) * (M.Ih θ s z) ^ 2 - (1 / 2) * (M.Ih θ s z - (1 / M.Λ₀ ^ 3) * z) ^ 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hz := L25.z_sq_le M θ hM hs z
  have hf := hM.f_le θ s hs η hη
  have hf0 : M.f θ s η ≤ 0 := hf.trans (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
  unfold Model.H
  set a := M.Ih θ s z
  set l : ℝ := 1 / M.Λ₀ ^ 3 with hl
  have hl0 : 0 < l := by positivity
  have h1 : l * z ^ 2 ≤ 2 * M.h θ s a := by
    rw [hl, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hl0.le, mul_nonpos_of_nonneg_of_nonpos hl0.le hf0]

/-- (2.12): `0 ≤ H(θ; s, z) ≤ Λ₀ z² / 2`. -/
lemma H_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    0 ≤ M.H θ s z ∧ M.H θ s z ≤ M.Λ₀ * z ^ 2 / 2 := by
  have hΛ := L34.Λ₀_pos M hM
  have hza := L25.dh_Ih M θ hM hs z
  have hlow := L25.h_lower M θ hM hs (M.Ih θ s z)
  have hmono := L34.dh_strictMono M hM θ hs
  obtain ⟨hd1, -⟩ := hM.h_diff θ s hs
  have h0 := hM.h_zero θ s hs
  unfold Model.H
  set a := M.Ih θ s z with ha
  constructor
  · -- `h(a) ≤ a h'(a) = a z` by the mean value theorem and monotonicity of `h'`
    rcases lt_trichotomy 0 a with hpos | hzero | hneg
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hpos hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hcd
      have : deriv (M.h θ s) c ≤ z := hza ▸ hmono.monotone hc.2.le
      nlinarith
    · rw [← hzero, h0]; simp
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) hneg hd1.continuous.continuousOn
        hd1.differentiableOn
      rw [h0, zero_sub, zero_sub, eq_div_iff (by linarith)] at hcd
      have : z ≤ deriv (M.h θ s) c := hza ▸ hmono.monotone hc.1.le
      nlinarith
  · rw [div_le_iff₀ (by positivity)] at hlow
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (a - M.Λ₀ * z)]

end Q61e
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q61h

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- Clamping a time into `[0, T]`. -/
def clampT (r : ℝ) : ℝ := max 0 (min r M.T)

lemma clampT_mem (r : ℝ) : clampT M r ∈ Icc (0:ℝ) M.T :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩

lemma clampT_eq {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : clampT M r = r := by
  unfold clampT; rw [min_eq_left hr.2, max_eq_right hr.1]

lemma measurable_clampT : Measurable (clampT M) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- `(s, z) ↦ I^h(θ; s, z)` is jointly measurable on `[0, T] × ℝ` (after clamping the time). -/
lemma Ih_meas (hM : M.A22) : Measurable (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) := by
  refine measurable_of_Iio fun x => ?_
  have hset : (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) ⁻¹' Iio x =
      {p : ℝ × ℝ | p.2 < deriv (M.h θ (clampT M p.1)) x} := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_setOf_eq]
    have hs := clampT_mem M p.1
    have hmono := L34.dh_strictMono M hM θ hs
    rw [← hmono.lt_iff_lt, L25.dh_Ih M θ hM hs]
  rw [hset]
  have hdh : Measurable (fun p : ℝ × ℝ => deriv (M.h θ (clampT M p.1)) x) :=
    hM.dh_meas.comp (measurable_const.prodMk (((measurable_clampT M).comp measurable_fst).prodMk
      measurable_const))
  exact measurableSet_lt measurable_snd hdh

/-- The drift `r ↦ f(θ; r, η_r) + H(θ; r, Z_r)` of a fixed type is integrable on `[a, b] ⊆ [0, T]`
when `η` is bounded and `Z` is square integrable there. -/
lemma drift_int (hM : M.A22) {Ω : Type} (η Z : ℝ≥0 → Ω → ℝ) (ω : Ω) {a b : ℝ≥0} (hb : b ≤ M.T)
    (K : ℝ) (hηm : Measurable fun r : ℝ => η (min r.toNNReal M.T) ω)
    (hZm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω)
    (hηb : ∀ s : ℝ≥0, a ≤ s → s ≤ b → -K ≤ η s ω ∧ η s ω ≤ M.C₀)
    (hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (a : ℝ) b)) :
    IntegrableOn (M.drift θ η Z ω) (Icc (a : ℝ) b) := by
  have hΛ := L34.Λ₀_pos M hM
  -- a measurable function agreeing with the drift on `[a, b]`
  set e : ℝ → ℝ := fun r => η (min r.toNNReal M.T) ω with he
  set z : ℝ → ℝ := fun r => Z (min r.toNNReal M.T) ω with hz
  set φ : ℝ → ℝ := fun r => M.f θ (clampT M r) (e r) +
    (z r * M.Ih θ (clampT M r) (z r) - M.h θ (clampT M r) (M.Ih θ (clampT M r) (z r))) with hφ
  have hφm : Measurable φ := by
    have hc := measurable_clampT M
    have hI : Measurable (fun r => M.Ih θ (clampT M r) (z r)) :=
      (Ih_meas M θ hM).comp (measurable_id.prodMk hZm)
    refine (hM.f_meas.comp (measurable_const.prodMk (hc.prodMk hηm))).add
      ((hZm.mul hI).sub (hM.h_meas.comp (measurable_const.prodMk (hc.prodMk hI))))
  have hab : ∀ r ∈ Icc (a : ℝ) b, r ∈ Icc (0:ℝ) M.T := fun r hr =>
    ⟨(NNReal.coe_nonneg a).trans hr.1, hr.2.trans (by exact_mod_cast hb)⟩
  have hmin : ∀ r ∈ Icc (a : ℝ) b, min r.toNNReal M.T = r.toNNReal := fun r hr =>
    min_eq_left (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hab r hr).1]; exact (hab r hr).2)
  have heq : EqOn (M.drift θ η Z ω) φ (Icc (a : ℝ) b) := by
    intro r hr
    simp only [Model.drift, Model.H, hφ, he, hz, hmin r hr, clampT_eq M (hab r hr)]
  refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_Icc
  -- domination
  set C : ℝ := |M.f θ 0 (-K)| + M.ρ M.T with hC
  refine Integrable.mono' ((integrableOn_const (C := C) (by simp)).add (hZ2.const_mul (M.Λ₀ / 2)))
    hφm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 := hab r hr
  rw [← heq hr]
  have hrnn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0.1
  have hηr := hηb r.toNNReal (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.1)
    (by rw [← NNReal.coe_le_coe, hrnn]; exact hr.2)
  have hH := Q61e.H_bounds M θ hM hr0 (Z r.toNNReal ω)
  have hf := hM.f_le θ r hr0 _ hηr.2
  have hfmono : M.f θ r (-K) ≤ M.f θ r (η r.toNNReal ω) :=
    (L34.f_strictMonoOn M hM θ hr0).monotoneOn (hηr.1.trans hηr.2) hηr.2 hηr.1
  have hfu := hM.f_unif θ r hr0 0 ⟨le_rfl, by positivity⟩ (-K) (hηr.1.trans hηr.2)
  have hρ : M.ρ |r - 0| ≤ M.ρ M.T := by
    rw [sub_zero, abs_of_nonneg hr0.1]
    exact hM.modulus.mono hr0.1 (by positivity : (0:ℝ) ≤ M.T) hr0.2
  have hf0 : M.f θ r (η r.toNNReal ω) ≤ 0 := hf.trans (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))
  simp only [Model.drift, Pi.add_apply, Real.norm_eq_abs]
  have h1 := (abs_le.1 hfu).1
  have h2 : |M.f θ 0 (-K)| ≥ -M.f θ 0 (-K) := neg_le_abs _
  rw [abs_le]
  constructor <;> nlinarith [hH.1, hH.2]

end Q61h
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace DsetL

def Dset (t r : ℝ≥0) : Set ℝ≥0 := insert t (insert r (range fun q : ℚ => (q : ℝ).toNNReal))

lemma Dset_countable (t r : ℝ≥0) : (Dset t r).Countable :=
  ((countable_range _).insert _).insert _

/-- A continuous path on `[t, r]` is `≤ 0` somewhere iff it is `< 1/(k+1)` at some point of the
countable set `Dset t r ∩ [t, r]`, for every `k`. -/
lemma exists_le_iff {p : ℝ≥0 → ℝ} {t r : ℝ≥0} (htr : t ≤ r) (hc : ContinuousOn p (Icc t r)) :
    (∃ s ∈ Icc t r, p s ≤ 0) ↔
      ∀ k : ℕ, ∃ q ∈ Dset t r ∩ Icc t r, p q < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨s, hs, hps⟩ k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hc s hs) _ hε
    rcases eq_or_lt_of_le htr with heq | hlt
    · refine ⟨t, ⟨mem_insert _ _, left_mem_Icc.2 htr⟩, ?_⟩
      have hst : s = t := le_antisymm (heq ▸ hs.2) hs.1
      rw [← hst]; linarith
    · set a : ℝ := max (t : ℝ) ((s : ℝ) - δ)
      set b : ℝ := min (r : ℝ) ((s : ℝ) + δ)
      have hab : a < b := by
        have h1 : (t : ℝ) < r := by exact_mod_cast hlt
        have h2 : (t : ℝ) ≤ s := by exact_mod_cast hs.1
        have h3 : (s : ℝ) ≤ r := by exact_mod_cast hs.2
        exact max_lt (lt_min h1 (by linarith)) (lt_min (by linarith) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      have hqt : (t : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
      have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg t).trans hqt.le
      have hqc : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
      have hqI : (q : ℝ).toNNReal ∈ Icc t r := by
        constructor
        · rw [← NNReal.coe_le_coe, hqc]; exact hqt.le
        · rw [← NNReal.coe_le_coe, hqc]; exact (lt_of_lt_of_le hq2 (min_le_left _ _)).le
      refine ⟨(q : ℝ).toNNReal, ⟨mem_insert_of_mem _ (mem_insert_of_mem _ ⟨q, rfl⟩), hqI⟩, ?_⟩
      have hd : dist ((q : ℝ).toNNReal) s < δ := by
        rw [NNReal.dist_eq, hqc, abs_lt]
        constructor
        · linarith [lt_of_le_of_lt (le_max_right _ _) hq1]
        · linarith [lt_of_lt_of_le hq2 (min_le_right _ _)]
      have := hcont hqI hd
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.2]
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, left_mem_Icc.2 htr⟩ hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hne m hm)
    obtain ⟨q, hq, hpq⟩ := h k
    have := hmin hq.2
    simp only [mem_setOf_eq] at this
    linarith



end DsetL
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace L47g

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The deterministic effort `I^h(θ; r, 1)` on `(t, t + δ]` (time clamped to `[0, T]`), `0` elsewhere. -/
noncomputable def gδ (t δ : ℝ≥0) : ℝ → ℝ :=
  fun r => if (t : ℝ) < r ∧ r ≤ ((t + δ : ℝ≥0) : ℝ) then M.Ih θ (Q61h.clampT M r) 1 else 0

lemma gδ_meas (hM : M.A22) (t δ : ℝ≥0) : Measurable (gδ M θ t δ) := by
  have h1 : Measurable (fun r : ℝ => M.Ih θ (Q61h.clampT M r) 1) :=
    (Q61h.Ih_meas M θ hM).comp (measurable_id.prodMk measurable_const)
  exact Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) h1 measurable_const

lemma gδ_bound (hM : M.A22) (t δ : ℝ≥0) (r : ℝ) : |gδ M θ t δ r| ≤ M.Λ₀ := by
  have hΛ : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one
  unfold gδ
  split_ifs
  · simpa using L25.Ih_bound M θ hM (Q61h.clampT_mem M r) 1
  · simpa using hΛ.le

lemma alpha_one {Ω : Type} (s : ℝ≥0) (ω : Ω) :
    M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)) s ω = M.Ih θ s 1 := rfl

/-- The integrand `I^h(θ; ·, 1) 1_{(t, t+δ]}` in the form of `ito_indicator_pullout`. -/
lemma Hδ_eq {Ω : Type} (t δ : ℝ≥0) (htδ : t + δ ≤ M.T) :
    (fun s (ω : Ω) => if t < s ∧ s ≤ t + δ then
        (univ : Set Ω).indicator (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) s) ω
        else 0) = fun (s : ℝ≥0) (_ : Ω) => gδ M θ t δ s := by
  funext s ω
  unfold gδ
  by_cases h : t < s ∧ s ≤ t + δ
  · have h' : (t : ℝ) < s ∧ (s : ℝ) ≤ ((t + δ : ℝ≥0) : ℝ) :=
      ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rw [if_pos h, if_pos h', indicator_of_mem (mem_univ _)]
    have hsT : (s : ℝ) ∈ Icc (0:ℝ) M.T := ⟨s.2, by exact_mod_cast h.2.trans htδ⟩
    simp only [startAt, if_pos h.1.le, alpha_one, Q61h.clampT_eq M hsT]
  · have h' : ¬ ((t : ℝ) < s ∧ (s : ℝ) ≤ ((t + δ : ℝ≥0) : ℝ)) := by
      rintro ⟨h1, h2⟩; exact h ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [if_neg h, if_neg h']

lemma Hδ_L2F (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t δ : ℝ≥0) :
    L2F (S.filt t) S.P M.T (fun (s : ℝ≥0) (_ : Ω) => gδ M θ t δ s) := by
  have := S.isProb
  refine ⟨?_, ?_⟩
  · intro i
    exact (((gδ_meas M θ hM t δ).comp (measurable_coe_nnreal_real.comp measurable_subtype_coe)).comp
      measurable_fst).stronglyMeasurable
  · have hb : ∀ s : ℝ, ‖gδ M θ t δ (s.toNNReal : ℝ)‖ₑ ^ 2 ≤ ENNReal.ofReal (M.Λ₀ ^ 2) := by
      intro s
      have h1 := gδ_bound M θ hM t δ (s.toNNReal : ℝ)
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    calc ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T, ‖gδ M θ t δ (s.toNNReal : ℝ)‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T, ENNReal.ofReal (M.Λ₀ ^ 2) ∂volume ∂S.P :=
          lintegral_mono fun ω => lintegral_mono fun s => hb s
      _ < ⊤ := by
          simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply MeasurableSet.univ,
            univ_inter]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

lemma ih_sq_int (hM : M.A22) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r : ℝ => (M.Ih θ r 1) ^ 2) (Ioc a b) := by
  have hm : Measurable (fun r : ℝ => (M.Ih θ (Q61h.clampT M r) 1) ^ 2) :=
    ((Q61h.Ih_meas M θ hM).comp (measurable_id.prodMk measurable_const)).pow_const 2
  have h1 : IntegrableOn (fun r : ℝ => (M.Ih θ (Q61h.clampT M r) 1) ^ 2) (Ioc a b) := by
    refine Integrable.mono' (integrableOn_const measure_Ioc_lt_top.ne (C := M.Λ₀ ^ 2))
      hm.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    have := L25.Ih_bound M θ hM (Q61h.clampT_mem M r) 1
    rw [abs_one, mul_one] at this
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  refine h1.congr_fun (fun r hr => ?_) measurableSet_Ioc
  have hr : r ∈ Icc (0:ℝ) M.T := ⟨ha.trans hr.1.le, hr.2.trans hb⟩
  simp only [Q61h.clampT_eq M hr]

/-- The tilted integrand `β = (p 1_{(t,t+δ]} + 1_{(t+δ,T]}) I^h(θ; ·, 1)` has
`∫_t^T β² = p² v₁ + v₂`. -/
lemma int_beta (hM : M.A22) {Ω : Type} (t δ : ℝ≥0) (htδ : t + δ ≤ M.T) (p : ℝ) (ω : Ω) :
    ∫ r in Icc (t : ℝ) M.T, ((fun (s : ℝ≥0) (_ : Ω) =>
        (if t < s ∧ s ≤ t + δ then p else 1) * M.Ih θ s 1) r.toNNReal ω) ^ 2 =
      p ^ 2 * (∫ r in Ioc (t : ℝ) ((t + δ : ℝ≥0) : ℝ), (M.Ih θ r 1) ^ 2) +
        ∫ r in Ioc ((t + δ : ℝ≥0) : ℝ) M.T, (M.Ih θ r 1) ^ 2 := by
  have ht1 : (t : ℝ) ≤ ((t + δ : ℝ≥0) : ℝ) := by exact_mod_cast le_self_add
  have ht2 : ((t + δ : ℝ≥0) : ℝ) ≤ M.T := by exact_mod_cast htδ
  have hi1 := ih_sq_int M θ hM (t : ℝ) ((t + δ : ℝ≥0) : ℝ) t.2 ht2
  have hi2 := ih_sq_int M θ hM ((t + δ : ℝ≥0) : ℝ) M.T (NNReal.coe_nonneg _) le_rfl
  have he1 : EqOn (fun r : ℝ => p ^ 2 * (M.Ih θ r 1) ^ 2) (fun r : ℝ => ((fun (s : ℝ≥0) (_ : Ω) =>
        (if t < s ∧ s ≤ t + δ then p else 1) * M.Ih θ s 1) r.toNNReal ω) ^ 2)
      (Ioc (t : ℝ) ((t + δ : ℝ≥0) : ℝ)) := by
    intro r hr
    have hr0 : 0 ≤ r := t.2.trans hr.1.le
    have hrc : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
    have hc : t < r.toNNReal ∧ r.toNNReal ≤ t + δ := by
      constructor
      · rw [← NNReal.coe_lt_coe, hrc]; exact hr.1
      · rw [← NNReal.coe_le_coe, hrc]; exact hr.2
    simp only [if_pos hc, hrc]
    ring
  have he2 : EqOn (fun r : ℝ => (M.Ih θ r 1) ^ 2) (fun r : ℝ => ((fun (s : ℝ≥0) (_ : Ω) =>
        (if t < s ∧ s ≤ t + δ then p else 1) * M.Ih θ s 1) r.toNNReal ω) ^ 2)
      (Ioc ((t + δ : ℝ≥0) : ℝ) M.T) := by
    intro r hr
    have hr0 : 0 ≤ r := (NNReal.coe_nonneg _).trans hr.1.le
    have hrc : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
    have hc : ¬ (t < r.toNNReal ∧ r.toNNReal ≤ t + δ) := by
      rintro ⟨_, h2⟩
      have : r ≤ ((t + δ : ℝ≥0) : ℝ) := by rw [← hrc]; exact_mod_cast h2
      linarith [hr.1]
    simp only [if_neg hc, hrc, one_mul]
  rw [integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioc_eq_Ioc ht1 ht2,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (IntegrableOn.congr_fun (hi1.const_mul (p ^ 2)) he1 measurableSet_Ioc)
      (hi2.congr_fun he2 measurableSet_Ioc),
    ← setIntegral_congr_fun measurableSet_Ioc he1, ← setIntegral_congr_fun measurableSet_Ioc he2,
    integral_const_mul]

/-- **Tilted unit mean.** With `N₁ = I_{t+δ} − I_t`, `N₂ = I_T − I_{t+δ}` (the Itô integrals of
`I^h(θ; ·, 1)`) and `v₁, v₂` the corresponding integrals of `I^h(θ; ·, 1)²`, for every `p ∈ ℝ`,
`E[exp(p N₁ + N₂ − (p² v₁ + v₂)/2)] = 1`. -/
theorem tilt (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t δ : ℝ≥0)
    (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I) (p : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (p * (I (t + δ) ω - I t ω) + (I M.T ω - I (t + δ) ω)
      - (1 / 2) * (p ^ 2 * (∫ r in Ioc (t : ℝ) ((t + δ : ℝ≥0) : ℝ), (M.Ih θ r 1) ^ 2) +
        ∫ r in Ioc ((t + δ : ℝ≥0) : ℝ) M.T, (M.Ih θ r 1) ^ 2))) ∂S.P = 1 := by
  have := S.isProb
  have hΛ : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one
  have htT : t ≤ M.T := le_self_add.trans htδ
  have h0' : ∀ s : ℝ≥0, s ≤ t → gδ M θ t δ s = 0 := by
    intro s hs
    have : ¬ ((t : ℝ) < s ∧ (s : ℝ) ≤ ((t + δ : ℝ≥0) : ℝ)) := fun h =>
      absurd (show t < s by exact_mod_cast h.1) (not_lt.2 hs)
    simp only [gδ, if_neg this]
  have h0 : ∀ s : ℝ≥0, s < t → ∀ ω : Ω, (fun (s : ℝ≥0) (_ : Ω) => gδ M θ t δ s) s ω = 0 :=
    fun s hs _ => h0' s hs.le
  obtain ⟨J', hJ'⟩ := ito_exists_filt S t M.T _ (Hδ_L2F M θ hM S t δ) h0
  have hJ'' : IsItoIntegral (S.filt t) S.P M.T S.B (fun s ω => if t < s ∧ s ≤ t + δ then
      (univ : Set Ω).indicator (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) s) ω
      else 0) J' := by
    rw [Hδ_eq M θ t δ htδ]; exact hJ'
  have hpull := ito_indicator_pullout S (a := t) (b := t + δ) le_self_add htδ MeasurableSet.univ
    hI hJ''
  have hz : IsItoIntegral (S.filt t) S.P M.T S.B (fun s ω => if 0 < s ∧ s ≤ t then
      (univ : Set Ω).indicator ((fun (s : ℝ≥0) (_ : Ω) => gδ M θ t δ s) s) ω else 0)
      (fun _ _ => 0) := by
    have heq : (fun s (ω : Ω) => if 0 < s ∧ s ≤ t then
        (univ : Set Ω).indicator ((fun (s : ℝ≥0) (_ : Ω) => gδ M θ t δ s) s) ω else 0) =
        fun _ _ => 0 := by
      funext s ω
      split_ifs with h
      · rw [indicator_of_mem (mem_univ _)]
        exact h0' s h.2
      · rfl
    rw [heq]; exact ito_zero
  have hpull0 := ito_indicator_pullout S (a := 0) (b := t) zero_le htT MeasurableSet.univ
    hJ' hz
  have hJ0 := ito_zero_at_zero hJ'
  have hJt : J' t =ᵐ[S.P] 0 := by
    filter_upwards [hpull0, hJ0] with ω h1 h2
    simp only [indicator_of_mem (mem_univ ω), Pi.zero_apply] at h1 h2 ⊢
    linarith
  have hadd := ito_add S.meas hI (ito_smul hJ' (p - 1))
  set β : ℝ≥0 → Ω → ℝ := fun s _ => (if t < s ∧ s ≤ t + δ then p else 1) * M.Ih θ s 1 with hβ
  have hβeq : startAt t β = fun s ω =>
      startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) s ω + (p - 1) * gδ M θ t δ s := by
    funext s ω
    by_cases hts : t ≤ s
    · simp only [startAt, if_pos hts, hβ, alpha_one]
      by_cases hc : t < s ∧ s ≤ t + δ
      · have hc' : (t : ℝ) < s ∧ (s : ℝ) ≤ ((t + δ : ℝ≥0) : ℝ) :=
          ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
        have hsT : (s : ℝ) ∈ Icc (0:ℝ) M.T := ⟨s.2, by exact_mod_cast hc.2.trans htδ⟩
        simp only [if_pos hc, gδ, if_pos hc', Q61h.clampT_eq M hsT]
        ring
      · have hc' : ¬ ((t : ℝ) < s ∧ (s : ℝ) ≤ ((t + δ : ℝ≥0) : ℝ)) := by
          rintro ⟨h1, h2⟩; exact hc ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        simp only [if_neg hc, gδ, if_neg hc']
        ring
    · simp only [startAt, if_neg hts, h0' s (not_le.1 hts).le]
      ring
  have hI3 : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t β)
      (fun s ω => I s ω + (p - 1) * J' s ω) := by
    rw [hβeq]; exact hadd
  set c : ℝ := ((|p| + 1) * M.Λ₀) ^ 2 with hc
  have hβk : ∀ ω, ∫⁻ r in Icc (t : ℝ) M.T, ‖β r.toNNReal ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (c * ((M.T : ℝ) - t)) := by
    intro ω
    have hb : ∀ r ∈ Icc (t : ℝ) M.T, ‖β r.toNNReal ω‖ₑ ^ 2 ≤ ENNReal.ofReal c := by
      intro r hr
      have hr0 : 0 ≤ r := t.2.trans hr.1
      have hrT : ((r.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0:ℝ) M.T := by
        rw [Real.coe_toNNReal r hr0]; exact ⟨hr0, hr.2⟩
      have h1 := L25.Ih_bound M θ hM hrT 1
      rw [abs_one, mul_one] at h1
      have h2 : |(if t < r.toNNReal ∧ r.toNNReal ≤ t + δ then p else 1)| ≤ |p| + 1 := by
        split_ifs
        · linarith [abs_nonneg p]
        · rw [abs_one]; linarith [abs_nonneg p]
      have h3 : |β r.toNNReal ω| ≤ (|p| + 1) * M.Λ₀ := by
        simp only [hβ, abs_mul]
        exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h3 2)
    calc ∫⁻ r in Icc (t : ℝ) M.T, ‖β r.toNNReal ω‖ₑ ^ 2
        ≤ ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal c := setLIntegral_mono' measurableSet_Icc hb
      _ = ENNReal.ofReal (c * ((M.T : ℝ) - t)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  have hU := exp_qv_bounded_unit_mean S t M.T htT β _ _ hβk hI3
  rw [← hU]
  refine lintegral_congr_ae ?_
  filter_upwards [hpull, hJt] with ω h1 h2
  simp only [indicator_of_mem (mem_univ ω), Pi.zero_apply] at h1 h2
  rw [int_beta M θ hM t δ htδ p ω, h1, h2]
  congr 2
  ring

lemma int_alpha_sq_le (hM : M.A22) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    0 ≤ ∫ r in Ioc a b, (M.Ih θ r 1) ^ 2 ∧
      ∫ r in Ioc a b, (M.Ih θ r 1) ^ 2 ≤ M.Λ₀ ^ 2 * (b - a) := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioc fun r _ => sq_nonneg _
  · have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc a b)
      (f := fun r => (M.Ih θ r 1) ^ 2) (C := M.Λ₀ ^ 2) measure_Ioc_lt_top (fun r hr => by
        have hr' : r ∈ Icc (0:ℝ) M.T := ⟨ha.trans hr.1.le, hr.2.trans hb⟩
        have := L25.Ih_bound M θ hM hr' 1
        rw [abs_one, mul_one] at this
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2)
    rw [Real.volume_real_Ioc_of_le hab] at h
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

/-- **Lemma 4.7, probability estimate** (proof, p. 43): under the Girsanov measure `ℙ^{θ,1}` of the
constant sensitivity `Z ≡ 1`, the process `B^{θ,1}_s = B_s − ∫^s I^h(θ; r, 1) dr` stays above
`B^{θ,1}_t − Kδ` on `[t, t+δ]` with probability at most `C √δ`, for `0 < δ ≤ 1`. -/
theorem small_ball (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t δ : ℝ≥0)
    (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1) (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I) (K : ℝ) (hK : 0 ≤ K) :
    M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I
        {ω | ∀ s ∈ Icc t (t + δ), -(K * δ) < S.B s ω - S.B t ω - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1}
      ≤ ENNReal.ofReal ((2 * (K + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ) := by
  have := S.isProb
  have hΛ : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one
  have htT : t ≤ M.T := le_self_add.trans htδ
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  have ht1 : (t : ℝ) ≤ ((t + δ : ℝ≥0) : ℝ) := by exact_mod_cast le_self_add
  have ht2 : ((t + δ : ℝ≥0) : ℝ) ≤ M.T := by exact_mod_cast htδ
  have htd : ((t + δ : ℝ≥0) : ℝ) = t + δ := NNReal.coe_add t δ
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I with hQ
  have hac : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  set K' : ℝ := K + M.Λ₀ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set A' : Set Ω := {ω | ∀ s ∈ Icc t (t + δ), -(K' * δ) < S.B s ω - S.B t ω} with hA'
  -- Step 1: the drift `∫ I^h(θ; r, 1) dr` is at most `Λ₀ δ` on `[t, t+δ]`
  have hsub : {ω | ∀ s ∈ Icc t (t + δ), -(K * δ) < S.B s ω - S.B t ω -
      ∫ r in Icc (t : ℝ) s, M.Ih θ r 1} ⊆ A' := by
    intro ω hω s hs
    have hst : (t : ℝ) ≤ s := by exact_mod_cast hs.1
    have hsd : (s : ℝ) ≤ t + δ := by rw [← htd]; exact_mod_cast hs.2
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (t : ℝ) s)
      (f := fun r => M.Ih θ r 1) (C := M.Λ₀) measure_Icc_lt_top (fun r hr => by
        have hr' : r ∈ Icc (0:ℝ) M.T := ⟨t.2.trans hr.1, hr.2.trans (by linarith)⟩
        have := L25.Ih_bound M θ hM hr' 1
        rwa [abs_one, mul_one, ← Real.norm_eq_abs] at this)
    rw [Real.volume_real_Icc_of_le hst, Real.norm_eq_abs] at h
    have h2 := (neg_abs_le _).trans' (neg_le_neg h)
    have h3 := hω s hs
    have : M.Λ₀ * ((s : ℝ) - t) ≤ M.Λ₀ * δ := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
    simp only [hK']
    nlinarith
  -- Step 2: a version of `A'` measurable for `𝓕^t_{t+δ}`
  set A3 : Set Ω := {ω | ¬ ∀ k : ℕ, ∃ q ∈ DsetL.Dset t (t + δ) ∩ Icc t (t + δ),
    S.B q ω - S.B t ω + K' * δ < 1 / ((k : ℝ) + 1)} with hA3
  have hBm : ∀ q ∈ Icc t (t + δ), Measurable[S.filt t (t + δ)] (fun ω => S.B q ω - S.B t ω) := by
    intro q hq
    have h1 : StronglyMeasurable[S.filt t q] (S.shiftB t q) :=
      Filtration.stronglyAdapted_natural _ q
    have h2 : Measurable[S.filt t (t + δ)] (S.shiftB t q) :=
      (h1.mono ((S.filt t).mono hq.2)).measurable
    have h3 : S.shiftB t q = fun ω => S.B q ω - S.B t ω := by
      funext ω; simp only [Setting.shiftB, max_eq_left hq.1]
    rwa [h3] at h2
  have hA3m : MeasurableSet[S.filt t (t + δ)] A3 := by
    have : A3 = (⋂ k : ℕ, ⋃ q ∈ DsetL.Dset t (t + δ) ∩ Icc t (t + δ),
        (fun ω => S.B q ω - S.B t ω + K' * δ) ⁻¹' Iio (1 / ((k : ℝ) + 1)))ᶜ := by
      ext ω; simp only [hA3, mem_setOf_eq, mem_compl_iff, mem_iInter, mem_iUnion, mem_preimage,
        mem_Iio, exists_prop]
    rw [this]
    refine MeasurableSet.compl (MeasurableSet.iInter fun k => ?_)
    refine MeasurableSet.biUnion ((DsetL.Dset_countable t (t + δ)).mono inter_subset_left)
      fun q hq => ?_
    exact ((hBm q hq.2).add_const _) measurableSet_Iio
  have hA3m' : MeasurableSet A3 := (S.filt t).le (t + δ) _ hA3m
  set Nc : Set Ω := {ω | ¬ Continuous (fun s => S.B s ω)} with hNc
  have hPN : S.P Nc = 0 := by
    have h := S.brownian.cont
    rw [ae_iff] at h
    exact h
  have hQN : Q Nc = 0 := hac hPN
  have hequiv : ∀ ω, Continuous (fun s => S.B s ω) → (ω ∈ A' ↔ ω ∈ A3) := by
    intro ω hc
    have hcon : ContinuousOn (fun s => S.B s ω - S.B t ω + K' * δ) (Icc t (t + δ)) :=
      ((hc.sub continuous_const).add continuous_const).continuousOn
    have key := DsetL.exists_le_iff (p := fun s => S.B s ω - S.B t ω + K' * δ) le_self_add hcon
    simp only [hA', hA3, mem_setOf_eq]
    rw [← key]
    constructor
    · rintro h ⟨s, hs, hle⟩; have := h s hs; linarith
    · intro h s hs; by_contra hle; push Not at hle; exact h ⟨s, hs, by linarith⟩
  have hQA : Q {ω | ∀ s ∈ Icc t (t + δ), -(K * δ) < S.B s ω - S.B t ω -
      ∫ r in Icc (t : ℝ) s, M.Ih θ r 1} ≤ Q A3 := by
    refine (measure_mono (fun ω hω => ?_)).trans ((measure_union_le A3 Nc).trans (by rw [hQN, add_zero]))
    by_cases hc : Continuous (fun s => S.B s ω)
    · exact Or.inl ((hequiv ω hc).1 (hsub hω))
    · exact Or.inr hc
  have hPA3 : S.P A3 ≤ ENNReal.ofReal (K' * Real.sqrt δ) := by
    have h1 : S.P A3 ≤ S.P A' := by
      refine (measure_mono (fun ω hω => ?_)).trans ((measure_union_le A' Nc).trans
        (by rw [hPN, add_zero]))
      by_cases hc : Continuous (fun s => S.B s ω)
      · exact Or.inl ((hequiv ω hc).2 hω)
      · exact Or.inr hc
    have h2 := lemma_4_7_small_ball_sqrt S.P S.B S.brownian t δ hδ K' hK'0
    refine h1.trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h2
  -- Step 3: the density, split at `t + δ`
  set α := M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)) with hα
  set v1 : ℝ := ∫ r in Ioc (t : ℝ) ((t + δ : ℝ≥0) : ℝ), (M.Ih θ r 1) ^ 2 with hv1
  set v2 : ℝ := ∫ r in Ioc ((t + δ : ℝ≥0) : ℝ) M.T, (M.Ih θ r 1) ^ 2 with hv2
  have hv : ∀ ω : Ω, ∫ r in Icc (t : ℝ) M.T, (α r.toNNReal ω) ^ 2 = v1 + v2 := by
    intro ω
    have h := int_beta M θ hM t δ htδ 1 ω
    simp only [ite_self, one_mul, one_pow] at h
    exact h
  have hv2' : ∀ ω : Ω, ∫ r in Icc ((t + δ : ℝ≥0) : ℝ) M.T, (α r.toNNReal ω) ^ 2 = v2 := by
    intro ω
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [hα, alpha_one, Real.coe_toNNReal r ((NNReal.coe_nonneg _).trans hr.1.le)]
  have hIad := hI.2.1
  have hIm : ∀ s, Measurable (I s) := fun s => ((hIad s).mono ((S.filt t).le s)).measurable
  set L : Ω → ℝ := fun ω => I (t + δ) ω - I t ω - (1 / 2) * v1 with hL
  set R : Ω → ℝ := fun ω => I M.T ω - I (t + δ) ω - (1 / 2) * v2 with hR
  have hLm : Measurable[S.filt t (t + δ)] L :=
    (((hIad (t + δ)).measurable).sub
      (((hIad t).mono ((S.filt t).mono le_self_add)).measurable)).sub_const _
  set E : Set Ω := L ⁻¹' Iic (Real.log 2) with hE
  have hEm : MeasurableSet[S.filt t (t + δ)] E := hLm measurableSet_Iic
  have hEm' : MeasurableSet E := (S.filt t).le (t + δ) _ hEm
  have hRm : Measurable R := ((hIm M.T).sub (hIm (t + δ))).sub_const _
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
  have hsq1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  set p : ℝ := 2 / Real.sqrt δ with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hsq]; linarith
  set c0 : ℝ := (p ^ 2 - p) * v1 / 2 - (p - 1) * Real.log 2 with hc0
  set tl : Ω → ℝ := fun ω => p * (I (t + δ) ω - I t ω) + (I M.T ω - I (t + δ) ω)
      - (1 / 2) * (p ^ 2 * v1 + v2) with htl
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (I M.T ω - I t ω - (1 / 2) *
      ∫ r in Icc (t : ℝ) M.T, (α r.toNNReal ω) ^ 2)) ≤
      E.indicator (fun ω => 2 * ENNReal.ofReal (Real.exp (R ω))) ω +
        ENNReal.ofReal (Real.exp c0) * ENNReal.ofReal (Real.exp (tl ω)) := by
    intro ω
    rw [hv ω]
    have hsplit : I M.T ω - I t ω - (1 / 2) * (v1 + v2) = L ω + R ω := by simp only [hL, hR]; ring
    rw [hsplit]
    by_cases hLω : L ω ≤ Real.log 2
    · rw [indicator_of_mem (show ω ∈ E from hLω)]
      refine le_trans ?_ le_self_add
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.exp_add]
      have : Real.exp (L ω) ≤ 2 := by
        calc Real.exp (L ω) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hLω
          _ = 2 := Real.exp_log (by norm_num)
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    · rw [indicator_of_notMem (show ω ∉ E from hLω), zero_add,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      push Not at hLω
      have h1 : c0 + tl ω = p * L ω + R ω - (p - 1) * Real.log 2 := by
        simp only [hc0, htl, hL, hR]; ring
      rw [h1]
      nlinarith
  -- the conditional unit mean on `[t + δ, T]`
  have hbmo : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (M.Λ₀ ^ 2 * M.T) * S.P A := by
    intro s _ hsT A _
    have hin : ∀ ω, ∫⁻ r in Icc (s : ℝ) M.T, ‖α r.toNNReal ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (M.Λ₀ ^ 2 * M.T) := by
      intro ω
      have hb : ∀ r ∈ Icc (s : ℝ) M.T, ‖α r.toNNReal ω‖ₑ ^ 2 ≤ ENNReal.ofReal (M.Λ₀ ^ 2) := by
        intro r hr
        have hr0 : 0 ≤ r := s.2.trans hr.1
        have hrT : ((r.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0:ℝ) M.T := by
          rw [Real.coe_toNNReal r hr0]; exact ⟨hr0, hr.2⟩
        have h1 := L25.Ih_bound M θ hM hrT 1
        rw [abs_one, mul_one] at h1
        rw [hα, alpha_one, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h1 2)
      calc ∫⁻ r in Icc (s : ℝ) M.T, ‖α r.toNNReal ω‖ₑ ^ 2
          ≤ ∫⁻ r in Icc (s : ℝ) M.T, ENNReal.ofReal (M.Λ₀ ^ 2) :=
            setLIntegral_mono' measurableSet_Icc hb
        _ = ENNReal.ofReal (M.Λ₀ ^ 2 * ((M.T : ℝ) - s)) := by
            rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (M.Λ₀ ^ 2 * M.T) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            linarith [s.2]
    calc ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ∫⁻ ω in A, ENNReal.ofReal (M.Λ₀ ^ 2 * M.T) ∂S.P := lintegral_mono fun ω => hin ω
      _ = _ := by rw [setLIntegral_const]
  have hcond := exp_bmo_cond_unit_mean S t M.T htT α I _ hbmo hI (t + δ) le_self_add htδ
    (E ∩ A3) (hEm.inter hA3m)
  have hcond' : ∫⁻ ω in E ∩ A3, ENNReal.ofReal (Real.exp (R ω)) ∂S.P = S.P (E ∩ A3) := by
    rw [← hcond]
    refine lintegral_congr fun ω => ?_
    rw [hv2' ω]
  have htilt := tilt M θ hM S t δ htδ I hI p
  -- assemble
  have hmain : Q A3 ≤ 2 * S.P (E ∩ A3) + ENNReal.ofReal (Real.exp c0) := by
    rw [hQ, Model.girsanov, withDensity_apply _ hA3m']
    calc ∫⁻ ω in A3, ENNReal.ofReal (Real.exp (I M.T ω - I t ω - (1 / 2) *
          ∫ r in Icc (t : ℝ) M.T, (α r.toNNReal ω) ^ 2)) ∂S.P
        ≤ ∫⁻ ω in A3, (E.indicator (fun ω => 2 * ENNReal.ofReal (Real.exp (R ω))) ω +
            ENNReal.ofReal (Real.exp c0) * ENNReal.ofReal (Real.exp (tl ω))) ∂S.P :=
          lintegral_mono fun ω => hpt ω
      _ = ∫⁻ ω in A3, E.indicator (fun ω => 2 * ENNReal.ofReal (Real.exp (R ω))) ω ∂S.P +
            ∫⁻ ω in A3, ENNReal.ofReal (Real.exp c0) * ENNReal.ofReal (Real.exp (tl ω)) ∂S.P := by
          refine lintegral_add_left ?_ _
          exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp hRm))).indicator hEm'
      _ ≤ 2 * S.P (E ∩ A3) + ENNReal.ofReal (Real.exp c0) := by
          gcongr
          · rw [lintegral_indicator hEm', Measure.restrict_restrict hEm',
              lintegral_const_mul' 2 _ (by norm_num), hcond']
          · calc ∫⁻ ω in A3, ENNReal.ofReal (Real.exp c0) * ENNReal.ofReal (Real.exp (tl ω)) ∂S.P
                ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp c0) * ENNReal.ofReal (Real.exp (tl ω)) ∂S.P :=
                  setLIntegral_le_lintegral _ _
              _ = ENNReal.ofReal (Real.exp c0) := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  simp only [htl]
                  rw [htilt, mul_one]
  -- numerics
  have hv1b := int_alpha_sq_le M θ hM (t : ℝ) ((t + δ : ℝ≥0) : ℝ) t.2 ht1 ht2
  have hv1le : v1 ≤ M.Λ₀ ^ 2 * δ := by
    have h := hv1b.2
    have e : ((t + δ : ℝ≥0) : ℝ) - t = δ := by rw [htd]; ring
    rw [e] at h; exact h
  have hv10 : 0 ≤ v1 := hv1b.1
  have hp2 : p ^ 2 * δ = 4 := by
    rw [hp, div_pow, Real.sq_sqrt hδ0.le]; field_simp; norm_num
  have hc0b : Real.exp c0 ≤ 2 * Real.exp (2 * M.Λ₀ ^ 2) * Real.sqrt δ := by
    have h1 : (p ^ 2 - p) * v1 / 2 ≤ 2 * M.Λ₀ ^ 2 := by
      have : (p ^ 2 - p) * v1 ≤ p ^ 2 * (M.Λ₀ ^ 2 * δ) := by
        have hpp : 0 ≤ p ^ 2 - p := by nlinarith
        calc (p ^ 2 - p) * v1 ≤ p ^ 2 * v1 := by nlinarith
          _ ≤ p ^ 2 * (M.Λ₀ ^ 2 * δ) := mul_le_mul_of_nonneg_left hv1le (sq_nonneg _)
      nlinarith
    have hl2 : (1:ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h2 : Real.exp (-(p * Real.log 2)) ≤ 1 / (p * Real.log 2) := by
      have hpos : 0 < p * Real.log 2 := by positivity
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le hpos ?_
      linarith [Real.add_one_le_exp (p * Real.log 2)]
    have h3 : 1 / (p * Real.log 2) ≤ Real.sqrt δ := by
      rw [div_le_iff₀ (by positivity), hp]
      field_simp
      nlinarith
    have hsplit : c0 = (p ^ 2 - p) * v1 / 2 + Real.log 2 + (-(p * Real.log 2)) := by
      rw [hc0]; ring
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
    have e1 := Real.exp_le_exp.2 h1
    have e2 := h2.trans h3
    have := Real.exp_pos ((p ^ 2 - p) * v1 / 2)
    have := Real.exp_pos (-(p * Real.log 2))
    nlinarith
  calc Q {ω | ∀ s ∈ Icc t (t + δ), -(K * δ) < S.B s ω - S.B t ω -
        ∫ r in Icc (t : ℝ) s, M.Ih θ r 1}
      ≤ Q A3 := hQA
    _ ≤ 2 * S.P (E ∩ A3) + ENNReal.ofReal (Real.exp c0) := hmain
    _ ≤ 2 * ENNReal.ofReal (K' * Real.sqrt δ) +
          ENNReal.ofReal (2 * Real.exp (2 * M.Λ₀ ^ 2) * Real.sqrt δ) := by
        gcongr
        · exact (measure_mono inter_subset_right).trans hPA3
    _ = ENNReal.ofReal ((2 * (K + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hK']; ring

end L47g
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t δ : ℝ≥0)
    (hδ : 0 < δ) (hδ1 : (δ : ℝ) ≤ 1) (htδ : t + δ ≤ M.T) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I) (K : ℝ) (hK : 0 ≤ K) :
    M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I
        {ω | ∀ s ∈ Icc t (t + δ), -(K * δ) < S.B s ω - S.B t ω - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1}
      ≤ ENNReal.ofReal ((2 * (K + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ) :=
  DynPrincipalAgent.HJB.L47g.small_ball M θ hM S t δ hδ hδ1 htδ I hI K hK
