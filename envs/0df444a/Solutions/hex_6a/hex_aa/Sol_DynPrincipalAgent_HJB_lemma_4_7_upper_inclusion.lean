-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_upper_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:23:43.445476+00:00
-- url     : https://prove2.me/submissions/05088613-95ca-4819-8b68-94fba434fd24

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false

namespace LB

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma fC_meas (hM : M.A22) (θ : Θ) : Measurable (fun s => M.f θ s M.C₀) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma fC_bounds (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) :
    -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) := by
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  refine ⟨h2, ?_⟩
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma fC_ii (hM : M.A22) (θ : Θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    IntervalIntegrable (fun s => M.f θ s M.C₀) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (fC_meas M hM θ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have := fC_bounds M hM θ ⟨le_trans ha hr.1, le_trans hr.2 hb⟩
  have hp : 0 < 1 / M.Λ₀ := by have := Λ_pos M hM; positivity
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

lemma Lbar_sub (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    M.Lbar θ t - M.Lbar θ s = -∫ r in s..t, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [← intervalIntegral.integral_add_adjacent_intervals (fC_ii M hM θ hs hst ht)
    (fC_ii M hM θ (le_trans hs hst) ht le_rfl)]
  ring

theorem Lbar_bilip (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    (t - s) / M.Λ₀ ≤ M.Lbar θ t - M.Lbar θ s ∧ M.Lbar θ t - M.Lbar θ s ≤ M.Λ₀ * (t - s) := by
  rw [Lbar_sub M hM θ hs hst ht]
  have hi := fC_ii M hM θ hs hst ht
  have hb : ∀ r ∈ Icc s t, -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) :=
    fun r hr => fC_bounds M hM θ ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have up : (∫ r in s..t, M.f θ r M.C₀) ≤ ∫ r in s..t, -(1 / M.Λ₀) :=
    intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun r hr => (hb r hr).2
  have lo : (∫ r in s..t, -M.Λ₀) ≤ ∫ r in s..t, M.f θ r M.C₀ :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hi fun r hr => (hb r hr).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at up lo
  constructor
  · have : (t - s) / M.Λ₀ = (t - s) * (1 / M.Λ₀) := by ring
    linarith
  · linarith

end LB
end DynPrincipalAgent.HJB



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



open MeasureTheory Set Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q47a

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- `H̃(θ; r, z) ≥ −Λ₀ z²`: from `H ≥ 0` and `|I^h(z)| ≤ Λ₀ |z|`. -/
lemma Htil_ge (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    -(M.Λ₀ * z ^ 2) ≤ M.Htil θ r z := by
  have hH := (Q61e.H_bounds M θ hM hr z).1
  have hI := L25.Ih_bound M θ hM hr z
  unfold Model.H at hH
  unfold Model.Htil
  have h1 : z * M.Ih θ r z ≤ |z| * |M.Ih θ r z| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |z| * |M.Ih θ r z| ≤ |z| * (M.Λ₀ * |z|) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
  have h3 : |z| * (M.Λ₀ * |z|) = M.Λ₀ * z ^ 2 := by
    rw [mul_comm, mul_assoc, ← sq, sq_abs]
  linarith

/-- Lemma 4.7 (proof): for `t ≤ s ≤ t + δ` and `x ≤ L̲^θ_t + δ`, the state `X^{θ;t,x,C₀,1}` without its
martingale part stays within `C δ` of the lower barrier:
`x − ∫_t^s [f(θ; r, C₀) + H̃(θ; r, 1)] dr − L̲^θ_s ≤ (1 + Λ₁ + 2Λ₀) δ`. -/
theorem drift (hM : M.A22) (h31 : M.A31) (θ : Θ) {t s δ x : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hsδ : s ≤ t + δ) (hsT : s ≤ M.T) (hx : x ≤ M.Lund θ t + δ) :
    x - (∫ r in t..s, (M.f θ r M.C₀ + M.Htil θ r 1)) - M.Lund θ s ≤
      (1 + M.Λ₁ + 2 * M.Λ₀) * δ := by
  have hΛ := LB.Λ_pos M hM
  have hδ : 0 ≤ δ := by linarith
  -- the integral is at least `−2Λ₀ (s − t)` (or vanishes if not integrable)
  have hint : -(2 * M.Λ₀ * (s - t)) ≤ ∫ r in t..s, (M.f θ r M.C₀ + M.Htil θ r 1) := by
    by_cases hi : IntervalIntegrable (fun r => M.f θ r M.C₀ + M.Htil θ r 1) volume t s
    · have lo : (∫ r in t..s, -(2 * M.Λ₀)) ≤ ∫ r in t..s, (M.f θ r M.C₀ + M.Htil θ r 1) :=
        intervalIntegral.integral_mono_on hts intervalIntegrable_const hi fun r hr => by
          have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨ht.trans hr.1, hr.2.trans hsT⟩
          have h1 := (LB.fC_bounds M hM θ hr0).1
          have h2 := Htil_ge M hM θ hr0 1
          simp only [one_pow, mul_one] at h2
          linarith
      simp only [intervalIntegral.integral_const, smul_eq_mul] at lo
      linarith
    · rw [intervalIntegral.integral_undef hi]
      have : 0 ≤ 2 * M.Λ₀ * (s - t) := by have := sub_nonneg.2 hts; positivity
      linarith
  have hL := h31.Lund_lip θ t ⟨ht, hts.trans hsT⟩ s ⟨ht.trans hts, hsT⟩
  rw [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.2 hts)] at hL
  have hL' := (abs_le.1 hL).2
  have h1 : M.Λ₁ * (s - t) ≤ M.Λ₁ * δ := mul_le_mul_of_nonneg_left (by linarith) h31.Λ₁_pos.le
  have h2 : 2 * M.Λ₀ * (s - t) ≤ 2 * M.Λ₀ * δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end Q47a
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



open MeasureTheory Set Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q47b

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- `r ↦ I^h(θ; r, z)` is integrable on `[a, b] ⊆ [0, T]`. -/
lemma Ih_intOn (hM : M.A22) (z : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.Ih θ r z) (Icc a b) := by
  have hm : Measurable fun r => M.Ih θ (Q61h.clampT M r) z :=
    (Q61h.Ih_meas M θ hM).comp (measurable_id.prodMk measurable_const)
  refine Integrable.mono' (g := fun _ => M.Λ₀ * |z|)
    (integrableOn_const measure_Icc_lt_top.ne) (hm.aestronglyMeasurable.congr ?_) ?_
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => by
      rw [Q61h.clampT_eq M ⟨ha.trans hr.1, hr.2.trans hb⟩]
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => by
      rw [Real.norm_eq_abs]
      exact L25.Ih_bound M θ hM ⟨ha.trans hr.1, hr.2.trans hb⟩ z

/-- `r ↦ H̃(θ; r, z) = −h(θ; r, I^h(θ; r, z))` is integrable on `[a, b] ⊆ [0, T]`. -/
lemma Htil_intOn (hM : M.A22) (z : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.Htil θ r z) (Icc a b) := by
  have hm : Measurable fun r => -M.h θ (Q61h.clampT M r) (M.Ih θ (Q61h.clampT M r) z) := by
    have h1 : Measurable fun r => M.Ih θ (Q61h.clampT M r) z :=
      (Q61h.Ih_meas M θ hM).comp (measurable_id.prodMk measurable_const)
    exact (hM.h_meas.comp (measurable_const.prodMk ((Q61h.measurable_clampT M).prodMk h1))).neg
  have hb' : ∀ r ∈ Icc a b, ‖M.Htil θ r z‖ ≤ M.Λ₀ * z ^ 2 := by
    intro r hr
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨ha.trans hr.1, hr.2.trans hb⟩
    have h1 := Q47a.Htil_ge M hM θ hr0 z
    have h2 : M.Htil θ r z ≤ 0 := by
      unfold Model.Htil
      have := hM.h_nonneg θ r hr0 (M.Ih θ r z)
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by nlinarith [sq_nonneg z, L34.Λ₀_pos M hM]⟩
  refine Integrable.mono' (g := fun _ => M.Λ₀ * z ^ 2)
    (integrableOn_const measure_Icc_lt_top.ne) (hm.aestronglyMeasurable.congr ?_) ?_
  · rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun r hr => by
      rw [Q61h.clampT_eq M ⟨ha.trans hr.1, hr.2.trans hb⟩]; rfl
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall hb'

/-- **Lemma 4.7 (proof), event inclusion.** Let `x ≤ L̲^θ_t + δ` and `t + δ ≤ T`. For the contract
`(η, Z) ≡ (C₀, 1)` with stochastic integral `J`, if the agent's forward utility stays strictly above
the lower barrier on `[t, t + δ]`, then the Girsanov Brownian increment
`B^{θ,1}_s − B^{θ,1}_t = (J_s − J_t) − ∫_t^s I^h(θ; r, 1) dr` stays above `−C δ` on `[t, t + δ]`,
with `C = 1 + Λ₁ + 2Λ₀`. -/
theorem event_incl (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (δ x : ℝ)
    (hx : x ≤ M.Lund θ t + δ) (hδT : (t : ℝ) + δ ≤ M.T) (J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hpos : ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ →
      0 < M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) J s ω - M.Lund θ s) :
    ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ →
      -((1 + M.Λ₁ + 2 * M.Λ₀) * δ) <
        (J s ω - J t ω) - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 := by
  intro s hts hsδ
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsT : (s : ℝ) ≤ M.T := hsδ.trans hδT
  have hp := hpos s hts hsδ
  have hdr := Q47a.drift M hM h31 θ ht0 hts' hsδ hsT hx
  -- rewrite the drift integral
  have hf := (LB.fC_ii M hM θ ht0 hts' hsT)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hts'] at hf
  have hI := Ih_intOn M θ hM 1 ht0 hsT
  have hH := Htil_intOn M θ hM 1 ht0 hsT
  have hsplit : ∫ r in Icc (t : ℝ) s, M.drift θ (fun _ _ => M.C₀) (fun _ _ => 1) ω r =
      (∫ r in Icc (t : ℝ) s, (M.f θ r M.C₀ + M.Htil θ r 1)) +
        ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 := by
    rw [← integral_add (f := fun r => M.f θ r M.C₀ + M.Htil θ r 1) (hf.add hH) hI]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    simp only [Model.drift, Model.H, Model.Htil]
    ring
  have hii : ∫ r in (t : ℝ)..s, (M.f θ r M.C₀ + M.Htil θ r 1) =
      ∫ r in Icc (t : ℝ) s, (M.f θ r M.C₀ + M.Htil θ r 1) := by
    rw [intervalIntegral.integral_of_le hts', integral_Icc_eq_integral_Ioc]
  rw [hii] at hdr
  simp only [Model.fwd] at hp
  rw [hsplit] at hp
  linarith

end Q47b
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q47k

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- **Lemma 4.7: reaching the upper barrier requires a large Brownian increment.** Let
`x ≤ L̲^θ_t + δ` and `t + δ ≤ T`. For the contract `(η, Z) ≡ (C₀, 1)` with stochastic integral `J`, if
the agent's forward utility reaches the upper barrier at a time `s ∈ [t, t + δ]`, then the Girsanov
Brownian increment `B^{θ,1}_s − B^{θ,1}_t = (J_s − J_t) − ∫_t^s I^h(θ; r, 1) dr` is at least
`1/Λ₀ − (1 + Λ₁ + 2Λ₀) δ`. -/
theorem upper_incl (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (δ x : ℝ)
    (hx : x ≤ M.Lund θ t + δ) (hδT : (t : ℝ) + δ ≤ M.T) (J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (s : ℝ≥0) (hts : t ≤ s) (hsδ : (s : ℝ) ≤ t + δ)
    (hup : M.Lbar θ s ≤ M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) J s ω) :
    1 / M.Λ₀ - (1 + M.Λ₁ + 2 * M.Λ₀) * δ ≤
      (J s ω - J t ω) - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 := by
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsT : (s : ℝ) ≤ M.T := hsδ.trans hδT
  have hdr := Q47a.drift M hM h31 θ ht0 hts' hsδ hsT hx
  have hf := (LB.fC_ii M hM θ ht0 hts' hsT)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hts'] at hf
  have hI := Q47b.Ih_intOn M θ hM 1 ht0 hsT
  have hH := Q47b.Htil_intOn M θ hM 1 ht0 hsT
  have hsplit : ∫ r in Icc (t : ℝ) s, M.drift θ (fun _ _ => M.C₀) (fun _ _ => 1) ω r =
      (∫ r in Icc (t : ℝ) s, (M.f θ r M.C₀ + M.Htil θ r 1)) +
        ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 := by
    rw [← integral_add (f := fun r => M.f θ r M.C₀ + M.Htil θ r 1) (hf.add hH) hI]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    simp only [Model.drift, Model.H, Model.Htil]
    ring
  have hii : ∫ r in (t : ℝ)..s, (M.f θ r M.C₀ + M.Htil θ r 1) =
      ∫ r in Icc (t : ℝ) s, (M.f θ r M.C₀ + M.Htil θ r 1) := by
    rw [intervalIntegral.integral_of_le hts', integral_Icc_eq_integral_Ioc]
  rw [hii] at hdr
  -- the barrier gap at time `s`
  have hgap : M.Lund θ s + 1 / M.Λ₀ ≤ M.Lbar θ s := by
    have hs : (s : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨ht0.trans hts', hsT⟩
    have h1 := (h31.a27.R_bounds θ s hs).2
    have h2 := h31.c_ge θ s hs
    simp only [Model.Lund]; linarith
  simp only [Model.fwd] at hup
  rw [hsplit] at hup
  linarith

end Q47k
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (δ x : ℝ)
    (hx : x ≤ M.Lund θ t + δ) (hδT : (t : ℝ) + δ ≤ M.T) (J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (s : ℝ≥0) (hts : t ≤ s) (hsδ : (s : ℝ) ≤ t + δ)
    (hup : M.Lbar θ s ≤ M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) J s ω) :
    1 / M.Λ₀ - (1 + M.Λ₁ + 2 * M.Λ₀) * δ ≤
      (J s ω - J t ω) - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 :=
  DynPrincipalAgent.HJB.Q47k.upper_incl M θ hM h31 t δ x hx hδT J ω s hts hsδ hup
