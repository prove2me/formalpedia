-- Prove2me | solution 1 for DynPrincipalAgent.HJB.Htil_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:12:02.53518+00:00
-- url     : https://prove2.me/submissions/7067c7ef-bb89-4eca-873d-7ee94ddb5a78

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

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
namespace Q212

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- `(a - b)/Λ₀ ≤ h'(a) - h'(b) ≤ Λ₀ (a - b)` for `b ≤ a`. -/
lemma dh_incr (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {a b : ℝ} (hab : b ≤ a) :
    (a - b) / M.Λ₀ ≤ deriv (M.h θ s) a - deriv (M.h θ s) b ∧
      deriv (M.h θ s) a - deriv (M.h θ s) b ≤ M.Λ₀ * (a - b) := by
  have hΛ := L34.Λ₀_pos M hM
  obtain ⟨-, hd2⟩ := hM.h_diff θ s hs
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
  have g1 := hg hab
  have k1 := hk hab
  simp only at g1 k1
  constructor
  · rw [sub_div]; linarith
  · linarith

/-- (2.12): `1/Λ₀ ≤ ∂_z I^h ≤ Λ₀`, in difference form: for `z₂ ≤ z₁`,
`(z₁ - z₂)/Λ₀ ≤ I^h(z₁) - I^h(z₂) ≤ Λ₀ (z₁ - z₂)`. -/
lemma Ih_lip (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {z₁ z₂ : ℝ} (hz : z₂ ≤ z₁) :
    (z₁ - z₂) / M.Λ₀ ≤ M.Ih θ s z₁ - M.Ih θ s z₂ ∧
      M.Ih θ s z₁ - M.Ih θ s z₂ ≤ M.Λ₀ * (z₁ - z₂) := by
  have hΛ := L34.Λ₀_pos M hM
  have e1 := L25.dh_Ih M θ hM hs z₁
  have e2 := L25.dh_Ih M θ hM hs z₂
  have hmono := L34.dh_strictMono M hM θ hs
  have hab : M.Ih θ s z₂ ≤ M.Ih θ s z₁ := by
    rw [← hmono.le_iff_le, e1, e2]; exact hz
  have h := dh_incr M θ hM hs hab
  rw [e1, e2] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [div_le_iff₀ hΛ]; linarith
  · rw [div_le_iff₀ hΛ] at h1; linarith

/-- (2.12): `I^h` is uniformly continuous in `s` with modulus `Λ₀ ρ`. -/
lemma Ih_unif (hM : M.A22) {s s' : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (hs' : s' ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z - M.Ih θ s' z| ≤ M.Λ₀ * M.ρ |s - s'| := by
  have hΛ := L34.Λ₀_pos M hM
  set a := M.Ih θ s z
  set a' := M.Ih θ s' z
  have e1 : deriv (M.h θ s) a = z := L25.dh_Ih M θ hM hs z
  have e2 : deriv (M.h θ s') a' = z := L25.dh_Ih M θ hM hs' z
  have hu := hM.dh_unif θ s hs s' hs' a'
  -- `|a - a'| ≤ Λ₀ |h'_s(a) - h'_s(a')| = Λ₀ |h'_{s'}(a') - h'_s(a')|`
  have key : |a - a'| ≤ M.Λ₀ * |deriv (M.h θ s) a - deriv (M.h θ s) a'| := by
    rcases le_total a' a with h | h
    · have := (dh_incr M θ hM hs h).1
      rw [div_le_iff₀ hΛ] at this
      rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by
        have : 0 ≤ (a - a') / M.Λ₀ := div_nonneg (sub_nonneg.2 h) hΛ.le
        linarith [(dh_incr M θ hM hs h).1])]
      linarith
    · have := (dh_incr M θ hM hs h).1
      rw [div_le_iff₀ hΛ] at this
      rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos (by
        have : 0 ≤ (a' - a) / M.Λ₀ := div_nonneg (sub_nonneg.2 h) hΛ.le
        linarith [(dh_incr M θ hM hs h).1])]
      linarith
  rw [e1, ← e2] at key
  calc |a - a'| ≤ M.Λ₀ * |deriv (M.h θ s') a' - deriv (M.h θ s) a'| := key
    _ = M.Λ₀ * |deriv (M.h θ s) a' - deriv (M.h θ s') a'| := by rw [abs_sub_comm]
    _ ≤ M.Λ₀ * M.ρ |s - s'| := by gcongr

/-- Tangent-line inequality: `h(a) + h'(a)(α - a) ≤ h(α)`. -/
lemma tangent (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a α : ℝ) :
    M.h θ s a + deriv (M.h θ s) a * (α - a) ≤ M.h θ s α := by
  obtain ⟨hd1, -⟩ := hM.h_diff θ s hs
  have hmono := L34.dh_strictMono M hM θ hs
  rcases lt_trichotomy a α with h | h | h
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) h hd1.continuous.continuousOn
      hd1.differentiableOn
    rw [eq_div_iff (sub_ne_zero.2 h.ne')] at hcd
    have : deriv (M.h θ s) a ≤ deriv (M.h θ s) c := hmono.monotone hc.1.le
    nlinarith
  · rw [h]; simp
  · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.h θ s) h hd1.continuous.continuousOn
      hd1.differentiableOn
    rw [eq_div_iff (sub_ne_zero.2 h.ne')] at hcd
    have : deriv (M.h θ s) c ≤ deriv (M.h θ s) a := hmono.monotone hc.2.le
    nlinarith

/-- `H(w) - H(z)` is sandwiched between `I^h(z)(w - z)` and `I^h(w)(w - z)`. -/
lemma H_sandwich (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z w : ℝ) :
    M.Ih θ s z * (w - z) ≤ M.H θ s w - M.H θ s z := by
  have ht := tangent M θ hM hs (M.Ih θ s w) (M.Ih θ s z)
  rw [L25.dh_Ih M θ hM hs w] at ht
  unfold Model.H
  nlinarith

/-- (2.12): `∂_z H(θ; s, z) = I^h(θ; s, z)`. -/
lemma H_hasDerivAt (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    HasDerivAt (M.H θ s) (M.Ih θ s z) z := by
  have hΛ := L34.Λ₀_pos M hM
  rw [hasDerivAt_iff_isLittleO]
  have hbound : ∀ w, ‖M.H θ s w - M.H θ s z - (w - z) • M.Ih θ s z‖ ≤
      M.Λ₀ * ‖‖w - z‖ ^ 2‖ := by
    intro w
    have h1 := H_sandwich M θ hM hs z w
    have h2 := H_sandwich M θ hM hs w z
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_pow, abs_abs, sq_abs]
    rcases le_total z w with hzw | hzw
    · have hl := (Ih_lip M θ hM hs hzw).2
      rw [abs_le]; constructor <;> nlinarith
    · have hl := (Ih_lip M θ hM hs hzw).2
      rw [abs_le]; constructor <;> nlinarith
  have hO : (fun w => M.H θ s w - M.H θ s z - (w - z) • M.Ih θ s z) =O[𝓝 z]
      (fun w => ‖w - z‖ ^ 2) := Asymptotics.IsBigO.of_bound _ (Eventually.of_forall hbound)
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub z one_lt_two)

/-- (2.12): `|∂_z H(θ; s, z)| ≤ Λ₀ |z|`. -/
lemma H_deriv_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |deriv (M.H θ s) z| ≤ M.Λ₀ * |z| := by
  rw [(H_hasDerivAt M θ hM hs z).deriv]
  exact L25.Ih_bound M θ hM hs z

/-- (2.12): `0 < ∂_y I^f ≤ Λ₀`, in difference form: for `y₂ < y₁ ≤ f(θ; s, C₀)`,
`0 < I^f(y₁) - I^f(y₂) ≤ Λ₀ (y₁ - y₂)`. -/
lemma If_lip (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y₁ y₂ : ℝ} (hy : y₂ < y₁)
    (hy₁ : y₁ ≤ M.f θ s M.C₀) :
    0 < M.If θ s y₁ - M.If θ s y₂ ∧ M.If θ s y₁ - M.If θ s y₂ ≤ M.Λ₀ * (y₁ - y₂) := by
  have hΛ := L34.Λ₀_pos M hM
  obtain ⟨h1C, h1f⟩ := L34.If_spec M hM θ hs hy₁
  obtain ⟨h2C, h2f⟩ := L34.If_spec M hM θ hs (hy.le.trans hy₁)
  set a := M.If θ s y₁
  set b := M.If θ s y₂
  have hmono := L34.f_strictMonoOn M hM θ hs
  have hba : b < a := by
    rcases lt_or_ge b a with h | h
    · exact h
    · exfalso
      have := hmono.monotoneOn h1C h2C h
      rw [h1f, h2f] at this; linarith
  refine ⟨sub_pos.2 hba, ?_⟩
  obtain ⟨hd1, -⟩ := hM.f_diff θ s hs
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (M.f θ s) hba hd1.continuous.continuousOn
    hd1.differentiableOn
  rw [h1f, h2f, eq_div_iff (sub_ne_zero.2 hba.ne')] at hcd
  have hdc := hM.f_deriv_ge θ s hs c (hc.2.le.trans h1C)
  rw [div_le_iff₀ hΛ] at hdc
  nlinarith

end Q212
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
namespace Q212b

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma Ih_absdiff (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z₁ z₂ : ℝ) :
    |M.Ih θ s z₁ - M.Ih θ s z₂| ≤ M.Λ₀ * |z₁ - z₂| := by
  have hΛ := L34.Λ₀_pos M hM
  rcases le_total z₂ z₁ with h | h
  · obtain ⟨h1, h2⟩ := Q212.Ih_lip M θ hM hs h
    have : 0 ≤ (z₁ - z₂) / M.Λ₀ := div_nonneg (sub_nonneg.2 h) hΛ.le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.2 h)]; exact h2
  · obtain ⟨h1, h2⟩ := Q212.Ih_lip M θ hM hs h
    have : 0 ≤ (z₂ - z₁) / M.Λ₀ := div_nonneg (sub_nonneg.2 h) hΛ.le
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (sub_nonpos.2 h)]; linarith

lemma Ih_continuous (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    Continuous (M.Ih θ s) := by
  have : LipschitzWith (Real.toNNReal M.Λ₀) (M.Ih θ s) :=
    LipschitzWith.of_dist_le' fun x y => by
      simpa [Real.dist_eq] using Ih_absdiff M θ hM hs x y
  exact this.continuous

/-- `∂_z I^h(θ; s, z) = 1 / ∂²_α h(θ; s, I^h(θ; s, z))`. -/
lemma Ih_hasDerivAt (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    HasDerivAt (M.Ih θ s) (deriv (deriv (M.h θ s)) (M.Ih θ s z))⁻¹ z := by
  have hΛ := L34.Λ₀_pos M hM
  obtain ⟨-, hd2⟩ := hM.h_diff θ s hs
  have hpos : 0 < deriv (deriv (M.h θ s)) (M.Ih θ s z) :=
    lt_of_lt_of_le (by positivity) (hM.h_deriv2 θ s hs _).1
  exact HasDerivAt.of_local_left_inverse (Ih_continuous M θ hM hs).continuousAt
    (hd2 _).hasDerivAt hpos.ne' (Eventually.of_forall fun y => L25.dh_Ih M θ hM hs y)

lemma inv_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    1 / M.Λ₀ ≤ (deriv (deriv (M.h θ s)) a)⁻¹ ∧ (deriv (deriv (M.h θ s)) a)⁻¹ ≤ M.Λ₀ := by
  have hΛ := L34.Λ₀_pos M hM
  obtain ⟨h1, h2⟩ := hM.h_deriv2 θ s hs a
  have hpos : 0 < deriv (deriv (M.h θ s)) a := lt_of_lt_of_le (by positivity) h1
  constructor
  · rw [one_div]; exact inv_anti₀ hpos h2
  · have := inv_anti₀ (by positivity) h1
    simpa [one_div, inv_inv] using this

/-- (2.12): `I^h(θ; s, ·)` is differentiable with `1/Λ₀ ≤ ∂_z I^h ≤ Λ₀`. -/
theorem Ih_deriv (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    HasDerivAt (M.Ih θ s) (deriv (M.Ih θ s) z) z ∧
      1 / M.Λ₀ ≤ deriv (M.Ih θ s) z ∧ deriv (M.Ih θ s) z ≤ M.Λ₀ := by
  have hd := Ih_hasDerivAt M θ hM hs z
  rw [hd.deriv]
  exact ⟨hd, inv_bounds M θ hM hs _⟩

lemma Htil_hasDerivAt (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    HasDerivAt (M.Htil θ s) (-(z * (deriv (deriv (M.h θ s)) (M.Ih θ s z))⁻¹)) z := by
  obtain ⟨hd1, -⟩ := hM.h_diff θ s hs
  have hc := ((hd1 (M.Ih θ s z)).hasDerivAt.comp z (Ih_hasDerivAt M θ hM hs z)).neg
  rw [L25.dh_Ih M θ hM hs z] at hc
  exact hc

/-- (2.12): the properties of `H̃(θ; s, z) = −h(θ; s, I^h(θ; s, z))`. -/
theorem Htil_props (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    M.Htil θ s z ≤ M.Htil θ s 0 ∧ M.Htil θ s 0 = 0 ∧ M.H θ s 0 = 0 ∧ 0 ≤ M.H θ s z ∧
      HasDerivAt (M.Htil θ s) (deriv (M.Htil θ s) z) z ∧
      |deriv (M.Htil θ s) z| ≤ M.Λ₀ * |z| ∧
      z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * (-M.Htil θ s z) := by
  have h0 : M.Htil θ s 0 = 0 := by
    unfold Model.Htil; rw [L34.Ih_zero M hM θ hs, hM.h_zero θ s hs]; simp
  have hd := Htil_hasDerivAt M θ hM hs z
  refine ⟨?_, h0, L34.H_zero M hM θ hs, (Q61e.H_bounds M θ hM hs z).1, ?_, ?_, ?_⟩
  · rw [h0]; unfold Model.Htil; linarith [hM.h_nonneg θ s hs (M.Ih θ s z)]
  · rw [hd.deriv]; exact hd
  · rw [hd.deriv, abs_neg, abs_mul]
    obtain ⟨b1, b2⟩ := inv_bounds M θ hM hs (M.Ih θ s z)
    have hp : 0 ≤ (deriv (deriv (M.h θ s)) (M.Ih θ s z))⁻¹ := le_trans (by
      have := L34.Λ₀_pos M hM; positivity) b1
    rw [abs_of_nonneg hp, mul_comm]
    exact mul_le_mul_of_nonneg_right b2 (abs_nonneg z)
  · unfold Model.Htil; rw [neg_neg]; exact L25.z_sq_le M θ hM hs z

end Q212b
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    M.Htil θ s z ≤ M.Htil θ s 0 ∧ M.Htil θ s 0 = 0 ∧ M.H θ s 0 = 0 ∧ 0 ≤ M.H θ s z ∧
      HasDerivAt (M.Htil θ s) (deriv (M.Htil θ s) z) z ∧
      |deriv (M.Htil θ s) z| ≤ M.Λ₀ * |z| ∧
      z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * (-M.Htil θ s z) :=
  DynPrincipalAgent.HJB.Q212b.Htil_props M θ hM hs z
