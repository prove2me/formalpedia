-- Prove2me | solution 1 for RiskBasedADL.four_way_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:22:03.029354+00:00
-- url     : https://prove2.me/submissions/2309d121-cf02-4aba-9341-d700f36da4b7

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Theorems.hex_29.hex_4a.Thm_RiskBasedADL_demand_function_properties
import Theorems.hex_42.hex_af.Thm_RiskBasedADL_minimax_solution
import Theorems.hex_8c.hex_f0.Thm_RiskBasedADL_waterfilling_pointwise_optimal
import Theorems.hex_be.hex_a0.Thm_RiskBasedADL_expected_loss_minimizer_equalizes_leverage

open MeasureTheory

namespace RiskBasedADL.SingleAssetModel

variable {n : ℕ} (M : SingleAssetModel n)

lemma core_nonempty (h21 : M.Assumption21) : Nonempty (Fin n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ∑ i, M.q i = 0 := by simp
  have := M.Q_pos
  unfold Assumption21 at h21
  linarith

lemma core_c_pos (h22 : M.Assumption22) (i : Fin n) : 0 < M.E i / M.pτ :=
  div_pos (h22 i) M.pτ_pos

lemma core_lev_le_iff (h22 : M.Assumption22) (i : Fin n) (x t : ℝ) :
    M.lev i x ≤ t ↔ M.q i - M.E i / M.pτ * t ≤ x := by
  have hE := h22 i
  have hp := M.pτ_pos
  unfold lev
  rw [div_le_iff₀ hE]
  have e : M.E i / M.pτ * t = (t * M.E i) / M.pτ := by ring
  rw [e]
  constructor
  · intro h
    have : M.q i - x ≤ t * M.E i / M.pτ := by rw [le_div_iff₀ hp]; linarith
    linarith
  · intro h
    have : M.q i - x ≤ t * M.E i / M.pτ := by linarith
    rw [le_div_iff₀ hp] at this
    linarith

lemma core_lev_lt_iff (h22 : M.Assumption22) (i : Fin n) (x t : ℝ) :
    M.lev i x < t ↔ M.q i - M.E i / M.pτ * t < x := by
  have hE := h22 i
  have hp := M.pτ_pos
  unfold lev
  rw [div_lt_iff₀ hE]
  have e : M.E i / M.pτ * t = (t * M.E i) / M.pτ := by ring
  rw [e]
  constructor
  · intro h
    have : M.q i - x < t * M.E i / M.pτ := by rw [lt_div_iff₀ hp]; linarith
    linarith
  · intro h
    have : M.q i - x < t * M.E i / M.pτ := by linarith
    rw [lt_div_iff₀ hp] at this
    linarith

lemma core_lev_eq (h22 : M.Assumption22) (i : Fin n) (t : ℝ) :
    M.lev i (M.q i - M.E i / M.pτ * t) = t := by
  have hE := h22 i
  have hp := M.pτ_pos
  unfold lev
  field_simp
  ring

lemma core_lev0_pos (h22 : M.Assumption22) (i : Fin n) : 0 < M.lev i 0 := by
  unfold lev
  have := M.q_pos i
  have := M.pτ_pos
  have := h22 i
  rw [sub_zero]
  positivity

lemma core_le_maxLev0 (i : Fin n) : M.lev i 0 ≤ M.maxLev0 := by
  unfold maxLev0
  exact le_ciSup (f := fun j => M.lev j 0) (Set.finite_range _).bddAbove i

lemma core_lev_le_maxLev (x : Fin n → ℝ) (i : Fin n) : M.lev i (x i) ≤ M.maxLev x := by
  unfold maxLev
  exact le_ciSup (f := fun j => M.lev j (x j)) (Set.finite_range _).bddAbove i

lemma core_exists_max (h21 : M.Assumption21) : ∃ i, M.lev i 0 = M.maxLev0 := by
  have := M.core_nonempty h21
  exact exists_eq_ciSup_of_finite

lemma core_maxLev0_pos (h21 : M.Assumption21) (h22 : M.Assumption22) : 0 < M.maxLev0 := by
  obtain ⟨i, hi⟩ := M.core_exists_max h21
  rw [← hi]
  exact M.core_lev0_pos h22 i

lemma core_yCap_nonneg (t : ℝ) (i : Fin n) : 0 ≤ M.yCap t i := le_max_right _ _

lemma core_yCap_le (h22 : M.Assumption22) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    M.yCap t i ≤ M.q i := by
  unfold yCap
  have := M.core_c_pos h22 i
  have := M.q_pos i
  apply max_le
  · nlinarith
  · linarith

lemma core_yCap_eq_zero_iff (h22 : M.Assumption22) (t : ℝ) (i : Fin n) :
    M.yCap t i = 0 ↔ M.lev i 0 ≤ t := by
  rw [core_lev_le_iff M h22]
  unfold yCap
  rw [max_eq_right_iff]

lemma core_yCap_pos (t : ℝ) (i : Fin n) (h : 0 < M.yCap t i) :
    M.yCap t i = M.q i - M.E i / M.pτ * t := by
  unfold yCap at *
  rcases le_total (M.q i - M.E i / M.pτ * t) 0 with h' | h'
  · rw [max_eq_right h'] at h; exact absurd h (lt_irrefl 0)
  · exact max_eq_left h'

/-- residual position under the cap -/
lemma core_resid_le (h22 : M.Assumption22) (t : ℝ) (i : Fin n) :
    M.q i - M.yCap t i ≤ M.E i / M.pτ * t := by
  unfold yCap
  have := le_max_left (M.q i - M.E i / M.pτ * t) 0
  linarith

lemma core_G_continuous : Continuous M.G := by
  unfold G yCap
  fun_prop

lemma core_G_antitone (h22 : M.Assumption22) : Antitone M.G := by
  intro a b hab
  unfold G
  apply Finset.sum_le_sum
  intro i _
  unfold yCap
  have := M.core_c_pos h22 i
  apply max_le_max _ le_rfl
  nlinarith

lemma core_G_zero : M.G 0 = ∑ i, M.q i := by
  unfold G yCap
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_zero, sub_zero]
  exact max_eq_left (M.q_pos i).le

lemma core_G_eq_zero (h22 : M.Assumption22) {t : ℝ} (ht : M.maxLev0 ≤ t) : M.G t = 0 := by
  unfold G
  apply Finset.sum_eq_zero
  intro i _
  rw [core_yCap_eq_zero_iff M h22]
  exact (M.core_le_maxLev0 i).trans ht

lemma core_G_strictAntiOn (h21 : M.Assumption21) (h22 : M.Assumption22) :
    StrictAntiOn M.G (Set.Icc 0 M.maxLev0) := by
  intro a ha b hb hab
  obtain ⟨i0, hi0⟩ := M.core_exists_max h21
  unfold G
  apply Finset.sum_lt_sum
  · intro i _
    unfold yCap
    have := M.core_c_pos h22 i
    apply max_le_max _ le_rfl
    nlinarith
  · refine ⟨i0, Finset.mem_univ _, ?_⟩
    have hpos : 0 < M.yCap a i0 := by
      rcases (M.core_yCap_nonneg a i0).lt_or_eq with h | h
      · exact h
      · exfalso
        have := (M.core_yCap_eq_zero_iff h22 a i0).1 h.symm
        rw [hi0] at this
        linarith [hb.2]
    have ha' := M.core_yCap_pos a i0 hpos
    have hc := M.core_c_pos h22 i0
    rw [ha']
    rw [ha'] at hpos
    unfold yCap
    apply max_lt
    · nlinarith
    · exact hpos

lemma core_G_gt_of_nonpos (h21 : M.Assumption21) (h22 : M.Assumption22) {t : ℝ} (ht : t ≤ 0) :
    M.Q < M.G t := by
  have := M.core_G_antitone h22 ht
  rw [core_G_zero] at this
  unfold Assumption21 at h21
  linarith

lemma core_root_mem (h21 : M.Assumption21) (h22 : M.Assumption22) {t : ℝ} (hG : M.G t = M.Q) :
    t ∈ Set.Ioo 0 M.maxLev0 := by
  constructor
  · by_contra h
    push Not at h
    have := M.core_G_gt_of_nonpos h21 h22 h
    linarith
  · by_contra h
    push Not at h
    have := M.core_G_eq_zero h22 h
    have := M.Q_pos
    linarith

lemma core_root_unique (h21 : M.Assumption21) (h22 : M.Assumption22) {t t' : ℝ}
    (hG : M.G t = M.Q) (hG' : M.G t' = M.Q) : t = t' := by
  have h1 := M.core_root_mem h21 h22 hG
  have h2 := M.core_root_mem h21 h22 hG'
  exact (M.core_G_strictAntiOn h21 h22).injOn ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ (hG.trans hG'.symm)

lemma core_root_exists (h21 : M.Assumption21) (h22 : M.Assumption22) :
    ∃ t, t ∈ Set.Ioo 0 M.maxLev0 ∧ M.G t = M.Q := by
  have hm := M.core_maxLev0_pos h21 h22
  have hsub := intermediate_value_Icc' hm.le (M.core_G_continuous.continuousOn)
  have hQ : M.Q ∈ Set.Icc (M.G M.maxLev0) (M.G 0) := by
    rw [core_G_eq_zero M h22 le_rfl, core_G_zero]
    exact ⟨M.Q_pos.le, h21.le⟩
  obtain ⟨t, _, ht⟩ := hsub hQ
  exact ⟨t, M.core_root_mem h21 h22 ht, ht⟩

lemma core_yCap_feasible (h22 : M.Assumption22) {t : ℝ} (ht : 0 ≤ t) (hG : M.G t = M.Q) :
    M.yCap t ∈ M.feasible :=
  ⟨hG, fun i => ⟨M.core_yCap_nonneg t i, M.core_yCap_le h22 ht i⟩⟩

lemma core_lev_yCap_le (h22 : M.Assumption22) (t : ℝ) (i : Fin n) : M.lev i (M.yCap t i) ≤ t := by
  rw [core_lev_le_iff M h22]
  exact le_max_left _ _

lemma core_lev_yCap_pos (h22 : M.Assumption22) (t : ℝ) (i : Fin n) (h : 0 < M.yCap t i) :
    M.lev i (M.yCap t i) = t := by
  rw [M.core_yCap_pos t i h]
  exact M.core_lev_eq h22 i t

/-! ### Minimax (Lemma A.4, Proposition A.6) -/

lemma core_cap_forces (h22 : M.Assumption22) (x : Fin n → ℝ) (hx : x ∈ M.feasible) (t : ℝ)
    (ht : M.maxLev x ≤ t) : (∀ i, M.yCap t i ≤ x i) ∧ ∑ i, M.yCap t i ≤ M.Q := by
  have h1 : ∀ i, M.yCap t i ≤ x i := by
    intro i
    have := (M.core_lev_le_maxLev x i).trans ht
    rw [core_lev_le_iff M h22] at this
    exact max_le this (hx.2 i).1
  refine ⟨h1, ?_⟩
  rw [← hx.1]
  exact Finset.sum_le_sum fun i _ => h1 i

lemma core_maxLev_yCap (h21 : M.Assumption21) (h22 : M.Assumption22) {t : ℝ}
    (hG : M.G t = M.Q) : M.maxLev (M.yCap t) = t := by
  have := M.core_nonempty h21
  apply le_antisymm
  · exact ciSup_le fun i => M.core_lev_yCap_le h22 t i
  · obtain ⟨i, hi⟩ : ∃ i, 0 < M.yCap t i := by
      by_contra h
      push Not at h
      have : M.G t ≤ 0 := Finset.sum_nonpos fun i _ => h i
      have := M.Q_pos
      linarith
    calc t = M.lev i (M.yCap t i) := (M.core_lev_yCap_pos h22 t i hi).symm
      _ ≤ M.maxLev (M.yCap t) := M.core_lev_le_maxLev _ i

lemma core_minimax_lower (h21 : M.Assumption21) (h22 : M.Assumption22) {t : ℝ}
    (hG : M.G t = M.Q) (y : Fin n → ℝ) (hy : y ∈ M.feasible) : t ≤ M.maxLev y := by
  have := M.core_nonempty h21
  by_contra h
  push Not at h
  have hlt : ∀ i, M.lev i (y i) < t := fun i => (M.core_lev_le_maxLev y i).trans_lt h
  have hle : ∀ i, M.yCap t i ≤ y i := by
    intro i
    have := (core_lev_lt_iff M h22 i (y i) t).1 (hlt i)
    exact max_le this.le (hy.2 i).1
  obtain ⟨i, hi⟩ : ∃ i, 0 < M.yCap t i := by
    by_contra h'
    push Not at h'
    have : M.G t ≤ 0 := Finset.sum_nonpos fun i _ => h' i
    have := M.Q_pos
    linarith
  have hlt' : M.yCap t i < y i := by
    rw [M.core_yCap_pos t i hi]
    exact (core_lev_lt_iff M h22 i (y i) t).1 (hlt i)
  have : ∑ j, M.yCap t j < ∑ j, y j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt'⟩
  unfold G at hG
  rw [hG, hy.1] at this
  exact lt_irrefl _ this

lemma core_eq_of_ge (h22 : M.Assumption22) {t : ℝ} (hG : M.G t = M.Q) (x : Fin n → ℝ)
    (hx : x ∈ M.feasible) (hge : ∀ i, M.yCap t i ≤ x i) : x = M.yCap t := by
  have hsum : ∑ i, M.yCap t i = ∑ i, x i := by
    unfold G at hG; rw [hG, hx.1]
  funext i
  exact ((Finset.sum_eq_sum_iff_of_le fun j _ => hge j).1 hsum i (Finset.mem_univ _)).symm

lemma core_minimax_unique (h21 : M.Assumption21) (h22 : M.Assumption22) {t : ℝ}
    (hG : M.G t = M.Q) (x : Fin n → ℝ) (hx : M.SolvesMinimax x) : x = M.yCap t := by
  have ht := M.core_root_mem h21 h22 hG
  have hw := M.core_yCap_feasible h22 ht.1.le hG
  have h1 := hx.2 _ hw
  rw [M.core_maxLev_yCap h21 h22 hG] at h1
  exact M.core_eq_of_ge h22 hG x hx.1 (M.core_cap_forces h22 x hx.1 t h1).1

lemma core_solvesMinimax (h21 : M.Assumption21) (h22 : M.Assumption22) {t : ℝ}
    (hG : M.G t = M.Q) : M.SolvesMinimax (M.yCap t) := by
  have ht := M.core_root_mem h21 h22 hG
  refine ⟨M.core_yCap_feasible h22 ht.1.le hG, fun y hy => ?_⟩
  rw [M.core_maxLev_yCap h21 h22 hG]
  exact M.core_minimax_lower h21 h22 hG y hy

/-! ### Threshold rules -/

lemma core_threshold_yCap (h21 : M.Assumption21) (h22 : M.Assumption22) {t : ℝ}
    (hG : M.G t = M.Q) : M.IsThresholdRule (M.yCap t) := by
  have ht := M.core_root_mem h21 h22 hG
  refine ⟨t, ⟨ht.1.le, ht.2.le⟩, fun i => ⟨fun h => M.core_lev_yCap_pos h22 t i h, fun h => ?_⟩⟩
  exact (M.core_yCap_eq_zero_iff h22 t i).1 h

lemma core_threshold_eq (h21 : M.Assumption21) (h22 : M.Assumption22) {t : ℝ}
    (hG : M.G t = M.Q) (x : Fin n → ℝ) (hx : x ∈ M.feasible) (hth : M.IsThresholdRule x) :
    x = M.yCap t := by
  obtain ⟨s, hs, hsx⟩ := hth
  have hxs : x = M.yCap s := by
    funext i
    rcases (hx.2 i).1.lt_or_eq with h | h
    · have := (hsx i).1 h
      have hl : M.lev i (x i) ≤ s := this.le
      have hl' : s ≤ M.lev i (x i) := this.ge
      rw [core_lev_le_iff M h22] at hl
      have hx' : x i = M.q i - M.E i / M.pτ * s := by
        by_contra hne
        have : M.q i - M.E i / M.pτ * s < x i := lt_of_le_of_ne hl (Ne.symm hne)
        have := (core_lev_lt_iff M h22 i (x i) s).2 this
        linarith
      unfold yCap
      rw [hx']
      exact (max_eq_left (by rw [← hx']; exact h.le)).symm
    · rw [← h]
      exact ((M.core_yCap_eq_zero_iff h22 s i).2 ((hsx i).2 h.symm)).symm
  have hGs : M.G s = M.Q := by
    unfold G; rw [← hxs]; exact hx.1
  rw [hxs, M.core_root_unique h21 h22 hGs hG]

/-! ### Pointwise optimality (Lemma A.7) -/

lemma core_shortfall_eq (i : Fin n) (x p : ℝ) :
    M.shortfall i x p = max ((M.q i - x) * (p - M.pτ) - M.E i) 0 := by
  unfold shortfall equity E
  congr 1
  ring

lemma core_shortfall_nonneg (i : Fin n) (x p : ℝ) : 0 ≤ M.shortfall i x p := le_max_right _ _

lemma core_loss_nonneg (x : Fin n → ℝ) (p : ℝ) : 0 ≤ M.loss x p :=
  Finset.sum_nonneg fun i _ => M.core_shortfall_nonneg i (x i) p

lemma core_loss_continuous (x : Fin n → ℝ) : Continuous (fun p => M.loss x p) := by
  unfold loss shortfall equity
  fun_prop

lemma core_pointwise (h22 : M.Assumption22) {t : ℝ} (ht : 0 ≤ t) (hG : M.G t = M.Q)
    (x : Fin n → ℝ) (hx : x ∈ M.feasible) (p : ℝ) : M.loss (M.yCap t) p ≤ M.loss x p := by
  have hp := M.pτ_pos
  set s := p - M.pτ with hs
  by_cases hcase : s ≤ 0 ∨ t * s ≤ M.pτ
  · -- the water-filling loss vanishes
    have : M.loss (M.yCap t) p = 0 := by
      unfold loss
      apply Finset.sum_eq_zero
      intro i _
      rw [core_shortfall_eq]
      apply max_eq_right
      have hr := M.core_resid_le h22 t i
      have hr0 : 0 ≤ M.q i - M.yCap t i := by linarith [M.core_yCap_le h22 ht i]
      have hE := h22 i
      have hc := M.core_c_pos h22 i
      rcases hcase with h | h
      · nlinarith
      · rcases le_total s 0 with hs0 | hs0
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr0 hs0]
        have : (M.q i - M.yCap t i) * s ≤ M.E i / M.pτ * t * s :=
          mul_le_mul_of_nonneg_right hr hs0
        have : M.E i / M.pτ * t * s ≤ M.E i := by
          have : M.E i / M.pτ * t * s = M.E i * (t * s) / M.pτ := by ring
          rw [this, div_le_iff₀ hp]
          nlinarith
        linarith
    rw [this]
    exact M.core_loss_nonneg x p
  · push Not at hcase
    obtain ⟨hs0, hts⟩ := hcase
    have key : ∀ i, M.shortfall i (M.yCap t i) p + s * ((M.q i - x i) - (M.q i - M.yCap t i)) ≤
        M.shortfall i (x i) p := by
      intro i
      rw [core_shortfall_eq, core_shortfall_eq, ← hs]
      have hE := h22 i
      have hc := M.core_c_pos h22 i
      rcases (M.core_yCap_nonneg t i).lt_or_eq with hpos | hzero
      · have hy := M.core_yCap_pos t i hpos
        have hr : M.q i - M.yCap t i = M.E i / M.pτ * t := by rw [hy]; ring
        have hbig : 0 ≤ (M.q i - M.yCap t i) * s - M.E i := by
          rw [hr]
          have : M.E i / M.pτ * t * s = M.E i * (t * s) / M.pτ := by ring
          rw [this, sub_nonneg, le_div_iff₀ hp]
          nlinarith
        rw [max_eq_left hbig]
        have := le_max_left ((M.q i - x i) * s - M.E i) 0
        linarith
      · rw [← hzero]
        have hxi := (hx.2 i).1
        rcases le_total ((M.q i - 0) * s - M.E i) 0 with h | h
        · rw [max_eq_right h]
          have := le_max_right ((M.q i - x i) * s - M.E i) 0
          nlinarith
        · rw [max_eq_left h]
          have := le_max_left ((M.q i - x i) * s - M.E i) 0
          linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib] at hsum
    have hw : ∑ i, M.yCap t i = M.Q := hG
    rw [hw, hx.1] at hsum
    unfold loss
    linarith

/-! ### Expected loss: integrability and uniqueness of the minimizer -/

section Expected

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (pT : Ω → ℝ)

lemma core_loss_bound (x : Fin n → ℝ) (p : ℝ) :
    M.loss x p ≤ (∑ i, |M.q i - x i|) * |p| + ∑ i, (|M.q i - x i| * |M.pτ| + |M.E i|) := by
  unfold loss
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [core_shortfall_eq]
  apply max_le
  · have h1 : (M.q i - x i) * (p - M.pτ) ≤ |M.q i - x i| * |p| + |M.q i - x i| * |M.pτ| := by
      have := le_abs_self ((M.q i - x i) * (p - M.pτ))
      rw [abs_mul] at this
      have h2 : |p - M.pτ| ≤ |p| + |M.pτ| := abs_sub _ _
      have h3 : |M.q i - x i| * |p - M.pτ| ≤ |M.q i - x i| * (|p| + |M.pτ|) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      linarith
    have := neg_abs_le (M.E i)
    linarith
  · positivity

lemma core_integrable [IsFiniteMeasure P] (h23 : Assumption23 P M.pτ pT) (x : Fin n → ℝ) :
    Integrable (fun ω => M.loss x (pT ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω => M.loss x (pT ω)) P :=
    ((M.core_loss_continuous x).measurable.comp h23.1).aestronglyMeasurable
  refine Integrable.mono' ((h23.2.1.norm.const_mul (∑ i, |M.q i - x i|)).add
    (integrable_const (∑ i, (|M.q i - x i| * |M.pτ| + |M.E i|)))) hmeas (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (M.core_loss_nonneg x _)]
  simpa [Real.norm_eq_abs] using M.core_loss_bound x (pT ω)

lemma core_max_mid (a b : ℝ) : max ((a + b) / 2) 0 ≤ (max a 0 + max b 0) / 2 := by
  have := le_max_left a 0
  have := le_max_right a 0
  have := le_max_left b 0
  have := le_max_right b 0
  apply max_le <;> linarith

lemma core_V_le (h22 : M.Assumption22) [IsProbabilityMeasure P] (h23 : Assumption23 P M.pτ pT)
    {t : ℝ} (ht : 0 ≤ t) (hG : M.G t = M.Q) (y : Fin n → ℝ) (hy : y ∈ M.feasible) :
    M.expectedLoss P pT (M.yCap t) ≤ M.expectedLoss P pT y :=
  integral_mono (M.core_integrable P pT h23 _) (M.core_integrable P pT h23 _)
    fun ω => M.core_pointwise h22 ht hG y hy (pT ω)

lemma core_unique (h22 : M.Assumption22) [IsProbabilityMeasure P] (h23 : Assumption23 P M.pτ pT)
    {t : ℝ} (ht : 0 ≤ t) (hG : M.G t = M.Q) (x : Fin n → ℝ) (hx : x ∈ M.feasible)
    (hV : M.expectedLoss P pT x ≤ M.expectedLoss P pT (M.yCap t)) : x = M.yCap t := by
  set w := M.yCap t with hw_def
  have hw : w ∈ M.feasible := M.core_yCap_feasible h22 ht hG
  set z : Fin n → ℝ := fun i => (x i + w i) / 2 with hz_def
  have hz : z ∈ M.feasible := by
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · simp only [hz_def, ← Finset.sum_div, Finset.sum_add_distrib, hx.1, hw.1]; ring
    · have := (hx.2 i).1; have := (hw.2 i).1; simp only [hz_def]; linarith
    · have := (hx.2 i).2; have := (hw.2 i).2; simp only [hz_def]; linarith
  have hVz := M.core_V_le P pT h22 h23 ht hG z hz
  -- the convexity defect
  set Hp : ℝ → ℝ := fun p => (M.loss x p + M.loss w p) / 2 - M.loss z p with hHp
  have hHp_sum : ∀ p, Hp p = ∑ i, ((M.shortfall i (x i) p + M.shortfall i (w i) p) / 2 -
      M.shortfall i (z i) p) := by
    intro p
    simp only [hHp, loss, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  have hterm : ∀ i p, 0 ≤ (M.shortfall i (x i) p + M.shortfall i (w i) p) / 2 -
      M.shortfall i (z i) p := by
    intro i p
    rw [core_shortfall_eq, core_shortfall_eq, core_shortfall_eq]
    have := core_max_mid ((M.q i - x i) * (p - M.pτ) - M.E i) ((M.q i - w i) * (p - M.pτ) - M.E i)
    have e : (M.q i - z i) * (p - M.pτ) - M.E i =
        ((M.q i - x i) * (p - M.pτ) - M.E i + ((M.q i - w i) * (p - M.pτ) - M.E i)) / 2 := by
      simp only [hz_def]; ring
    rw [e]
    linarith
  have hHp_nonneg : ∀ p, 0 ≤ Hp p := fun p => by
    rw [hHp_sum]; exact Finset.sum_nonneg fun i _ => hterm i p
  have hHp_cont : Continuous Hp := by
    simp only [hHp]
    exact ((M.core_loss_continuous x).add (M.core_loss_continuous w)).div_const 2 |>.sub
      (M.core_loss_continuous z)
  -- integral of the defect is zero
  have hIx := M.core_integrable P pT h23 x
  have hIw := M.core_integrable P pT h23 w
  have hIz := M.core_integrable P pT h23 z
  have hI2 : Integrable (fun ω => (M.loss x (pT ω) + M.loss w (pT ω)) / 2) P :=
    (hIx.add hIw).div_const 2
  have hIH : Integrable (fun ω => Hp (pT ω)) P := hI2.sub hIz
  have hint : ∫ ω, Hp (pT ω) ∂P = (M.expectedLoss P pT x + M.expectedLoss P pT w) / 2 -
      M.expectedLoss P pT z := by
    have e : (fun ω => Hp (pT ω)) =
        fun ω => (M.loss x (pT ω) + M.loss w (pT ω)) / 2 - M.loss z (pT ω) := rfl
    rw [e, integral_sub hI2 hIz, integral_div, integral_add hIx hIw]
    rfl
  have hzero : ∫ ω, Hp (pT ω) ∂P = 0 := by
    apply le_antisymm
    · rw [hint]; linarith
    · exact integral_nonneg fun ω => hHp_nonneg _
  have hae : (fun ω => Hp (pT ω)) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => hHp_nonneg _) hIH).1 hzero
  -- strict defect at a kink price if x ≠ w
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  set rx := M.q i - x i
  set rw' := M.q i - w i
  have hrx : 0 ≤ rx := by have := (hx.2 i).2; simp only [rx]; linarith
  have hrw : 0 ≤ rw' := by have := (hw.2 i).2; simp only [rw']; linarith
  have hrne : rx ≠ rw' := by
    intro h; apply hi; simp only [rx, rw'] at h; linarith
  have hsum_pos : 0 < rx + rw' := by
    rcases hrx.lt_or_eq with h | h
    · linarith
    · rcases hrw.lt_or_eq with h' | h'
      · linarith
      · exact absurd (h.symm.trans h') hrne
  have hE := h22 i
  set s0 := 2 * M.E i / (rx + rw') with hs0
  have hs0pos : 0 < s0 := by positivity
  set p0 := M.pτ + s0
  have hp0 : 0 < Hp p0 := by
    rw [hHp_sum]
    apply Finset.sum_pos' (fun j _ => hterm j p0)
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [core_shortfall_eq, core_shortfall_eq, core_shortfall_eq]
    have hp0s : p0 - M.pτ = s0 := by simp only [p0]; ring
    rw [hp0s]
    have hzr : (M.q i - z i) * s0 - M.E i = 0 := by
      have : M.q i - z i = (rx + rw') / 2 := by simp only [hz_def, rx, rw']; ring
      rw [this, hs0]
      field_simp
      ring
    rw [hzr, max_self]
    have ha : (rx * s0 - M.E i) + (rw' * s0 - M.E i) = 0 := by
      have : (rx + rw') * s0 = 2 * M.E i := by rw [hs0]; field_simp
      linarith
    have hane : rx * s0 - M.E i ≠ 0 := by
      intro h
      have h2 : rw' * s0 - M.E i = 0 := by linarith
      apply hrne
      have : rx * s0 = rw' * s0 := by linarith
      exact mul_right_cancel₀ hs0pos.ne' this
    rcases lt_or_gt_of_ne hane with h | h
    · have h2 : 0 < rw' * s0 - M.E i := by linarith
      have := le_max_left (rw' * s0 - M.E i) 0
      have := le_max_right (rx * s0 - M.E i) 0
      linarith
    · have := le_max_left (rx * s0 - M.E i) 0
      have := le_max_right (rw' * s0 - M.E i) 0
      linarith
  -- an open set of prices above pτ where the defect is positive
  set U : Set ℝ := {p | 0 < Hp p} ∩ Set.Ioi M.pτ with hU
  have hUopen : IsOpen U := (isOpen_lt continuous_const hHp_cont).inter isOpen_Ioi
  have hUne : U.Nonempty := ⟨p0, hp0, by simp only [p0, Set.mem_Ioi]; linarith⟩
  have hvol : 0 < volume U := hUopen.measure_pos volume hUne
  obtain ⟨hmeas, _, f, hf, hlaw, hfpos⟩ := h23
  have hlawU : P.map pT U ≠ 0 := by
    rw [hlaw]
    intro h0
    rw [withDensity_apply_eq_zero hf] at h0
    have : {x | f x ≠ 0} ∩ U = U := by
      apply Set.inter_eq_right.2
      intro p hp
      exact (hfpos p (Set.mem_Ioi.1 hp.2).le).ne'
    rw [this] at h0
    exact hvol.ne' h0
  rw [Measure.map_apply hmeas hUopen.measurableSet] at hlawU
  apply hlawU
  apply measure_mono_null _ (ae_iff.1 hae)
  intro ω hω
  simp only [Set.mem_preimage] at hω
  simp only [Set.mem_setOf_eq, Pi.zero_apply]
  exact hω.1.ne'

end Expected

end RiskBasedADL.SingleAssetModel

open RiskBasedADL RiskBasedADL.SingleAssetModel MeasureTheory

theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) :
    ∀ x ∈ M.feasible, List.TFAE [M.SolvesExpectedLoss P pT x, M.SolvesMinimax x,
      M.IsThresholdRule x, M.IsPointwiseMinimizer x] := by
  intro x hx
  obtain ⟨t, ⟨ht, hG⟩, -⟩ := (RiskBasedADL.demand_function_properties M h21 h22).2.2.2
  obtain ⟨hwf, hwmin, hwuniq, -⟩ := RiskBasedADL.minimax_solution M h21 h22 t ht hG
  have hpw := RiskBasedADL.waterfilling_pointwise_optimal M h21 h22 t ht hG
  have ha : M.SolvesExpectedLoss P pT x ↔ x = M.yCap t := by
    constructor
    · intro h
      obtain ⟨_, lbar, hl, hth⟩ :=
        RiskBasedADL.expected_loss_minimizer_equalizes_leverage M h21 h22 P pT h23 x h
      exact M.core_threshold_eq h21 h22 hG x hx ⟨lbar, hl, hth⟩
    · rintro rfl
      exact ⟨hwf, fun y hy => integral_mono (M.core_integrable P pT h23 _)
        (M.core_integrable P pT h23 _) fun ω => hpw y hy (pT ω)⟩
  have hb : M.SolvesMinimax x ↔ x = M.yCap t := ⟨hwuniq x, fun h => h ▸ hwmin⟩
  have hc : M.IsThresholdRule x ↔ x = M.yCap t :=
    ⟨M.core_threshold_eq h21 h22 hG x hx, fun h => h ▸ M.core_threshold_yCap h21 h22 hG⟩
  have hd : M.IsPointwiseMinimizer x ↔ x = M.yCap t := by
    constructor
    · intro h
      apply ha.1
      exact ⟨hx, fun y hy => integral_mono (M.core_integrable P pT h23 _)
        (M.core_integrable P pT h23 _) fun ω => h y hy (pT ω)⟩
    · rintro rfl; exact hpw
  tfae_have 1 ↔ 2 := ha.trans hb.symm
  tfae_have 1 ↔ 3 := ha.trans hc.symm
  tfae_have 1 ↔ 4 := ha.trans hd.symm
  tfae_finish
