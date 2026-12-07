-- Prove2me | solution 1 for DealerDissem.RankFree.theorem_1_lipschitz_monotone
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:37:56.555572+00:00
-- url     : https://prove2.me/submissions/5733a3f1-d3cc-4aa5-86ac-f939e44d9248

import Mathlib
import Definitions.hex_47.hex_df.Def_DealerDissem_RankFree_Model

open MeasureTheory

namespace DealerDissem.RankFree

lemma survival_nonneg (μ : Measure ℝ) (ω : ℝ) : 0 ≤ survival μ ω := ENNReal.toReal_nonneg

lemma survival_le_one (μ : Measure ℝ) (hμ : IsDemandDist μ) (ω : ℝ) : survival μ ω ≤ 1 := by
  have := hμ.prob
  unfold survival
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma survival_anti (μ : Measure ℝ) (hμ : IsDemandDist μ) {a b : ℝ} (hab : a ≤ b) :
    survival μ b ≤ survival μ a := by
  have := hμ.prob
  unfold survival
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.mpr hab))

lemma obj_le (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) {x ω : ℝ}
    (hω : ω ∈ Set.Icc 0 x) : objective P μ Ω x ω ≤ Ω x := by
  obtain ⟨C, hC⟩ := hΩb
  rcases eq_or_lt_of_le (hω.1.trans hω.2) with h | h
  · subst h
    have : ω = 0 := le_antisymm hω.2 hω.1
    subst this
    simp [objective, hΩ.1]
  · rw [hΩ.2 x h]
    apply le_csSup _ (Set.mem_image_of_mem _ hω)
    refine ⟨P.q * (x + C), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h1 := survival_nonneg μ w
    have h2 := survival_le_one μ hμ w
    have h3 := (abs_le.mp (hC (x - w) (by linarith [hw.2]))).2
    have hq := P.hq0
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
    unfold objective
    have : survival μ w * (w + Ω (x - w)) ≤ x + C := by
      nlinarith [hw.1, hw.2]
    nlinarith

lemma step (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) (K : ℝ) (hK : 0 ≤ K)
    (hyp : ∀ x x', 0 ≤ x → x ≤ x' → Ω x' - Ω x - P.q * (x' - x) ≤ K) :
    ∀ x x', 0 ≤ x → x ≤ x' → Ω x' - Ω x - P.q * (x' - x) ≤ P.q * K := by
  intro x x' hx hxx'
  have hq0 := P.hq0
  have hq1 := P.hq1
  rcases eq_or_lt_of_le (hx.trans hxx') with h | h
  · have : x = 0 := le_antisymm (h ▸ hxx') hx
    subst this; rw [← h]; nlinarith
  suffices hs : Ω x' ≤ Ω x + P.q * (x' - x) + P.q * K by linarith
  rw [hΩ.2 x' h]
  apply csSup_le (Set.Nonempty.image _ (⟨0, le_rfl, h.le⟩ : (Set.Icc (0:ℝ) x').Nonempty))
  rintro _ ⟨ω, hω, rfl⟩
  have H0 := survival_nonneg μ ω
  have H1 := survival_le_one μ hμ ω
  unfold objective
  rcases le_or_gt ω x with hωx | hωx
  · have h1 := hyp (x - ω) (x' - ω) (by linarith) (by linarith)
    have h2 := obj_le P μ hμ Ω hΩb hΩ (x := x) (ω := ω) ⟨hω.1, hωx⟩
    unfold objective at h2
    have h3 : 0 ≤ P.q * (x' - x) + K := by nlinarith
    have h4 : survival μ ω * (P.q * (x' - x) + K) ≤ P.q * (x' - x) + K :=
      mul_le_of_le_one_left h3 H1
    have h5 : Ω (x' - ω) ≤ Ω (x - ω) + (P.q * (x' - x) + K) := by
      have : x' - ω - (x - ω) = x' - x := by ring
      rw [this] at h1; linarith
    have h6 : P.q * survival μ ω * (ω + Ω (x' - ω)) ≤
        P.q * survival μ ω * (ω + Ω (x - ω)) + P.q * (survival μ ω * (P.q * (x' - x) + K)) := by
      have := mul_le_mul_of_nonneg_left h5 (mul_nonneg hq0.le H0)
      nlinarith
    have h7 : P.q * (P.q * (x' - x)) ≤ P.q * (x' - x) :=
      mul_le_of_le_one_left (mul_nonneg hq0.le (by linarith)) hq1.le
    nlinarith
  · have h1 := hyp 0 (x' - ω) le_rfl (by linarith [hω.2])
    rw [hΩ.1] at h1
    have h2 := obj_le P μ hμ Ω hΩb hΩ (x := x) (ω := x) ⟨hx, le_rfl⟩
    unfold objective at h2
    rw [sub_self, hΩ.1, add_zero] at h2
    have hH := survival_anti μ hμ hωx.le
    have h3 : 0 ≤ (ω - x) + P.q * (x' - ω) + K := by nlinarith [hω.2]
    have h4 : survival μ ω * ((ω - x) + P.q * (x' - ω) + K) ≤ (ω - x) + P.q * (x' - ω) + K :=
      mul_le_of_le_one_left h3 H1
    have h5 : survival μ ω * x ≤ survival μ x * x := mul_le_mul_of_nonneg_right hH hx
    have h6 : (ω - x) + P.q * (x' - ω) ≤ x' - x := by nlinarith [hω.2]
    have h7 : P.q * survival μ ω * (ω + Ω (x' - ω)) ≤
        P.q * (survival μ ω * x) + P.q * (survival μ ω * ((ω - x) + P.q * (x' - ω) + K)) := by
      have := mul_le_mul_of_nonneg_left (show Ω (x' - ω) ≤ P.q * (x' - ω - 0) + K by linarith)
        (mul_nonneg hq0.le H0)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hq0.le, mul_le_mul_of_nonneg_left h4 hq0.le,
      mul_le_mul_of_nonneg_left h6 hq0.le]

lemma one_sided_lip (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) :
    ∀ x x', 0 ≤ x → x ≤ x' → Ω x' - Ω x ≤ P.q * (x' - x) := by
  obtain ⟨C, hC⟩ := hΩb
  set S : Set ℝ := {k | ∃ x x', 0 ≤ x ∧ x ≤ x' ∧ k = Ω x' - Ω x - P.q * (x' - x)}
  have hbdd : BddAbove S := by
    refine ⟨2 * C, ?_⟩
    rintro _ ⟨x, x', hx, hxx', rfl⟩
    have h1 := (abs_le.mp (hC x hx)).1
    have h2 := (abs_le.mp (hC x' (hx.trans hxx'))).2
    have := P.hq0
    nlinarith
  have hmem : ∀ x x', 0 ≤ x → x ≤ x' → Ω x' - Ω x - P.q * (x' - x) ≤ max (sSup S) 0 :=
    fun x x' hx hxx' => (le_csSup hbdd ⟨x, x', hx, hxx', rfl⟩).trans (le_max_left _ _)
  have hst := step P μ hμ Ω ⟨C, hC⟩ hΩ _ (le_max_right _ _) hmem
  have hS : sSup S ≤ P.q * max (sSup S) 0 :=
    csSup_le ⟨_, 0, 0, le_rfl, le_rfl, rfl⟩ (by rintro _ ⟨x, x', hx, hxx', rfl⟩; exact hst x x' hx hxx')
  have hq1 := P.hq1
  have hq0 := P.hq0
  have hz : max (sSup S) 0 ≤ 0 := by
    have : max (sSup S) 0 ≤ P.q * max (sSup S) 0 :=
      max_le hS (mul_nonneg hq0.le (le_max_right _ _))
    nlinarith [le_max_right (sSup S) 0]
  intro x x' hx hxx'
  linarith [hmem x x' hx hxx']

lemma omega_nonneg (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) :
    ∀ x, 0 ≤ x → 0 ≤ Ω x := by
  intro x hx
  have h := obj_le P μ hμ Ω hΩb hΩ (x := x) (ω := x) ⟨hx, le_rfl⟩
  unfold objective at h
  rw [sub_self, hΩ.1, add_zero] at h
  have := mul_nonneg (mul_nonneg P.hq0.le (survival_nonneg μ x)) hx
  linarith

lemma mono_step (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) (K : ℝ) (hK : 0 ≤ K)
    (hyp : ∀ x x', 0 ≤ x → x ≤ x' → Ω x - Ω x' ≤ K) :
    ∀ x x', 0 ≤ x → x ≤ x' → Ω x - Ω x' ≤ P.q * K := by
  intro x x' hx hxx'
  have hq0 := P.hq0
  rcases eq_or_lt_of_le hx with h | h
  · subst h
    rw [hΩ.1]
    have := omega_nonneg P μ hμ Ω hΩb hΩ x' hxx'
    nlinarith
  suffices hs : Ω x ≤ Ω x' + P.q * K by linarith
  rw [hΩ.2 x h]
  apply csSup_le (Set.Nonempty.image _ (⟨0, le_rfl, h.le⟩ : (Set.Icc (0:ℝ) x).Nonempty))
  rintro _ ⟨ω, hω, rfl⟩
  have H0 := survival_nonneg μ ω
  have H1 := survival_le_one μ hμ ω
  have h1 := hyp (x - ω) (x' - ω) (by linarith [hω.2]) (by linarith)
  have h2 := obj_le P μ hμ Ω hΩb hΩ (x := x') (ω := ω) ⟨hω.1, hω.2.trans hxx'⟩
  unfold objective at h2 ⊢
  have h3 := mul_le_mul_of_nonneg_left (show Ω (x - ω) ≤ Ω (x' - ω) + K by linarith)
    (mul_nonneg hq0.le H0)
  have h4 : P.q * survival μ ω * K ≤ P.q * K :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq0.le H1) hK
  nlinarith

lemma mono (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) :
    ∀ x x', 0 ≤ x → x ≤ x' → Ω x ≤ Ω x' := by
  obtain ⟨C, hC⟩ := hΩb
  set S : Set ℝ := {k | ∃ x x', 0 ≤ x ∧ x ≤ x' ∧ k = Ω x - Ω x'}
  have hbdd : BddAbove S := by
    refine ⟨2 * C, ?_⟩
    rintro _ ⟨x, x', hx, hxx', rfl⟩
    have h1 := (abs_le.mp (hC x hx)).2
    have h2 := (abs_le.mp (hC x' (hx.trans hxx'))).1
    linarith
  have hmem : ∀ x x', 0 ≤ x → x ≤ x' → Ω x - Ω x' ≤ max (sSup S) 0 :=
    fun x x' hx hxx' => (le_csSup hbdd ⟨x, x', hx, hxx', rfl⟩).trans (le_max_left _ _)
  have hst := mono_step P μ hμ Ω ⟨C, hC⟩ hΩ _ (le_max_right _ _) hmem
  have hS : sSup S ≤ P.q * max (sSup S) 0 :=
    csSup_le ⟨_, 0, 0, le_rfl, le_rfl, rfl⟩ (by rintro _ ⟨x, x', hx, hxx', rfl⟩; exact hst x x' hx hxx')
  have hq1 := P.hq1
  have hq0 := P.hq0
  have hz : max (sSup S) 0 ≤ 0 := by
    have : max (sSup S) 0 ≤ P.q * max (sSup S) 0 :=
      max_le hS (mul_nonneg hq0.le (le_max_right _ _))
    nlinarith [le_max_right (sSup S) 0]
  intro x x' hx hxx'
  linarith [hmem x x' hx hxx']

end DealerDissem.RankFree

open DealerDissem.RankFree in
theorem solution (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ)
    (Ω : ℝ → ℝ) (hΩb : BoundedOnNonneg Ω) (hΩc : ContinuousOn Ω (Set.Ici 0))
    (hΩ : SolvesCollected P μ Ω) :
    (∀ x y, 0 ≤ x → 0 ≤ y → |Ω x - Ω y| ≤ P.q * |x - y|) ∧ MonotoneOn Ω (Set.Ici 0) := by
  have hL := one_sided_lip P μ hμ Ω hΩb hΩ
  have hM := mono P μ hμ Ω hΩb hΩ
  have hq0 := P.hq0
  refine ⟨fun x y hx hy => ?_, fun a ha b _ hab => hM a b ha hab⟩
  rcases le_total x y with h | h
  · have h1 := hL x y hx h
    have h2 := hM x y hx h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := hL y x hy h
    have h2 := hM y x hy h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
