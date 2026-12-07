-- Prove2me | solution 1 for DealerDissem.RankFree.proof_thm2_point2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:44:34.85984+00:00
-- url     : https://prove2.me/submissions/c2b5aac4-bbb3-4f2c-86f7-2b92c77e91be

import Mathlib
import Definitions.hex_47.hex_df.Def_DealerDissem_RankFree_Model

open MeasureTheory

namespace DealerDissem.RankFree

lemma p2_survival_nonneg (μ : Measure ℝ) (ω : ℝ) : 0 ≤ survival μ ω := ENNReal.toReal_nonneg

lemma p2_survival_le_one (μ : Measure ℝ) (hμ : IsDemandDist μ) (ω : ℝ) : survival μ ω ≤ 1 := by
  have := hμ.prob
  unfold survival
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma p2_survival_anti (μ : Measure ℝ) (hμ : IsDemandDist μ) {a b : ℝ} (hab : a ≤ b) :
    survival μ b ≤ survival μ a := by
  have := hμ.prob
  unfold survival
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ici_subset_Ici.mpr hab))

lemma p2_obj_le (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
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
    have h1 := p2_survival_nonneg μ w
    have h2 := p2_survival_le_one μ hμ w
    have h3 := (abs_le.mp (hC (x - w) (by linarith [hw.2]))).2
    have hq := P.hq0
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl)
    unfold objective
    have : survival μ w * (w + Ω (x - w)) ≤ x + C := by
      nlinarith [hw.1, hw.2]
    nlinarith

lemma p2_step (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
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
  have H0 := p2_survival_nonneg μ ω
  have H1 := p2_survival_le_one μ hμ ω
  unfold objective
  rcases le_or_gt ω x with hωx | hωx
  · have h1 := hyp (x - ω) (x' - ω) (by linarith) (by linarith)
    have h2 := p2_obj_le P μ hμ Ω hΩb hΩ (x := x) (ω := ω) ⟨hω.1, hωx⟩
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
    have h2 := p2_obj_le P μ hμ Ω hΩb hΩ (x := x) (ω := x) ⟨hx, le_rfl⟩
    unfold objective at h2
    rw [sub_self, hΩ.1, add_zero] at h2
    have hH := p2_survival_anti μ hμ hωx.le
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

lemma p2_one_sided_lip (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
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
  have hst := p2_step P μ hμ Ω ⟨C, hC⟩ hΩ _ (le_max_right _ _) hmem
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

lemma p2_omega_nonneg (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) :
    ∀ x, 0 ≤ x → 0 ≤ Ω x := by
  intro x hx
  have h := p2_obj_le P μ hμ Ω hΩb hΩ (x := x) (ω := x) ⟨hx, le_rfl⟩
  unfold objective at h
  rw [sub_self, hΩ.1, add_zero] at h
  have := mul_nonneg (mul_nonneg P.hq0.le (p2_survival_nonneg μ x)) hx
  linarith

lemma p2_mono_step (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω) (K : ℝ) (hK : 0 ≤ K)
    (hyp : ∀ x x', 0 ≤ x → x ≤ x' → Ω x - Ω x' ≤ K) :
    ∀ x x', 0 ≤ x → x ≤ x' → Ω x - Ω x' ≤ P.q * K := by
  intro x x' hx hxx'
  have hq0 := P.hq0
  rcases eq_or_lt_of_le hx with h | h
  · subst h
    rw [hΩ.1]
    have := p2_omega_nonneg P μ hμ Ω hΩb hΩ x' hxx'
    nlinarith
  suffices hs : Ω x ≤ Ω x' + P.q * K by linarith
  rw [hΩ.2 x h]
  apply csSup_le (Set.Nonempty.image _ (⟨0, le_rfl, h.le⟩ : (Set.Icc (0:ℝ) x).Nonempty))
  rintro _ ⟨ω, hω, rfl⟩
  have H0 := p2_survival_nonneg μ ω
  have H1 := p2_survival_le_one μ hμ ω
  have h1 := hyp (x - ω) (x' - ω) (by linarith [hω.2]) (by linarith)
  have h2 := p2_obj_le P μ hμ Ω hΩb hΩ (x := x') (ω := ω) ⟨hω.1, hω.2.trans hxx'⟩
  unfold objective at h2 ⊢
  have h3 := mul_le_mul_of_nonneg_left (show Ω (x - ω) ≤ Ω (x' - ω) + K by linarith)
    (mul_nonneg hq0.le H0)
  have h4 : P.q * survival μ ω * K ≤ P.q * K :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq0.le H1) hK
  nlinarith

lemma p2_mono (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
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
  have hst := p2_mono_step P μ hμ Ω ⟨C, hC⟩ hΩ _ (le_max_right _ _) hmem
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

lemma p2_acc_le (μ : Measure ℝ) (hμ : IsDemandDist μ) (A : Set ℝ) (w : ℝ)
    (hA : A ⊆ Set.Ici w ∪ Set.Iio 0) : (μ A).toReal ≤ survival μ w := by
  have := hμ.prob
  unfold survival
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  calc μ A ≤ μ (Set.Ici w ∪ Set.Iio 0) := measure_mono hA
    _ ≤ μ (Set.Ici w) + μ (Set.Iio 0) := measure_union_le _ _
    _ = μ (Set.Ici w) := by rw [hμ.nonneg, add_zero]

lemma p2_key (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ) (Ω : ℝ → ℝ)
    (hΩb : BoundedOnNonneg Ω) (hΩ : SolvesCollected P μ Ω)
    (y p v w : ℝ) (hy : 0 ≤ y) (hw0 : 0 ≤ w) (hwpv : w ≤ p * v) :
    P.q * survival μ w * (min (p * v) y - (p * v - w) + Ω (p * v - w)) ≤ Ω y := by
  have hL := p2_one_sided_lip P μ hμ Ω hΩb hΩ
  have hM := p2_mono P μ hμ Ω hΩb hΩ
  have hq0 := P.hq0
  have H0 := p2_survival_nonneg μ w
  have hg : Ω (p * v - w) ≤ p * v - w := by
    have := hL 0 (p * v - w) le_rfl (by linarith); rw [hΩ.1] at this; nlinarith [P.hq1]
  rcases le_or_gt w y with hwy | hwy
  · have hA2 : min (p * v) y + Ω (p * v - w) ≤ p * v + Ω (y - w) := by
      rcases le_total (p * v) y with h | h
      · rw [min_eq_left h]; linarith [hM (p * v - w) (y - w) (by linarith) (by linarith)]
      · rw [min_eq_right h]
        have := hL (y - w) (p * v - w) (by linarith) (by linarith)
        nlinarith [P.hq1]
    have h2 := p2_obj_le P μ hμ Ω hΩb hΩ (x := y) (ω := w) ⟨hw0, hwy⟩
    unfold objective at h2
    have := mul_le_mul_of_nonneg_left (show min (p * v) y - (p * v - w) + Ω (p * v - w)
      ≤ w + Ω (y - w) by linarith) (mul_nonneg hq0.le H0)
    linarith
  · have h2 := p2_obj_le P μ hμ Ω hΩb hΩ (x := y) (ω := y) ⟨hy, le_rfl⟩
    unfold objective at h2
    rw [sub_self, hΩ.1, add_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left (show min (p * v) y - (p * v - w) + Ω (p * v - w)
      ≤ y by linarith [min_le_right (p * v) y]) (mul_nonneg hq0.le H0)
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (p2_survival_anti μ hμ hwy.le) hq0.le) hy
    linarith

end DealerDissem.RankFree

open DealerDissem.RankFree in
theorem solution (P : Params) (μ : Measure ℝ) (hμ : IsDemandDist μ)
    (Ω : ℝ → ℝ) (hΩb : BoundedOnNonneg Ω) (hΩc : ContinuousOn Ω (Set.Ici 0))
    (hΩ : SolvesCollected P μ Ω)
    (y : ℝ) (hy : 0 ≤ y) (p v : ℝ) (hp : 0 ≤ p) (hv : 0 ≤ v) :
    P.q * accProb μ (thmAccept P Ω) p v * (P.r * min (p * v) y - (P.ρ - p) * v)
      ≤ P.r * Ω y := by
  have hq0 := P.hq0
  have hr0 := P.hr
  have hpv : 0 ≤ p * v := mul_nonneg hp hv
  have hΩy := p2_omega_nonneg P μ hμ Ω hΩb hΩ y hy
  have hΦ0 : 0 ≤ accProb μ (thmAccept P Ω) p v := ENNReal.toReal_nonneg
  set B := P.r * min (p * v) y - (P.ρ - p) * v with hBdef
  rcases le_or_gt B 0 with hB | hB
  · nlinarith [mul_nonneg hq0.le hΦ0]
  set S : Set ℝ := {ω | 0 ≤ ω ∧ thmAccept P Ω p v ω} with hSdef
  by_cases hS : S.Nonempty
  swap
  · have hsub : {ω | thmAccept P Ω p v ω} ⊆ Set.Ici (0 : ℝ) ∪ Set.Iio 0 := by
      intro ω _; rcases le_or_gt 0 ω with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hzero : accProb μ (thmAccept P Ω) p v = 0 := by
      have h1 : {ω | thmAccept P Ω p v ω} ⊆ Set.Iio 0 := by
        intro ω hω
        by_contra h
        exact hS ⟨ω, le_of_not_gt h, hω⟩
      unfold accProb
      rw [measure_mono_null h1 hμ.nonneg, ENNReal.toReal_zero]
    rw [hzero]; nlinarith
  have hcont : Continuous (fun ω => piStar P Ω p v (finNeeds p v ω)) := by
    unfold piStar finNeeds
    have : Continuous (fun ω : ℝ => max (p * v - ω) 0) := by fun_prop
    have h2 : Continuous (Ω ∘ fun ω : ℝ => max (p * v - ω) 0) :=
      hΩc.comp_continuous this (fun ω => Set.mem_Ici.mpr (le_max_right _ _))
    exact (continuous_const.sub (continuous_const.mul this)).add (continuous_const.mul h2)
  have hclosed : IsClosed S := isClosed_Ici.inter (isClosed_Ici.preimage hcont)
  have hbdd : BddBelow S := ⟨0, fun ω hω => hω.1⟩
  have hmem : sInf S ∈ S := hclosed.csInf_mem hS hbdd
  set ω₀ := sInf S
  have hsub : {ω | thmAccept P Ω p v ω} ⊆ Set.Ici ω₀ ∪ Set.Iio 0 := by
    intro ω hω
    rcases le_or_gt 0 ω with h | h
    · exact Or.inl (csInf_le hbdd ⟨h, hω⟩)
    · exact Or.inr h
  have hΦ : accProb μ (thmAccept P Ω) p v ≤ survival μ ω₀ := p2_acc_le μ hμ _ ω₀ hsub
  set w := min ω₀ (p * v) with hwdef
  have hw0 : 0 ≤ w := le_min hmem.1 hpv
  have hwpv : w ≤ p * v := min_le_right _ _
  have hfin : finNeeds p v ω₀ = p * v - w := by
    unfold finNeeds
    rcases le_total ω₀ (p * v) with h | h
    · rw [hwdef, min_eq_left h, max_eq_left (by linarith)]
    · rw [hwdef, min_eq_right h, max_eq_right (by linarith)]; ring
  have hacc := hmem.2
  unfold thmAccept piStar at hacc
  rw [hfin] at hacc
  have hHw : survival μ ω₀ ≤ survival μ w := p2_survival_anti μ hμ (min_le_left _ _)
  have hkey := p2_key P μ hμ Ω hΩb hΩ y p v w hy hw0 hwpv
  have hBle : B ≤ P.r * (min (p * v) y - (p * v - w) + Ω (p * v - w)) := by
    rw [hBdef]; nlinarith
  have H0 := p2_survival_nonneg μ w
  calc P.q * accProb μ (thmAccept P Ω) p v * B ≤ P.q * survival μ w * B := by
        apply mul_le_mul_of_nonneg_right _ hB.le
        exact mul_le_mul_of_nonneg_left (hΦ.trans hHw) hq0.le
    _ ≤ P.q * survival μ w * (P.r * (min (p * v) y - (p * v - w) + Ω (p * v - w))) :=
        mul_le_mul_of_nonneg_left hBle (mul_nonneg hq0.le H0)
    _ = P.r * (P.q * survival μ w * (min (p * v) y - (p * v - w) + Ω (p * v - w))) := by ring
    _ ≤ P.r * Ω y := mul_le_mul_of_nonneg_left hkey hr0.le
