-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.claim_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:35:19.387355+00:00
-- url     : https://prove2.me/submissions/049b56a6-978d-4faf-b2b1-ffb01e29a560

import Mathlib
import Definitions.hex_50.hex_6e.Def_BFL_Step
open MeasureTheory
open scoped ENNReal
open BatchedFacilityLocation.Nonuniform BatchedFacilityLocation.Nonuniform.Lib
noncomputable section
open Classical
namespace BFLClaimT
variable {S : Type*} [Fintype S] [MetricSpace S]
theorem Mset_eq_of_no_level (f : S → ℝ) {T₁ T₂ : ℝ} (h12 : T₁ ≤ T₂)
    (h : ∀ t : Lev f, ¬ (T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂)) : Mset f T₁ = Mset f T₂ := by
  ext y
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hy; exact hy.trans h12
  · intro hy
    by_contra hlt
    push Not at hlt
    exact h ⟨fhat f y, fhat_mem_levels f y⟩ ⟨hlt, hy⟩
theorem tele_aux (f : S → ℝ) (Φ : Finset S → ℝ≥0∞) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A) :
    ∀ (n : ℕ) (T₁ T₂ : ℝ), T₁ ≤ T₂ →
      (Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂)).card = n →
      ∑ t ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂),
          (Φ (MsetLt f t) - Φ (Mset f t)) = Φ (Mset f T₁) - Φ (Mset f T₂) := by
  intro n
  induction n with
  | zero =>
    intro T₁ T₂ h12 hc
    rw [Finset.card_eq_zero] at hc
    rw [hc, Finset.sum_empty]
    have hM : Mset f T₁ = Mset f T₂ := by
      apply Mset_eq_of_no_level f h12
      intro t ht
      have hmem : t ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
      rw [hc] at hmem
      simp at hmem
    rw [hM, tsub_self]
  | succ n ih =>
    intro T₁ T₂ h12 hc
    have hne : (Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂)).Nonempty := by
      rw [← Finset.card_pos, hc]; omega
    obtain ⟨t₀, ht₀def⟩ : ∃ t₀, t₀ =
        (Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂)).min' hne := ⟨_, rfl⟩
    have ht₀s : t₀ ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂) := by
      rw [ht₀def]; exact Finset.min'_mem _ hne
    have ht₀' : T₁ < (t₀ : ℝ) ∧ (t₀ : ℝ) ≤ T₂ := (Finset.mem_filter.1 ht₀s).2
    have hmin : ∀ t : Lev f, T₁ < (t : ℝ) → (t : ℝ) ≤ T₂ → (t₀ : ℝ) ≤ t := by
      intro t h1 h2
      have : t₀ ≤ t := by
        rw [ht₀def]; exact Finset.min'_le _ t (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
      exact_mod_cast this
    have hss : Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂) =
        insert t₀ (Finset.univ.filter (fun t : Lev f => (t₀ : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ T₂)) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hte : t = t₀
        · exact Or.inl hte
        · right
          refine ⟨?_, h2⟩
          have hle := hmin t h1 h2
          have hne' : (t₀ : ℝ) ≠ t := fun h => hte (Subtype.ext h.symm)
          exact lt_of_le_of_ne hle hne'
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ht₀'
        · exact ⟨ht₀'.1.trans h1, h2⟩
    have hnot : t₀ ∉ Finset.univ.filter (fun t : Lev f => (t₀ : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ T₂) := by
      simp
    have hc' : (Finset.univ.filter (fun t : Lev f => (t₀ : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ T₂)).card
        = n := by
      have := Finset.card_insert_of_notMem hnot
      rw [← hss, hc] at this; omega
    have hLt : MsetLt f t₀ = Mset f T₁ := by
      ext y
      simp only [MsetLt, Mset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        by_contra hle
        push Not at hle
        have := hmin ⟨fhat f y, fhat_mem_levels f y⟩ hle (hy.le.trans ht₀'.2)
        simp only at this
        linarith
      · intro hy; exact lt_of_le_of_lt hy ht₀'.1
    rw [hss, Finset.sum_insert hnot, ih (t₀ : ℝ) T₂ ht₀'.2 hc', hLt]
    exact tsub_add_tsub_cancel (hΦ _ _ (Mset_mono f ht₀'.1.le)) (hΦ _ _ (Mset_mono f ht₀'.2))
theorem tele (f : S → ℝ) (Φ : Finset S → ℝ≥0∞) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A)
    (T₁ T₂ : ℝ) (h12 : T₁ ≤ T₂) :
    ∑ t ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂),
        (Φ (MsetLt f t) - Φ (Mset f t)) = Φ (Mset f T₁) - Φ (Mset f T₂) :=
  tele_aux f Φ hΦ _ T₁ T₂ h12 rfl
def Ttop (f : S → ℝ) : ℝ := ∑ y, fhat f y
theorem fhat_le_Ttop (f : S → ℝ) (y : S) : fhat f y ≤ Ttop f :=
  Finset.single_le_sum (f := fun y => fhat f y) (fun z _ => (fhat_pos f z).le) (Finset.mem_univ y)
theorem lev_le_Ttop (f : S → ℝ) (t : Lev f) : (t : ℝ) ≤ Ttop f := by
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 t.2
  rw [← hy]; exact fhat_le_Ttop f y
theorem Mset_Ttop (f : S → ℝ) : Mset f (Ttop f) = Finset.univ := by
  ext y; simp [Mset, fhat_le_Ttop]
theorem Mset_zero (f : S → ℝ) : Mset f 0 = ∅ := by
  ext y; simp [Mset, not_le.2 (fhat_pos f y)]
theorem zero_le_Ttop (f : S → ℝ) : (0 : ℝ) ≤ Ttop f :=
  Finset.sum_nonneg (fun z _ => (fhat_pos f z).le)
theorem dset_univ (x : S) : dset x (Finset.univ : Finset S) = 0 := by
  apply le_antisymm _ bot_le
  exact (dset_le_of_mem x (Finset.mem_univ x)).trans (by simp)
theorem filter_pos_le (f : S → ℝ) (T : ℝ) :
    Finset.univ.filter (fun t : Lev f => (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ T) =
      Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ T) := by
  ext t; simp [lev_pos f t]
theorem filter_gt_Ttop (f : S → ℝ) (T : ℝ) :
    Finset.univ.filter (fun t : Lev f => T < (t : ℝ) ∧ (t : ℝ) ≤ Ttop f) =
      Finset.univ.filter (fun t : Lev f => T < (t : ℝ)) := by
  ext t; simp [lev_le_Ttop f t]
theorem mul_min_div (T a : ℝ≥0∞) (h0 : T ≠ 0) (htop : T ≠ ⊤) :
    T * min 1 (a / T) = min T a := by
  have hm : Monotone (fun y : ℝ≥0∞ => T * y) := fun a b h => by simp only; gcongr
  have := hm.map_min (a := 1) (b := a / T)
  rw [this, mul_one, ENNReal.mul_div_cancel h0 htop]
theorem lev_ofReal_ne_zero (f : S → ℝ) (t : Lev f) : ENNReal.ofReal (t : ℝ) ≠ 0 := by
  simp [lev_pos f t]
theorem gap_bound (g T : ℝ≥0∞) (h0 : T ≠ 0) (htop : T ≠ ⊤) :
    g * (1 - min 1 (g / T)) ≤ T * min 1 (g / T) := by
  rw [mul_min_div T g h0 htop]
  by_cases h : 1 ≤ g / T
  · rw [min_eq_left h, tsub_self, mul_zero]; exact bot_le
  · push Not at h
    have hgT : g ≤ T := by
      have := (ENNReal.div_lt_iff (Or.inl h0) (Or.inl htop)).1 h
      rw [one_mul] at this; exact this.le
    rw [min_eq_right hgT]
    calc g * (1 - min 1 (g / T)) ≤ g * 1 := by gcongr; exact tsub_le_self
      _ = g := mul_one g
end BFLClaimT
namespace BFLClaimT
variable {S : Type*} [Fintype S] [MetricSpace S]
theorem mem_selected (tb : TieBreak S) (f : S → ℝ) (F : Finset S) (x : S) (u : Lev f → ℝ)
    (y : S) :
    y ∈ selected tb f F x u ↔ ∃ t : Lev f, succeeds f F x u t ∧ tb.pick (F ∪ Mset f t) x = y := by
  unfold selected
  simp
theorem measure_succeeds (f : S → ℝ) (hf : ∀ y, 0 < f y) (F : Finset S) (x : S) (t : Lev f) :
    stepLaw f {u | succeeds f F x u t} = pLottery f F x t := by
  have : (fun u : Lev f → ℝ => if succeeds f F x u t then (1 : ℝ≥0∞) else 0) =
      Set.indicator {u | succeeds f F x u t} 1 := by
    funext u; by_cases h : succeeds f F x u t <;> simp [h, Set.indicator]
  rw [← lintegral_succeeds f hf F x t, this,
    lintegral_indicator_one (measurableSet_succeeds f F x t)]
theorem lintegral_fail (f : S → ℝ) (hf : ∀ y, 0 < f y) (F : Finset S) (x : S) (t : Lev f) :
    ∫⁻ u, (if succeeds f F x u t then (0 : ℝ≥0∞) else 1) ∂(stepLaw f) =
      1 - pLottery f F x t := by
  have : (fun u : Lev f → ℝ => if succeeds f F x u t then (0 : ℝ≥0∞) else 1) =
      Set.indicator {u | succeeds f F x u t}ᶜ 1 := by
    funext u; by_cases h : succeeds f F x u t <;> simp [h, Set.indicator]
  rw [this, lintegral_indicator_one (measurableSet_succeeds f F x t).compl,
    prob_compl_eq_one_sub (measurableSet_succeeds f F x t), measure_succeeds f hf F x t]
theorem open_le (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (F : Finset S) (x : S)
    (u : Lev f → ℝ) :
    ∑ y ∈ Fplus tb f F x u \ F, ENNReal.ofReal (f y) ≤
      ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * (if succeeds f F x u t then 1 else 0) := by
  let g : Lev f → S := fun t => tb.pick (F ∪ Mset f t) x
  let φ : S → ℝ≥0∞ := fun y => if y ∈ F then 0 else ENNReal.ofReal (f y)
  have hsub : Fplus tb f F x u \ F ⊆ (Finset.univ.filter (succeeds f F x u)).image g := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    have h1 := hy.1
    unfold Fplus at h1
    rw [Finset.mem_union] at h1
    rcases h1 with h | h
    · exact absurd h hy.2
    · obtain ⟨t, ht, rfl⟩ := (mem_selected tb f F x u y).1 h
      exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩, rfl⟩
  calc ∑ y ∈ Fplus tb f F x u \ F, ENNReal.ofReal (f y)
        = ∑ y ∈ Fplus tb f F x u \ F, φ y := by
          apply Finset.sum_congr rfl; intro y hy; simp [φ, (Finset.mem_sdiff.1 hy).2]
    _ ≤ ∑ y ∈ (Finset.univ.filter (succeeds f F x u)).image g, φ y :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ t ∈ Finset.univ.filter (succeeds f F x u), φ (g t) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => bot_le)
    _ ≤ ∑ t ∈ Finset.univ.filter (succeeds f F x u), ENNReal.ofReal (t : ℝ) := by
          apply Finset.sum_le_sum; intro t _
          simp only [φ]
          split_ifs with hF
          · exact bot_le
          · have hmem := tb.pick_mem (F ∪ Mset f t) x
              ((Mset_nonempty f t).mono Finset.subset_union_right)
            rw [Finset.mem_union] at hmem
            rcases hmem with h | h
            · exact absurd h hF
            · apply ENNReal.ofReal_le_ofReal
              have h' := (Finset.mem_filter.1 h).2
              exact (le_fhat f hf _).trans h'
    _ = ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * (if succeeds f F x u t then 1 else 0) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp
theorem conn_le (tb : TieBreak S) (f : S → ℝ) (F : Finset S) (x : S) (u : Lev f → ℝ) :
    dset x (Fplus tb f F x u) ≤
      ∑ t : Lev f, (DeltaPrev f F x t - Delta f F x t) *
        (if succeeds f F x u t then 0 else 1) := by
  let Φ : Finset S → ℝ≥0∞ := fun M => min (dset x F) (dset x M)
  have hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A := fun A B h => min_le_min le_rfl (dset_anti x h)
  have htop : Φ (Mset f (Ttop f)) = 0 := by simp [Φ, Mset_Ttop, dset_univ]
  have key : ∀ T₁ : ℝ, T₁ ≤ Ttop f → (∀ t : Lev f, T₁ < (t : ℝ) → ¬ succeeds f F x u t) →
      Φ (Mset f T₁) ≤ ∑ t : Lev f, (DeltaPrev f F x t - Delta f F x t) *
        (if succeeds f F x u t then 0 else 1) := by
    intro T₁ hT hfail
    have h := tele f Φ hΦ T₁ (Ttop f) hT
    rw [htop, tsub_zero, filter_gt_Ttop] at h
    rw [← h]
    calc ∑ t ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ)),
          (Φ (MsetLt f t) - Φ (Mset f t))
        = ∑ t ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ)),
            (DeltaPrev f F x t - Delta f F x t) * (if succeeds f F x u t then 0 else 1) := by
          apply Finset.sum_congr rfl; intro t ht
          rw [if_neg (hfail t (Finset.mem_filter.1 ht).2), mul_one]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  by_cases hne : (Finset.univ.filter (succeeds f F x u)).Nonempty
  · obtain ⟨k, hkdef⟩ : ∃ k, k = (Finset.univ.filter (succeeds f F x u)).max' hne := ⟨_, rfl⟩
    have hks : succeeds f F x u k := by
      have := Finset.max'_mem _ hne; rw [← hkdef] at this; exact (Finset.mem_filter.1 this).2
    calc dset x (Fplus tb f F x u) ≤ Delta f F x k := dset_Fplus_le_of_succeeds tb f F x u k hks
      _ = Φ (Mset f k) := rfl
      _ ≤ _ := key k (lev_le_Ttop f k) (fun t ht hs => by
            have h1 : t ≤ k := by
              rw [hkdef]; exact Finset.le_max' _ t (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
            have h2 : (t : ℝ) ≤ k := h1
            linarith)
  · have hemp : Finset.univ.filter (succeeds f F x u) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 hne
    have hF : Fplus tb f F x u = F := by
      have hsel : selected tb f F x u = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨t, ht, -⟩ := (mem_selected tb f F x u y).1 hy
        have : t ∈ Finset.univ.filter (succeeds f F x u) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
        rw [hemp] at this; simp at this
      unfold Fplus; rw [hsel, Finset.union_empty]
    rw [hF]
    have h0 : Φ (Mset f 0) = dset x F := by simp [Φ, Mset_zero, dset_empty]
    rw [← h0]
    exact key 0 (zero_le_Ttop f) (fun t _ hs => by
      have : t ∈ Finset.univ.filter (succeeds f F x u) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
      rw [hemp] at this; simp at this)
theorem claim43 (tb : TieBreak S) (f : S → ℝ) (hf : ∀ y, 0 < f y) (F : Finset S) (x : S) :
    (∫⁻ u, stepCost tb f F x u ∂(stepLaw f) ≤
        (∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t) +
          ∫⁻ u, dset x (Fplus tb f F x u) ∂(stepLaw f)) ∧
      ((∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t) +
          ∫⁻ u, dset x (Fplus tb f F x u) ∂(stepLaw f) ≤
        2 * ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t) := by
  have hm1 : ∀ t : Lev f, Measurable
      (fun u : Lev f → ℝ => if succeeds f F x u t then (1 : ℝ≥0∞) else 0) :=
    fun t => Measurable.ite (measurableSet_succeeds f F x t) measurable_const measurable_const
  have hm0 : ∀ t : Lev f, Measurable
      (fun u : Lev f → ℝ => if succeeds f F x u t then (0 : ℝ≥0∞) else 1) :=
    fun t => Measurable.ite (measurableSet_succeeds f F x t) measurable_const measurable_const
  have hopen : ∫⁻ u, (∑ t : Lev f, ENNReal.ofReal (t : ℝ) *
      (if succeeds f F x u t then 1 else 0)) ∂(stepLaw f) =
        ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t := by
    rw [lintegral_finsetSum _ (fun t _ => (hm1 t).const_mul _)]
    apply Finset.sum_congr rfl; intro t _
    rw [lintegral_const_mul _ (hm1 t), lintegral_succeeds f hf F x t]
  have hconn : ∫⁻ u, dset x (Fplus tb f F x u) ∂(stepLaw f) ≤
      ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t := by
    calc ∫⁻ u, dset x (Fplus tb f F x u) ∂(stepLaw f)
        ≤ ∫⁻ u, ∑ t : Lev f, (DeltaPrev f F x t - Delta f F x t) *
            (if succeeds f F x u t then 0 else 1) ∂(stepLaw f) :=
          lintegral_mono (fun u => conn_le tb f F x u)
      _ = ∑ t : Lev f, (DeltaPrev f F x t - Delta f F x t) * (1 - pLottery f F x t) := by
          rw [lintegral_finsetSum _ (fun t _ => (hm0 t).const_mul _)]
          apply Finset.sum_congr rfl; intro t _
          rw [lintegral_const_mul _ (hm0 t), lintegral_fail f hf F x t]
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro t _
          exact gap_bound _ _ (lev_ofReal_ne_zero f t) ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · calc ∫⁻ u, stepCost tb f F x u ∂(stepLaw f)
        ≤ ∫⁻ u, ((∑ t : Lev f, ENNReal.ofReal (t : ℝ) * (if succeeds f F x u t then 1 else 0))
            + dset x (Fplus tb f F x u)) ∂(stepLaw f) := by
          apply lintegral_mono; intro u
          unfold stepCost
          exact add_le_add_left (open_le tb f hf F x u) _
      _ = _ := by
          rw [lintegral_add_left (Finset.measurable_sum _ (fun t _ => (hm1 t).const_mul _)),
            hopen]
  · rw [two_mul]; exact add_le_add_right hconn _
end BFLClaimT
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (F : Finset S) (x : S) :
    (∫⁻ u, stepCost tb f F x u ∂(stepLaw f) ≤
        (∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t) +
          ∫⁻ u, dset x (Fplus tb f F x u) ∂(stepLaw f)) ∧
      ((∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t) +
          ∫⁻ u, dset x (Fplus tb f F x u) ∂(stepLaw f) ≤
        2 * ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t) :=
  BFLClaimT.claim43 tb f hf F x
