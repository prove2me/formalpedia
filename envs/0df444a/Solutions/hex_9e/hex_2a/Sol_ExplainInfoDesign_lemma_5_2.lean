-- Prove2me | solution 1 for ExplainInfoDesign.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:53:46.400642+00:00
-- url     : https://prove2.me/submissions/3db8c616-53af-462c-8686-5598d1ab27b1

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
import Definitions.hex_93.hex_3d.Def_ExplainInfoDesign_Algorithm1
open MeasureTheory Set

namespace A1

open ExplainInfoDesign

/-- monotone on an initial segment -/
lemma mono_seg {f : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, f i ≤ f (i + 1)) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ N → f i ≤ f j := by
  intro i j hij hjN
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h1 | h1
    · rw [h1]
    · exact (ih (by omega) (by omega)).trans (h j (by omega))

lemma sig_le_one {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (θ : ℝ) : π.sig s θ ≤ 1 := by
  have h := π.sum_sig θ
  have : π.sig s θ ≤ ∑ t, π.sig t θ :=
    Finset.single_le_sum (fun t _ => π.sig_nonneg t θ) (Finset.mem_univ s)
  linarith

section
variable {F : Measure ℝ} [IsFiniteMeasure F]

lemma integrable_bdd {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1) :
    Integrable g F :=
  Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0 θ, h1 θ])

lemma integrable_mul_id {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1)
    (hθ : Integrable (fun θ : ℝ => θ) F) : Integrable (fun θ => g θ * θ) F := by
  refine hθ.mono ((hg.mul measurable_id).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun θ => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have : |g θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h0 θ, h1 θ]
  calc |g θ| * |θ| ≤ 1 * |θ| := by gcongr
    _ = |θ| := one_mul _

/-- strict mean location -/
lemma mean_strict [NullSingletonClass F] (hθ : Integrable (fun θ : ℝ => θ) F)
    {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1) {lo hi : ℝ}
    (hsupp : ∀ᵐ θ ∂F, θ ∉ Icc lo hi → g θ = 0) (hp : 0 < ∫ θ, g θ ∂F) :
    lo * ∫ θ, g θ ∂F < ∫ θ, g θ * θ ∂F ∧ ∫ θ, g θ * θ ∂F < hi * ∫ θ, g θ ∂F := by
  have hgi := integrable_bdd (F := F) hg h0 h1
  have hgθ := integrable_mul_id hg h0 h1 hθ
  have hlo : (∀ᵐ θ ∂F, θ ≠ lo) := by
    rw [ae_iff]; simpa using (measure_singleton lo : F {lo} = 0)
  have hhi : (∀ᵐ θ ∂F, θ ≠ hi) := by
    rw [ae_iff]; simpa using (measure_singleton hi : F {hi} = 0)
  constructor
  · -- ∫ g (θ - lo) > 0
    have hnn : 0 ≤ᵐ[F] fun θ => g θ * (θ - lo) := by
      filter_upwards [hsupp] with θ hθs
      by_cases hm : θ ∈ Icc lo hi
      · exact mul_nonneg (h0 θ) (by linarith [hm.1])
      · simp [hθs hm]
    have hint : Integrable (fun θ => g θ * (θ - lo)) F := by
      have : (fun θ => g θ * (θ - lo)) = fun θ => g θ * θ - lo * g θ := by funext θ; ring
      rw [this]; exact hgθ.sub (hgi.const_mul lo)
    have hpos : 0 < ∫ θ, g θ * (θ - lo) ∂F := by
      rcases (integral_nonneg_of_ae hnn).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h.symm
        have : g =ᵐ[F] 0 := by
          filter_upwards [hz, hlo] with θ h1 h2
          have : θ - lo ≠ 0 := sub_ne_zero.2 h2
          simpa [this] using h1
        rw [integral_congr_ae this] at hp; simp at hp
    have : ∫ θ, g θ * (θ - lo) ∂F = ∫ θ, g θ * θ ∂F - lo * ∫ θ, g θ ∂F := by
      have : (fun θ => g θ * (θ - lo)) = fun θ => g θ * θ - lo * g θ := by funext θ; ring
      rw [this, integral_sub hgθ (hgi.const_mul lo), integral_const_mul]
    linarith
  · have hnn : 0 ≤ᵐ[F] fun θ => g θ * (hi - θ) := by
      filter_upwards [hsupp] with θ hθs
      by_cases hm : θ ∈ Icc lo hi
      · exact mul_nonneg (h0 θ) (by linarith [hm.2])
      · simp [hθs hm]
    have hint : Integrable (fun θ => g θ * (hi - θ)) F := by
      have : (fun θ => g θ * (hi - θ)) = fun θ => hi * g θ - g θ * θ := by funext θ; ring
      rw [this]; exact (hgi.const_mul hi).sub hgθ
    have hpos : 0 < ∫ θ, g θ * (hi - θ) ∂F := by
      rcases (integral_nonneg_of_ae hnn).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h.symm
        have : g =ᵐ[F] 0 := by
          filter_upwards [hz, hhi] with θ h1 h2
          have : hi - θ ≠ 0 := sub_ne_zero.2 (Ne.symm h2)
          simpa [this] using h1
        rw [integral_congr_ae this] at hp; simp at hp
    have : ∫ θ, g θ * (hi - θ) ∂F = hi * ∫ θ, g θ ∂F - ∫ θ, g θ * θ ∂F := by
      have : (fun θ => g θ * (hi - θ)) = fun θ => hi * g θ - g θ * θ := by funext θ; ring
      rw [this, integral_sub (hgi.const_mul hi) hgθ, integral_const_mul]
    linarith

/-- leftmost-piece lemma -/
lemma left_piece (hθ : Integrable (fun θ : ℝ => θ) F) [NullSingletonClass F]
    {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1) {lo hi c μ : ℝ}
    (hsupp : ∀ᵐ θ ∂F, θ ∉ Icc lo hi → g θ = 0)
    (hμg : ∫ θ, g θ * θ ∂F = μ * ∫ θ, g θ ∂F)
    (hμA : ∫ θ in Ioo lo c, θ ∂F = μ * F.real (Ioo lo c)) (hμc : μ < c) :
    ∫ θ, g θ ∂F ≤ F.real (Ioo lo c) := by
  set A := Ioo lo c
  have hA : MeasurableSet A := measurableSet_Ioo
  set h : ℝ → ℝ := A.indicator 1
  have hgi := integrable_bdd (F := F) hg h0 h1
  have hgθ := integrable_mul_id hg h0 h1 hθ
  have hhi : Integrable h F := (integrable_const (1:ℝ)).indicator hA
  have hhθ : Integrable (fun θ => h θ * θ) F := by
    have : (fun θ => h θ * θ) = A.indicator (fun θ => θ) := by
      funext θ; by_cases hm : θ ∈ A <;> simp [h, hm]
    rw [this]; exact hθ.indicator hA
  have hlo : (∀ᵐ θ ∂F, θ ≠ lo) := by
    rw [ae_iff]; simpa using (measure_singleton lo : F {lo} = 0)
  -- pointwise inequality
  have hpt : ∀ᵐ θ ∂F, (c - μ) * (g θ - h θ) ≤ (θ - μ) * (g θ - h θ) := by
    filter_upwards [hsupp, hlo] with θ hs hl
    by_cases hm : θ ∈ A
    · have hh : h θ = 1 := by simp [h, hm]
      rw [hh]
      have : g θ - 1 ≤ 0 := by linarith [h1 θ]
      have : θ - μ ≤ c - μ := by linarith [hm.2]
      nlinarith
    · have hh : h θ = 0 := by simp [h, hm]
      rw [hh, sub_zero]
      by_cases hI : θ ∈ Icc lo hi
      · have hc : c ≤ θ := by
          by_contra hc; push Not at hc
          exact hm ⟨lt_of_le_of_ne hI.1 (Ne.symm hl), hc⟩
        have := h0 θ
        nlinarith
      · rw [hs hI]; simp
  have hI1 : Integrable (fun θ => (c - μ) * (g θ - h θ)) F := (hgi.sub hhi).const_mul _
  have hI2 : Integrable (fun θ => (θ - μ) * (g θ - h θ)) F := by
    have : (fun θ => (θ - μ) * (g θ - h θ)) =
        fun θ => (g θ * θ - h θ * θ) - μ * (g θ - h θ) := by funext θ; ring
    rw [this]; exact (hgθ.sub hhθ).sub ((hgi.sub hhi).const_mul μ)
  have hle := integral_mono_ae hI1 hI2 hpt
  have hhint : ∫ θ, h θ ∂F = F.real A := by
    simp only [h]; rw [integral_indicator_one hA]
  have hhθint : ∫ θ, h θ * θ ∂F = ∫ θ in A, θ ∂F := by
    have : (fun θ => h θ * θ) = A.indicator (fun θ => θ) := by
      funext θ; by_cases hm : θ ∈ A <;> simp [h, hm]
    rw [this, integral_indicator hA]
  have e2 : ∫ θ, (θ - μ) * (g θ - h θ) ∂F = 0 := by
    have : (fun θ => (θ - μ) * (g θ - h θ)) =
        fun θ => (g θ * θ - h θ * θ) - μ * (g θ - h θ) := by funext θ; ring
    have iA : Integrable (fun θ => g θ * θ - h θ * θ) F := hgθ.sub hhθ
    have iB : Integrable (fun θ => μ * (g θ - h θ)) F := (hgi.sub hhi).const_mul μ
    have iC : Integrable (fun θ => g θ - h θ) F := hgi.sub hhi
    rw [this, integral_sub iA iB, integral_sub hgθ hhθ,
      integral_const_mul, integral_sub hgi hhi, hhint, hhθint, hμg, hμA]
    ring
  rw [e2, integral_const_mul, integral_sub hgi hhi, hhint] at hle
  have : 0 < c - μ := by linarith
  nlinarith

/-- rightmost-piece lemma -/
lemma right_piece (hθ : Integrable (fun θ : ℝ => θ) F) [NullSingletonClass F]
    {g : ℝ → ℝ} (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1) {lo hi c μ : ℝ}
    (hsupp : ∀ᵐ θ ∂F, θ ∉ Icc lo hi → g θ = 0)
    (hμg : ∫ θ, g θ * θ ∂F = μ * ∫ θ, g θ ∂F)
    (hμA : ∫ θ in Ioo c hi, θ ∂F = μ * F.real (Ioo c hi)) (hμc : c < μ) :
    ∫ θ, g θ ∂F ≤ F.real (Ioo c hi) := by
  set A := Ioo c hi
  have hA : MeasurableSet A := measurableSet_Ioo
  set h : ℝ → ℝ := A.indicator 1
  have hgi := integrable_bdd (F := F) hg h0 h1
  have hgθ := integrable_mul_id hg h0 h1 hθ
  have hhi : Integrable h F := (integrable_const (1:ℝ)).indicator hA
  have hhθ : Integrable (fun θ => h θ * θ) F := by
    have : (fun θ => h θ * θ) = A.indicator (fun θ => θ) := by
      funext θ; by_cases hm : θ ∈ A <;> simp [h, hm]
    rw [this]; exact hθ.indicator hA
  have hhi' : (∀ᵐ θ ∂F, θ ≠ hi) := by
    rw [ae_iff]; simpa using (measure_singleton hi : F {hi} = 0)
  have hpt : ∀ᵐ θ ∂F, (μ - c) * (g θ - h θ) ≤ (μ - θ) * (g θ - h θ) := by
    filter_upwards [hsupp, hhi'] with θ hs hl
    by_cases hm : θ ∈ A
    · have hh : h θ = 1 := by simp [h, hm]
      rw [hh]
      have : g θ - 1 ≤ 0 := by linarith [h1 θ]
      have : μ - θ ≤ μ - c := by linarith [hm.1]
      nlinarith
    · have hh : h θ = 0 := by simp [h, hm]
      rw [hh, sub_zero]
      by_cases hI : θ ∈ Icc lo hi
      · have hc : θ ≤ c := by
          by_contra hc; push Not at hc
          exact hm ⟨hc, lt_of_le_of_ne hI.2 hl⟩
        have := h0 θ
        nlinarith
      · rw [hs hI]; simp
  have hI1 : Integrable (fun θ => (μ - c) * (g θ - h θ)) F := (hgi.sub hhi).const_mul _
  have hI2 : Integrable (fun θ => (μ - θ) * (g θ - h θ)) F := by
    have : (fun θ => (μ - θ) * (g θ - h θ)) =
        fun θ => μ * (g θ - h θ) - (g θ * θ - h θ * θ) := by funext θ; ring
    rw [this]; exact ((hgi.sub hhi).const_mul μ).sub (hgθ.sub hhθ)
  have hle := integral_mono_ae hI1 hI2 hpt
  have hhint : ∫ θ, h θ ∂F = F.real A := by
    simp only [h]; rw [integral_indicator_one hA]
  have hhθint : ∫ θ, h θ * θ ∂F = ∫ θ in A, θ ∂F := by
    have : (fun θ => h θ * θ) = A.indicator (fun θ => θ) := by
      funext θ; by_cases hm : θ ∈ A <;> simp [h, hm]
    rw [this, integral_indicator hA]
  have e2 : ∫ θ, (μ - θ) * (g θ - h θ) ∂F = 0 := by
    have : (fun θ => (μ - θ) * (g θ - h θ)) =
        fun θ => μ * (g θ - h θ) - (g θ * θ - h θ * θ) := by funext θ; ring
    have iA : Integrable (fun θ => g θ * θ - h θ * θ) F := hgθ.sub hhθ
    have iB : Integrable (fun θ => μ * (g θ - h θ)) F := (hgi.sub hhi).const_mul μ
    have iC : Integrable (fun θ => g θ - h θ) F := hgi.sub hhi
    rw [this, integral_sub iB iA, integral_sub hgθ hhθ,
      integral_const_mul, integral_sub hgi hhi, hhint, hhθint, hμg, hμA]
    ring
  rw [e2, integral_const_mul, integral_sub hgi hhi, hhint] at hle
  have : 0 < μ - c := by linarith
  nlinarith

end


section cells
variable {F : Measure ℝ} [IsProbabilityMeasure F] [NullSingletonClass F]

lemma ind_mul_id {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ θ, s.indicator 1 θ * θ ∂F = ∫ θ in s, θ ∂F := by
  have : (fun θ => s.indicator 1 θ * θ) = s.indicator (fun θ => θ) := by
    funext θ; by_cases h : θ ∈ s <;> simp [h]
  rw [this, integral_indicator hs]

lemma ioo_bounds (hθ : Integrable (fun θ : ℝ => θ) F) {x y : ℝ} (hpos : 0 < F.real (Ioo x y)) :
    x * F.real (Ioo x y) < ∫ θ in Ioo x y, θ ∂F ∧ ∫ θ in Ioo x y, θ ∂F < y * F.real (Ioo x y) := by
  have hm : MeasurableSet (Ioo x y) := measurableSet_Ioo
  have hg : Measurable ((Ioo x y).indicator (1 : ℝ → ℝ)) := measurable_one.indicator hm
  have h0 : ∀ θ, 0 ≤ (Ioo x y).indicator (1 : ℝ → ℝ) θ := fun θ => by
    by_cases h : θ ∈ Ioo x y <;> simp [h]
  have h1 : ∀ θ, (Ioo x y).indicator (1 : ℝ → ℝ) θ ≤ 1 := fun θ => by
    by_cases h : θ ∈ Ioo x y <;> simp [h]
  have hsupp : ∀ᵐ θ ∂F, θ ∉ Icc x y → (Ioo x y).indicator (1 : ℝ → ℝ) θ = 0 :=
    Filter.Eventually.of_forall fun θ hθ' => by
      have : θ ∉ Ioo x y := fun h => hθ' (Ioo_subset_Icc_self h)
      simp [this]
  have hp : 0 < ∫ θ, (Ioo x y).indicator (1 : ℝ → ℝ) θ ∂F := by
    rw [integral_indicator_one hm]; exact hpos
  have := mean_strict hθ hg h0 h1 hsupp hp
  rw [integral_indicator_one hm, ind_mul_id hm] at this
  exact this

lemma sigProb_nonneg {K : ℕ} (π : Scheme ℝ K) (s : Fin K) : 0 ≤ sigProb F π s :=
  integral_nonneg (π.sig_nonneg s)

lemma moment_eq (hθ : Integrable (fun θ : ℝ => θ) F) {K : ℕ} (π : Scheme ℝ K) (s : Fin K) :
    ∫ θ, π.sig s θ * θ ∂F = sigProb F π s * postMean F π s := by
  unfold postMean
  simp only [smul_eq_mul]
  by_cases hp : sigProb F π s = 0
  · rw [hp, zero_mul]
    have hz : π.sig s =ᵐ[F] 0 := by
      have hi := integrable_bdd (F := F) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s)
      exact (integral_eq_zero_iff_of_nonneg (fun θ => π.sig_nonneg s θ) hi).1 hp
    have : (fun θ => π.sig s θ * θ) =ᵐ[F] 0 := by
      filter_upwards [hz] with θ h; simp [h]
    rw [integral_congr_ae this]; simp
  · field_simp

variable {K n : ℕ} {π : Scheme ℝ K} {b : ℕ → ℝ} {part : Fin K → Fin n}

lemma cell_disj (hπ : IsBiPoolingWith F π n b part) {i j : Fin n} (hij : j ≠ i) {θ : ℝ}
    (hθ : θ ∈ Ioo (b i) (b (i + 1))) : θ ∉ Icc (b j) (b (j + 1)) := by
  obtain ⟨_, _, hmono, _, _⟩ := hπ
  intro hθ'
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · have : b (j + 1) ≤ b i := mono_seg hmono (by omega) (by omega)
    linarith [hθ.1, hθ'.2]
  · have : b (i + 1) ≤ b j := mono_seg hmono (by omega) (by omega)
    linarith [hθ.2, hθ'.1]

lemma cell_ae (hπ : IsBiPoolingWith F π n b part) (i : Fin n) :
    ∀ᵐ θ ∂F, (Ioo (b i) (b (i + 1))).indicator 1 θ =
      ∑ s ∈ Finset.univ.filter (fun s => part s = i), π.sig s θ := by
  have hsupp := hπ.2.2.2.1
  have hne : ∀ᵐ θ ∂F, ∀ j : ℕ, θ ≠ b j := ae_all_iff.2 fun j => by
    rw [ae_iff]; simpa using (measure_singleton (b j) : F {b j} = 0)
  filter_upwards [ae_all_iff.2 hsupp, hne] with θ hS hN
  by_cases hθ : θ ∈ Ioo (b i) (b (i + 1))
  · rw [indicator_of_mem hθ, Pi.one_apply]
    have hall := π.sum_sig θ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => part s = i)] at hall
    have : ∑ s ∈ Finset.univ.filter (fun s => ¬ part s = i), π.sig s θ = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact hS s (cell_disj hπ hs hθ)
    linarith
  · rw [indicator_of_notMem hθ]
    symm
    apply Finset.sum_eq_zero
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    apply hS s
    rw [hs]
    intro hc
    exact hθ ⟨lt_of_le_of_ne hc.1 (fun h => hN i h.symm),
      lt_of_le_of_ne hc.2 (fun h => hN (i + 1) h)⟩

lemma cell_mass (hπ : IsBiPoolingWith F π n b part) (i : Fin n) :
    F.real (Ioo (b i) (b (i + 1))) = ∑ s ∈ Finset.univ.filter (fun s => part s = i), sigProb F π s := by
  rw [← integral_indicator_one measurableSet_Ioo, integral_congr_ae (cell_ae hπ i),
    integral_finsetSum]
  · rfl
  · intro s _
    exact integrable_bdd (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s)

lemma cell_moment (hθ : Integrable (fun θ : ℝ => θ) F) (hπ : IsBiPoolingWith F π n b part)
    (i : Fin n) :
    ∫ θ in Ioo (b i) (b (i + 1)), θ ∂F =
      ∑ s ∈ Finset.univ.filter (fun s => part s = i), sigProb F π s * postMean F π s := by
  rw [← ind_mul_id measurableSet_Ioo]
  have : (fun θ => (Ioo (b i) (b (i + 1))).indicator 1 θ * θ) =ᵐ[F]
      fun θ => ∑ s ∈ Finset.univ.filter (fun s => part s = i), π.sig s θ * θ := by
    filter_upwards [cell_ae hπ i] with θ h
    rw [h, Finset.sum_mul]
  rw [integral_congr_ae this, integral_finsetSum]
  · exact Finset.sum_congr rfl fun s _ => moment_eq hθ π s
  · intro s _
    exact integrable_mul_id (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s) hθ


lemma b_mem (hπ : IsBiPoolingWith F π n b part) {j : ℕ} (hj : j ≤ n) : 0 ≤ b j ∧ b j ≤ 1 := by
  obtain ⟨h0, h1, hmono, _, _⟩ := hπ
  constructor
  · rw [← h0]; exact mono_seg hmono (Nat.zero_le _) hj
  · rw [← h1]; exact mono_seg hmono hj le_rfl

lemma mean_loc (hθ : Integrable (fun θ : ℝ => θ) F) (hπ : IsBiPoolingWith F π n b part)
    (s : Fin K) (hp : 0 < sigProb F π s) :
    b (part s) < postMean F π s ∧ postMean F π s < b (part s + 1) := by
  have h := mean_strict hθ (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s)
    (hπ.2.2.2.1 s) hp
  have hm := moment_eq hθ π s
  change b (part s) * sigProb F π s < _ ∧ _ < b (part s + 1) * sigProb F π s at h
  rw [hm] at h
  constructor
  · nlinarith [h.1]
  · nlinarith [h.2]

lemma pair_ne {i : Fin n} {s₁ s₂ : Fin K} (h : IsTwoSignalPair F π part i s₁ s₂) : s₁ ≠ s₂ := by
  intro e; subst e; exact lt_irrefl _ h.2.2.2.2

lemma pair_filter (hπ : IsBiPoolingWith F π n b part) {i : Fin n} {s₁ s₂ : Fin K}
    (h : IsTwoSignalPair F π part i s₁ s₂) :
    Finset.univ.filter (fun s : Fin K => part s = i ∧ 0 < sigProb F π s) = {s₁, s₂} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hs with rfl | rfl
    · exact ⟨h.1, h.2.2.1⟩
    · exact ⟨h.2.1, h.2.2.2.1⟩
  · rw [Finset.card_pair (pair_ne h)]; exact hπ.2.2.2.2 i

lemma pair_unique (hπ : IsBiPoolingWith F π n b part) {i : Fin n} {s₁ s₂ t₁ t₂ : Fin K}
    (h : IsTwoSignalPair F π part i s₁ s₂) (h' : IsTwoSignalPair F π part i t₁ t₂) :
    t₁ = s₁ ∧ t₂ = s₂ := by
  have hP := pair_filter hπ h
  have ht1 : t₁ ∈ ({s₁, s₂} : Finset (Fin K)) := by
    rw [← hP]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h'.1, h'.2.2.1⟩
  have ht2 : t₂ ∈ ({s₁, s₂} : Finset (Fin K)) := by
    rw [← hP]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h'.2.1, h'.2.2.2.1⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
  have hne := pair_ne h'
  have hlt := h.2.2.2.2
  have hlt' := h'.2.2.2.2
  rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨rfl, rfl⟩
  · exact absurd (hlt.trans hlt') (lt_irrefl _)
  · exact absurd rfl hne

lemma pair_sum (hπ : IsBiPoolingWith F π n b part) {i : Fin n} {s₁ s₂ : Fin K}
    (h : IsTwoSignalPair F π part i s₁ s₂) (g : Fin K → ℝ)
    (hg : ∀ s, sigProb F π s = 0 → g s = 0) :
    ∑ s ∈ Finset.univ.filter (fun s => part s = i), g s = g s₁ + g s₂ := by
  have : ∑ s ∈ Finset.univ.filter (fun s => part s = i), g s =
      ∑ s ∈ Finset.univ.filter (fun s : Fin K => part s = i ∧ 0 < sigProb F π s), g s := by
    symm
    apply Finset.sum_subset
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.1
    · intro s hs hs'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hs hs'
      exact hg s (le_antisymm (hs' hs) (sigProb_nonneg π s))
  rw [this, pair_filter hπ h, Finset.sum_pair (pair_ne h)]

end cells

section cuts
variable {F : Measure ℝ} [IsProbabilityMeasure F] [NullSingletonClass F]

lemma prim_eq (hθ : Integrable (fun θ : ℝ => θ) F) (μ : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    ∫ θ in x..y, (θ - μ) ∂F = ∫ θ in Ioo x y, θ ∂F - μ * F.real (Ioo x y) := by
  rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
    integral_sub hθ.integrableOn (integrableOn_const), setIntegral_const, smul_eq_mul, mul_comm]

lemma cut_left (hθ : Integrable (fun θ : ℝ => θ) F)
    (hfull : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < F.real (Ioo x y))
    {lo hi μ : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (hlo : lo < μ) (hhi : μ < hi)
    (hgt : μ * F.real (Ioo lo hi) < ∫ θ in Ioo lo hi, θ ∂F) :
    ∃ c ∈ Ioo lo hi, condMean F lo c = μ := by
  set G : ℝ → ℝ := fun c => ∫ θ in lo..c, (θ - μ) ∂F
  have hint : Integrable (fun θ : ℝ => θ - μ) F := hθ.sub (integrable_const μ)
  have hG : Continuous G := hint.continuous_primitive lo
  have hGμ : G μ < 0 := by
    simp only [G]; rw [prim_eq hθ μ hlo.le]
    have := (ioo_bounds hθ (hfull lo μ h0 hlo (by linarith))).2
    linarith
  have hGhi : 0 < G hi := by
    simp only [G]; rw [prim_eq hθ μ (hlo.trans hhi).le]; linarith
  obtain ⟨c, hc, hGc⟩ := intermediate_value_Icc hhi.le hG.continuousOn ⟨hGμ.le, hGhi.le⟩
  have hcμ : μ < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hchi : c < hi := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  refine ⟨c, ⟨hlo.trans hcμ, hchi⟩, ?_⟩
  have hpos := hfull lo c h0 (hlo.trans hcμ) (by linarith)
  simp only [G] at hGc
  rw [prim_eq hθ μ (hlo.trans hcμ).le] at hGc
  unfold condMean
  rw [div_eq_iff hpos.ne']; linarith

lemma cut_right (hθ : Integrable (fun θ : ℝ => θ) F)
    (hfull : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < F.real (Ioo x y))
    {lo hi μ : ℝ} (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (hlo : lo < μ) (hhi : μ < hi)
    (hlt : ∫ θ in Ioo lo hi, θ ∂F < μ * F.real (Ioo lo hi)) :
    ∃ c ∈ Ioo lo hi, condMean F c hi = μ := by
  set H : ℝ → ℝ := fun c => -∫ θ in hi..c, (θ - μ) ∂F
  have hint : Integrable (fun θ : ℝ => θ - μ) F := hθ.sub (integrable_const μ)
  have hH : Continuous H := (hint.continuous_primitive hi).neg
  have hHeq : ∀ c, c ≤ hi → H c = ∫ θ in Ioo c hi, θ ∂F - μ * F.real (Ioo c hi) := by
    intro c hc
    simp only [H]; rw [intervalIntegral.integral_symm, neg_neg, prim_eq hθ μ hc]
  have hHlo : H lo < 0 := by rw [hHeq lo (hlo.trans hhi).le]; linarith
  have hHμ : 0 < H μ := by
    rw [hHeq μ hhi.le]
    have := (ioo_bounds hθ (hfull μ hi (by linarith) hhi h1)).1
    linarith
  obtain ⟨c, hc, hHc⟩ := intermediate_value_Icc hlo.le hH.continuousOn ⟨hHlo.le, hHμ.le⟩
  have hloc : lo < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hcμ : c < μ := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  refine ⟨c, ⟨hloc, hcμ.trans hhi⟩, ?_⟩
  have hpos := hfull c hi (by linarith) (hcμ.trans hhi) h1
  rw [hHeq c (hcμ.trans hhi).le] at hHc
  unfold condMean
  rw [div_eq_iff hpos.ne']; linarith

end cuts

section part12
variable {F : Measure ℝ} [IsProbabilityMeasure F] [NullSingletonClass F]
variable {K n : ℕ} {π : Scheme ℝ K} {b : ℕ → ℝ} {part : Fin K → Fin n}

lemma cell_b (hπ : IsBiPoolingWith F π n b part) (i : Fin n) : 0 ≤ b i ∧ b (i + 1) ≤ 1 :=
  ⟨(b_mem hπ i.2.le).1, (b_mem hπ (Nat.succ_le_of_lt i.2)).2⟩

lemma pair_facts (hθ : Integrable (fun θ : ℝ => θ) F) (hπ : IsBiPoolingWith F π n b part)
    {i : Fin n} {s₁ s₂ : Fin K} (h : IsTwoSignalPair F π part i s₁ s₂) :
    F.real (Ioo (b i) (b (i + 1))) = sigProb F π s₁ + sigProb F π s₂ ∧
    ∫ θ in Ioo (b i) (b (i + 1)), θ ∂F =
      sigProb F π s₁ * postMean F π s₁ + sigProb F π s₂ * postMean F π s₂ ∧
    b i < postMean F π s₁ ∧ postMean F π s₂ < b (i + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cell_mass hπ i]; exact pair_sum hπ h _ (fun s hs => hs)
  · rw [cell_moment hθ hπ i]; exact pair_sum hπ h _ (fun s hs => by simp [hs])
  · have := (mean_loc hθ hπ s₁ h.2.2.1).1; rw [h.1] at this; exact this
  · have := (mean_loc hθ hπ s₂ h.2.2.2.1).2; rw [h.2.1] at this; exact this

lemma part1 (hθ : Integrable (fun θ : ℝ => θ) F)
    (hfull : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < F.real (Ioo x y))
    (hπ : IsBiPoolingWith F π n b part) (u : ℝ → ℝ) :
    ∃ c : Fin n → ℝ, IsAlg1Cutoffs F u π b part c := by
  have key : ∀ i : Fin n, ∃ ci : ℝ, ∀ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂ →
      ci ∈ Ioo (b i) (b (i + 1)) ∧
      (sigProb F π s₂ * u (postMean F π s₂) ≤ sigProb F π s₁ * u (postMean F π s₁) →
        condMean F (b i) ci = postMean F π s₁) ∧
      (sigProb F π s₁ * u (postMean F π s₁) < sigProb F π s₂ * u (postMean F π s₂) →
        condMean F ci (b (i + 1)) = postMean F π s₂) := by
    intro i
    by_cases hP : ∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂
    · obtain ⟨s₁, s₂, h⟩ := hP
      obtain ⟨hmass, hmom, l1, l2⟩ := pair_facts hθ hπ h
      obtain ⟨hb0, hb1⟩ := cell_b hπ i
      have hlt := h.2.2.2.2
      have hp1 := h.2.2.1
      have hp2 := h.2.2.2.1
      by_cases hcmp : sigProb F π s₂ * u (postMean F π s₂) ≤ sigProb F π s₁ * u (postMean F π s₁)
      · have hm := mul_lt_mul_of_pos_left hlt hp2
        obtain ⟨c, hc, hcm⟩ := cut_left hθ hfull hb0 hb1 l1 (hlt.trans l2)
          (by rw [hmass, hmom]; linarith)
        refine ⟨c, fun t₁ t₂ ht => ?_⟩
        obtain ⟨rfl, rfl⟩ := pair_unique hπ h ht
        exact ⟨hc, fun _ => hcm, fun h' => absurd h' (not_lt.2 hcmp)⟩
      · have hm := mul_lt_mul_of_pos_left hlt hp1
        obtain ⟨c, hc, hcm⟩ := cut_right hθ hfull hb0 hb1 (l1.trans hlt) l2
          (by rw [hmass, hmom]; linarith)
        refine ⟨c, fun t₁ t₂ ht => ?_⟩
        obtain ⟨rfl, rfl⟩ := pair_unique hπ h ht
        exact ⟨hc, fun h' => absurd h' hcmp, fun _ => hcm⟩
    · exact ⟨0, fun s₁ s₂ h => absurd ⟨s₁, s₂, h⟩ hP⟩
  choose c hc using key
  exact ⟨c, fun i s₁ s₂ h => hc i s₁ s₂ h⟩

end part12
lemma ioo_disj {K : ℕ} {a : ℕ → ℝ} (hmono : ∀ i < K, a i ≤ a (i + 1)) {j k : Fin K}
    (hjk : j ≠ k) {θ : ℝ} (hj : θ ∈ Ioo (a j) (a (j + 1))) : θ ∉ Ioo (a k) (a (k + 1)) := by
  intro hk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
  · have : a (j + 1) ≤ a k := mono_seg hmono (by omega) (by omega)
    linarith [hj.2, hk.1]
  · have : a (k + 1) ≤ a j := mono_seg hmono (by omega) (by omega)
    linarith [hj.1, hk.2]

lemma part_scheme (Cs : Finset ℝ) (K : ℕ) (hcard : Cs.card ≤ K + 1)
    (h01 : ∀ y ∈ Cs, 0 ≤ y ∧ y ≤ 1) (h0 : (0 : ℝ) ∈ Cs) (h1 : (1 : ℝ) ∈ Cs) :
    ∃ πA : Scheme ℝ K, IsPartitionalWith (↑Cs) K πA := by
  classical
  set N := Cs.card with hNdef
  have hN : 2 ≤ N := by
    have : ({0, 1} : Finset ℝ) ⊆ Cs := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair (by norm_num)] at this; exact this
  have hK : 0 < K := by omega
  set e := Cs.orderEmbOfFin hNdef.symm
  have he_mem : ∀ j, e j ∈ Cs := fun j => Cs.orderEmbOfFin_mem hNdef.symm j
  have he_rng : ∀ y ∈ Cs, ∃ j, e j = y := by
    intro y hy
    have : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
    exact this
  have he0 : e ⟨0, by omega⟩ = 0 := by
    obtain ⟨j, hj⟩ := he_rng 0 h0
    have : e ⟨0, by omega⟩ ≤ e j := e.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
    have := (h01 _ (he_mem ⟨0, by omega⟩)).1
    linarith
  have heN : e ⟨N - 1, by omega⟩ = 1 := by
    obtain ⟨j, hj⟩ := he_rng 1 h1
    have : e j ≤ e ⟨N - 1, by omega⟩ := e.monotone (Fin.mk_le_mk.2 (by omega))
    have := (h01 _ (he_mem ⟨N - 1, by omega⟩)).2
    linarith
  set a : ℕ → ℝ := fun i => if h : i < N then e ⟨i, h⟩ else 1 with ha_def
  have ha_mem : ∀ i, a i ∈ Cs := by
    intro i; simp only [ha_def]; split_ifs
    · exact he_mem _
    · exact h1
  have ha0 : a 0 = 0 := by simp only [ha_def, dif_pos (show 0 < N by omega)]; exact he0
  have haK : a K = 1 := by
    simp only [ha_def]; split_ifs with h
    · have : K = N - 1 := by omega
      simp only [this]; exact heN
    · rfl
  have hmono : ∀ i < K, a i ≤ a (i + 1) := by
    intro i _
    simp only [ha_def]
    split_ifs with h h'
    · exact e.monotone (Fin.mk_le_mk.2 (by omega))
    · exact (h01 _ (he_mem _)).2
    · omega
    · exact le_rfl
  set R : Set ℝ := ⋂ j : Fin K, (Ioo (a j) (a (j + 1)))ᶜ with hR
  have hRm : MeasurableSet R := MeasurableSet.iInter fun j => measurableSet_Ioo.compl
  let k0 : Fin K := ⟨0, hK⟩
  let sig : Fin K → ℝ → ℝ := fun k θ =>
    (Ioo (a k) (a (k + 1))).indicator 1 θ + (if k = k0 then R.indicator 1 θ else 0)
  have hsig_meas : ∀ k, Measurable (sig k) := by
    intro k
    refine (measurable_one.indicator measurableSet_Ioo).add ?_
    split_ifs
    · exact measurable_one.indicator hRm
    · exact measurable_const
  have hsig_nonneg : ∀ k θ, 0 ≤ sig k θ := by
    intro k θ
    have h1' : 0 ≤ (Ioo (a k) (a (k + 1))).indicator (1 : ℝ → ℝ) θ :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) θ
    have h2' : 0 ≤ (if k = k0 then R.indicator (1 : ℝ → ℝ) θ else 0) := by
      split_ifs
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) θ
      · exact le_rfl
    exact add_nonneg h1' h2'
  have hsum : ∀ θ, ∑ k, sig k θ = 1 := by
    intro θ
    simp only [sig, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hθ : ∃ j : Fin K, θ ∈ Ioo (a j) (a (j + 1))
    · obtain ⟨j, hj⟩ := hθ
      have hnR : θ ∉ R := by
        simp only [hR, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not]; exact ⟨j, hj⟩
      rw [Set.indicator_of_notMem hnR, Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hk
        exact Set.indicator_of_notMem (ioo_disj hmono (Ne.symm hk) hj) _
      · simp
    · push Not at hθ
      have hRθ : θ ∈ R := by
        simp only [hR, Set.mem_iInter, Set.mem_compl_iff]; exact hθ
      rw [Set.indicator_of_mem hRθ, Finset.sum_eq_zero]
      · simp
      · intro k _; exact Set.indicator_of_notMem (hθ k) _
  refine ⟨⟨sig, hsig_meas, hsig_nonneg, hsum⟩, a, ha0, haK, hmono,
    fun i _ => Finset.mem_coe.2 (ha_mem i), ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj⟩ := he_rng y (Finset.mem_coe.1 hy)
    refine ⟨j, by omega, ?_⟩
    simp only [ha_def, dif_pos j.2]; exact hj
  · intro i θ hθ
    simp only [sig]
    have hnR : θ ∉ R := by
      simp only [hR, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not]; exact ⟨i, hθ⟩
    rw [Set.indicator_of_mem hθ, Set.indicator_of_notMem hnR]
    simp


section part2s
variable {F : Measure ℝ} [IsProbabilityMeasure F] [NullSingletonClass F]
variable {K n : ℕ} {π : Scheme ℝ K} {b : ℕ → ℝ} {part : Fin K → Fin n}

lemma total_pos_card (part : Fin K → Fin n) (q : Fin K → Prop) [DecidablePred q] :
    ∑ i : Fin n, (Finset.univ.filter (fun s => part s = i ∧ q s)).card ≤ K := by
  classical
  calc ∑ i : Fin n, (Finset.univ.filter (fun s => part s = i ∧ q s)).card
      = ∑ i : Fin n, ∑ s : Fin K, (if part s = i ∧ q s then 1 else 0) := by
        simp only [Finset.card_filter]
    _ = ∑ s : Fin K, ∑ i : Fin n, (if part s = i ∧ q s then 1 else 0) := Finset.sum_comm
    _ ≤ ∑ s : Fin K, ∑ i : Fin n, (if part s = i then 1 else 0) := by
        apply Finset.sum_le_sum; intro s _; apply Finset.sum_le_sum; intro i _
        split_ifs <;> simp_all
    _ = K := by simp

lemma part2 (hfull : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < F.real (Ioo x y))
    (hπ : IsBiPoolingWith F π n b part) (u : ℝ → ℝ) (c : Fin n → ℝ)
    (hc : IsAlg1Cutoffs F u π b part c) : ∃ πA : Scheme ℝ K, IsAlg1Output F u π b part c πA := by
  classical
  set Bs := (Finset.range (n + 1)).image b with hBs
  set Ps := (Finset.univ.filter (fun i : Fin n => ∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂)).image c
    with hPs
  set Cs := Bs ∪ Ps with hCs
  have hset : (↑Cs : Set ℝ) = alg1CutSet F π b part c := by
    ext y
    simp only [hCs, hBs, hPs, Finset.coe_union, Finset.coe_image, Finset.coe_range,
      Finset.coe_filter, alg1CutSet, Set.mem_union, Set.mem_image, Set.mem_setOf_eq,
      Set.mem_Iio, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, by omega, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, by omega, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
  have h01 : ∀ y ∈ Cs, 0 ≤ y ∧ y ≤ 1 := by
    intro y hy
    simp only [hCs, hBs, hPs, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨j, hj, rfl⟩ | ⟨i, ⟨s₁, s₂, h⟩, rfl⟩
    · exact b_mem hπ (by omega)
    · have := (hc i s₁ s₂ h).1
      have hb := cell_b hπ i
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h0 : (0 : ℝ) ∈ Cs := by
    rw [← hπ.1]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem b (by simp))
  have h1 : (1 : ℝ) ∈ Cs := by
    rw [← hπ.2.1]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem b (by simp))
  set posLen := Finset.univ.filter (fun i : Fin n => b i < b (i + 1)) with hposLen
  set prs := Finset.univ.filter (fun i : Fin n => ∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂)
    with hprs
  have hB : ∀ j, j ≤ n → b j ∈ insert (b 0) (posLen.image (fun i : Fin n => b (i + 1))) := by
    intro j
    induction j with
    | zero => intro _; exact Finset.mem_insert_self _ _
    | succ j ih =>
      intro hj
      by_cases hlt : b j < b (j + 1)
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_image.2 ⟨⟨j, by omega⟩, by simp [hposLen, hlt], rfl⟩
      · have : b (j + 1) = b j := le_antisymm (not_lt.1 hlt) (hπ.2.2.1 j (by omega))
        rw [this]; exact ih (by omega)
  have hBsub : Bs ⊆ insert (b 0) (posLen.image (fun i : Fin n => b (i + 1))) := by
    intro y hy
    simp only [hBs, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    exact hB j (by omega)
  have hper : ∀ i : Fin n, (if b i < b (i + 1) then 1 else 0) +
      (if ∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂ then 1 else 0) ≤
      (Finset.univ.filter (fun s => part s = i ∧ 0 < sigProb F π s)).card := by
    intro i
    by_cases hP : ∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂
    · obtain ⟨s₁, s₂, h⟩ := hP
      have hP' : ∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂ := ⟨s₁, s₂, h⟩
      rw [pair_filter hπ h, Finset.card_pair (pair_ne h), if_pos hP']
      split_ifs <;> omega
    · rw [if_neg hP]
      split_ifs with hl
      · have hb := cell_b hπ i
        have hm := hfull _ _ hb.1 hl hb.2
        rw [cell_mass hπ i] at hm
        have : ∃ s ∈ Finset.univ.filter (fun s => part s = i), 0 < sigProb F π s := by
          by_contra hcon
          push Not at hcon
          have := Finset.sum_nonpos hcon
          linarith
        obtain ⟨s, hs, hps⟩ := this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have : 0 < (Finset.univ.filter (fun s => part s = i ∧ 0 < sigProb F π s)).card :=
          Finset.card_pos.2 ⟨s, by simp [hs, hps]⟩
        omega
      · simp
  have hcount : posLen.card + prs.card ≤ K := by
    rw [hposLen, hprs, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun i _ => hper i).trans (total_pos_card part _)
  have hcard : Cs.card ≤ K + 1 := by
    have e1 : Cs.card ≤ Bs.card + Ps.card := Finset.card_union_le Bs Ps
    have e2 := Finset.card_le_card hBsub
    have e3 := Finset.card_insert_le (b 0) (posLen.image (fun i : Fin n => b (i + 1)))
    have e4 := Finset.card_image_le (s := posLen) (f := fun i : Fin n => b (i + 1))
    have e5 : Ps.card ≤ prs.card := Finset.card_image_le
    omega
  obtain ⟨πA, hA⟩ := part_scheme Cs K hcard h01 h0 h1
  refine ⟨πA, hc, ?_⟩
  rw [← hset]; exact hA

end part2s

section part3s
variable {F : Measure ℝ} [IsProbabilityMeasure F] [NullSingletonClass F]

lemma T_nonneg (hθ : Integrable (fun θ : ℝ => θ) F) {u : ℝ → ℝ}
    (hu0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ u x) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) :
    0 ≤ F.real (Ioo x y) * u (condMean F x y) := by
  rcases (measureReal_nonneg (μ := F) (s := Ioo x y)).lt_or_eq with hp | hp
  · have hb := ioo_bounds hθ hp
    have h1 : x < condMean F x y := by
      unfold condMean; rw [lt_div_iff₀ hp]; linarith [hb.1]
    have h2 : condMean F x y < y := by
      unfold condMean; rw [div_lt_iff₀ hp]; linarith [hb.2]
    exact mul_nonneg hp.le (hu0 _ (by linarith) (by linarith))
  · rw [← hp]; simp

lemma exists_ioo {K : ℕ} {a : ℕ → ℝ} (ha0 : a 0 = 0) (haK : a K = 1) {θ : ℝ}
    (h01 : θ ∈ Icc (0 : ℝ) 1) (hN : ∀ j : ℕ, θ ≠ a j) :
    ∃ j : Fin K, θ ∈ Ioo (a j) (a (j + 1)) := by
  classical
  set j := Nat.findGreatest (fun j => a j ≤ θ) K with hj
  have hj1 : a j ≤ θ := Nat.findGreatest_spec (P := fun j => a j ≤ θ) (Nat.zero_le K)
    (by rw [ha0]; exact h01.1)
  have hjK : j ≤ K := Nat.findGreatest_le K
  have hjlt : j < K := by
    rcases hjK.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h, haK] at hj1; exact hN K (by rw [haK]; linarith [h01.2])
  have hj2 : ¬ a (j + 1) ≤ θ := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) hjlt
  exact ⟨⟨j, hjlt⟩, lt_of_le_of_ne hj1 (hN j).symm, not_le.1 hj2⟩

lemma find_interval {K : ℕ} {a : ℕ → ℝ} (hmono : ∀ i < K, a i ≤ a (i + 1)) {C : Set ℝ}
    (hmemC : ∀ i ≤ K, a i ∈ C) (hcov : ∀ y ∈ C, ∃ i ≤ K, a i = y) {x y : ℝ} (hx : x ∈ C)
    (hy : y ∈ C) (hxy : x < y) (hgap : ∀ z ∈ C, z ∉ Ioo x y) :
    ∃ k : Fin K, a k = x ∧ a (k + 1) = y := by
  classical
  obtain ⟨jx, hjx, rfl⟩ := hcov x hx
  obtain ⟨jy, hjy, rfl⟩ := hcov y hy
  set k := Nat.findGreatest (fun j => a j ≤ a jx) K with hk
  have hkK : k ≤ K := Nat.findGreatest_le K
  have hjxk : jx ≤ k := Nat.le_findGreatest hjx le_rfl
  have hk1 : a k ≤ a jx := Nat.findGreatest_spec (P := fun j => a j ≤ a jx) hjx le_rfl
  have hk2 : a jx ≤ a k := mono_seg hmono hjxk hkK
  have hky : k < jy := by
    by_contra hcon
    have : a jy ≤ a k := mono_seg hmono (by omega) hkK
    linarith
  have hk3 : ¬ a (k + 1) ≤ a jx := Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (by omega)
  have hk4 : a (k + 1) ≤ a jy := mono_seg hmono (by omega) hjy
  refine ⟨⟨k, by omega⟩, le_antisymm hk1 hk2, ?_⟩
  rcases hk4.lt_or_eq with h | h
  · exact absurd ⟨not_le.1 hk3, h⟩ (hgap _ (hmemC (k + 1) (by omega)))
  · exact h

lemma util_partitional (hθ : Integrable (fun θ : ℝ => θ) F)
    (hF01 : ∀ᵐ θ ∂F, θ ∈ Icc (0 : ℝ) 1) (u : ℝ → ℝ) {K : ℕ} {πA : Scheme ℝ K} {a : ℕ → ℝ}
    (ha0 : a 0 = 0) (haK : a K = 1) (hmono : ∀ i < K, a i ≤ a (i + 1))
    (hsig : ∀ i : Fin K, ∀ θ ∈ Ioo (a i) (a (i + 1)), πA.sig i θ = 1) :
    expUtil F u πA =
      ∑ k : Fin K, F.real (Ioo (a k) (a (k + 1))) * u (condMean F (a k) (a (k + 1))) := by
  have hne : ∀ᵐ θ ∂F, ∀ j : ℕ, θ ≠ a j := ae_all_iff.2 fun j => by
    rw [ae_iff]; simpa using (measure_singleton (a j) : F {a j} = 0)
  have hae : ∀ k : Fin K, πA.sig k =ᵐ[F] (Ioo (a k) (a (k + 1))).indicator 1 := by
    intro k
    filter_upwards [hF01, hne] with θ h01 hN
    obtain ⟨j, hj⟩ := exists_ioo (K := K) ha0 haK h01 hN
    by_cases hjk : j = k
    · subst hjk; rw [indicator_of_mem hj, hsig j θ hj]; rfl
    · rw [indicator_of_notMem (ioo_disj hmono hjk hj)]
      have hs := πA.sum_sig θ
      have hle : ∑ t ∈ ({j, k} : Finset (Fin K)), πA.sig t θ ≤ ∑ t, πA.sig t θ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun t _ _ => πA.sig_nonneg t θ)
      rw [Finset.sum_pair hjk, hsig j θ hj] at hle
      exact le_antisymm (by linarith) (πA.sig_nonneg k θ)
  unfold expUtil
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp : sigProb F πA k = F.real (Ioo (a k) (a (k + 1))) := by
    unfold sigProb; rw [integral_congr_ae (hae k), integral_indicator_one measurableSet_Ioo]
  have hm : postMean F πA k = condMean F (a k) (a (k + 1)) := by
    unfold postMean condMean
    rw [hp]
    simp only [smul_eq_mul]
    have : ∫ θ, πA.sig k θ * θ ∂F = ∫ θ in Ioo (a k) (a (k + 1)), θ ∂F := by
      rw [← ind_mul_id measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards [hae k] with θ h
      rw [h]
    rw [this, div_eq_inv_mul]
  rw [hp, hm]

variable {K n : ℕ} {π : Scheme ℝ K} {b : ℕ → ℝ} {part : Fin K → Fin n}

lemma gap_cell (hπ : IsBiPoolingWith F π n b part) {u : ℝ → ℝ} {c : Fin n → ℝ}
    (hc : IsAlg1Cutoffs F u π b part c) {i : Fin n} {z : ℝ}
    (hz : z ∈ alg1CutSet F π b part c) (hzi : z ∈ Ioo (b i) (b (i + 1))) :
    (∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂) ∧ z = c i := by
  have hmono := hπ.2.2.1
  rcases hz with ⟨j, hj, rfl⟩ | ⟨j, hP, rfl⟩
  · exfalso
    by_cases hji : j ≤ i
    · have : b j ≤ b i := mono_seg hmono hji (by omega)
      linarith [hzi.1]
    · have : b (i + 1) ≤ b j := mono_seg hmono (by omega) hj
      linarith [hzi.2]
  · by_cases hji : j = i
    · subst hji; exact ⟨hP, rfl⟩
    · exfalso
      obtain ⟨s₁, s₂, h⟩ := hP
      exact cell_disj hπ hji hzi (Ioo_subset_Icc_self (hc j s₁ s₂ h).1)

lemma cell_bound (hθ : Integrable (fun θ : ℝ => θ) F)
    (hfull : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < F.real (Ioo x y))
    {u : ℝ → ℝ} (hu0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ u x)
    (hπ : IsBiPoolingWith F π n b part) {c : Fin n → ℝ} (hc : IsAlg1Cutoffs F u π b part c)
    (i : Fin n) :
    ∃ x y : ℝ, b i ≤ x ∧ y ≤ b (i + 1) ∧ x ∈ alg1CutSet F π b part c ∧
      y ∈ alg1CutSet F π b part c ∧ (∀ z ∈ alg1CutSet F π b part c, z ∉ Ioo x y) ∧
      ∑ s ∈ Finset.univ.filter (fun s => part s = i), sigProb F π s * u (postMean F π s) ≤
        2 * (F.real (Ioo x y) * u (condMean F x y)) := by
  have hb := cell_b hπ i
  have hbi : b i ∈ alg1CutSet F π b part c := Set.mem_union_left _ ⟨i, i.2.le, rfl⟩
  have hbi1 : b (i + 1) ∈ alg1CutSet F π b part c :=
    Set.mem_union_left _ ⟨i + 1, Nat.succ_le_of_lt i.2, rfl⟩
  by_cases hP : ∃ s₁ s₂, IsTwoSignalPair F π part i s₁ s₂
  · have hci_mem : c i ∈ alg1CutSet F π b part c := Set.mem_union_right _ ⟨i, hP, rfl⟩
    obtain ⟨s₁, s₂, h⟩ := hP
    obtain ⟨hci, hL, hR⟩ := hc i s₁ s₂ h
    obtain ⟨_, _, l1, l2⟩ := pair_facts hθ hπ h
    have hlt := h.2.2.2.2
    have hsum := pair_sum hπ h (fun s => sigProb F π s * u (postMean F π s))
      (fun s hs => by simp [hs])
    have hu1 : 0 ≤ u (postMean F π s₁) := hu0 _ (by linarith) (by linarith)
    have hu2 : 0 ≤ u (postMean F π s₂) := hu0 _ (by linarith) (by linarith)
    by_cases hcmp : sigProb F π s₂ * u (postMean F π s₂) ≤ sigProb F π s₁ * u (postMean F π s₁)
    · refine ⟨b i, c i, le_rfl, hci.2.le, hbi, hci_mem, ?_, ?_⟩
      · intro z hz hzI
        obtain ⟨_, rfl⟩ := gap_cell hπ hc hz ⟨hzI.1, hzI.2.trans hci.2⟩
        exact lt_irrefl _ hzI.2
      · have hcm := hL hcmp
        have hpos := hfull (b i) (c i) hb.1 hci.1 (hci.2.le.trans hb.2)
        have hA : ∫ θ in Ioo (b i) (c i), θ ∂F = postMean F π s₁ * F.real (Ioo (b i) (c i)) := by
          unfold condMean at hcm; rw [div_eq_iff hpos.ne'] at hcm; exact hcm
        have hμc : postMean F π s₁ < c i := by
          have := (ioo_bounds hθ hpos).2; rw [hA] at this
          exact lt_of_mul_lt_mul_right this hpos.le
        have hsupp := hπ.2.2.2.1 s₁
        rw [h.1] at hsupp
        have hpiece := left_piece hθ (π.measurable_sig s₁) (π.sig_nonneg s₁) (sig_le_one π s₁)
          hsupp (by rw [moment_eq hθ π s₁, mul_comm]; rfl) hA hμc
        change sigProb F π s₁ ≤ _ at hpiece
        have := mul_le_mul_of_nonneg_right hpiece hu1
        rw [hsum, hcm]; linarith
    · push Not at hcmp
      refine ⟨c i, b (i + 1), hci.1.le, le_rfl, hci_mem, hbi1, ?_, ?_⟩
      · intro z hz hzI
        obtain ⟨_, rfl⟩ := gap_cell hπ hc hz ⟨hci.1.trans hzI.1, hzI.2⟩
        exact lt_irrefl _ hzI.1
      · have hcm := hR hcmp
        have hpos := hfull (c i) (b (i + 1)) (hb.1.trans hci.1.le) hci.2 hb.2
        have hA : ∫ θ in Ioo (c i) (b (i + 1)), θ ∂F =
            postMean F π s₂ * F.real (Ioo (c i) (b (i + 1))) := by
          unfold condMean at hcm; rw [div_eq_iff hpos.ne'] at hcm; exact hcm
        have hμc : c i < postMean F π s₂ := by
          have := (ioo_bounds hθ hpos).1; rw [hA] at this
          exact lt_of_mul_lt_mul_right this hpos.le
        have hsupp := hπ.2.2.2.1 s₂
        rw [h.2.1] at hsupp
        have hpiece := right_piece hθ (π.measurable_sig s₂) (π.sig_nonneg s₂) (sig_le_one π s₂)
          hsupp (by rw [moment_eq hθ π s₂, mul_comm]; rfl) hA hμc
        change sigProb F π s₂ ≤ _ at hpiece
        have := mul_le_mul_of_nonneg_right hpiece hu2
        rw [hsum, hcm]; linarith
  · refine ⟨b i, b (i + 1), le_rfl, le_rfl, hbi, hbi1, ?_, ?_⟩
    · intro z hz hzI
      exact hP (gap_cell hπ hc hz hzI).1
    · have hT := T_nonneg hθ hu0 (x := b i) (y := b (i + 1)) hb.1 hb.2
      suffices hs : ∑ s ∈ Finset.univ.filter (fun s => part s = i),
          sigProb F π s * u (postMean F π s) ≤ F.real (Ioo (b i) (b (i + 1))) *
            u (condMean F (b i) (b (i + 1))) by linarith
      by_cases hex : ∃ s₀, part s₀ = i ∧ 0 < sigProb F π s₀
      · obtain ⟨s₀, hs₀, hp₀⟩ := hex
        have hsame : ∀ s, part s = i → 0 < sigProb F π s → postMean F π s = postMean F π s₀ := by
          intro s hs hp
          rcases lt_trichotomy (postMean F π s) (postMean F π s₀) with hl | he | hg
          · exact (hP ⟨s, s₀, hs, hs₀, hp, hp₀, hl⟩).elim
          · exact he
          · exact (hP ⟨s₀, s, hs₀, hs, hp₀, hp, hg⟩).elim
        have hterm : ∀ s ∈ Finset.univ.filter (fun s => part s = i),
            sigProb F π s * u (postMean F π s) = sigProb F π s * u (postMean F π s₀) := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rcases (sigProb_nonneg (F := F) π s).lt_or_eq with hp | hp
          · rw [hsame s hs hp]
          · rw [← hp]; simp
        have hterm2 : ∀ s ∈ Finset.univ.filter (fun s => part s = i),
            sigProb F π s * postMean F π s = sigProb F π s * postMean F π s₀ := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rcases (sigProb_nonneg (F := F) π s).lt_or_eq with hp | hp
          · rw [hsame s hs hp]
          · rw [← hp]; simp
        have hmass := cell_mass hπ i
        have hmom := cell_moment hθ hπ i
        rw [Finset.sum_congr rfl hterm2, ← Finset.sum_mul, ← hmass] at hmom
        have hpos : 0 < F.real (Ioo (b i) (b (i + 1))) := by
          rw [hmass]
          have : sigProb F π s₀ ≤ ∑ s ∈ Finset.univ.filter (fun s => part s = i), sigProb F π s :=
            Finset.single_le_sum (fun s _ => sigProb_nonneg π s) (by simp [hs₀])
          linarith
        have hcm : condMean F (b i) (b (i + 1)) = postMean F π s₀ := by
          unfold condMean; rw [hmom, mul_div_cancel_left₀ _ hpos.ne']
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← hmass, hcm]
      · push Not at hex
        rw [Finset.sum_eq_zero]
        · exact hT
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have : sigProb F π s = 0 := le_antisymm (hex s hs) (sigProb_nonneg π s)
          simp [this]

lemma part3 (hθ : Integrable (fun θ : ℝ => θ) F)
    (hfull : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < F.real (Ioo x y))
    (hF01 : ∀ᵐ θ ∂F, θ ∈ Icc (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ u x)
    (hπ : IsBiPoolingWith F π n b part) (c : Fin n → ℝ) (πA : Scheme ℝ K)
    (hout : IsAlg1Output F u π b part c πA) :
    IsIntervalPartitional K πA ∧ expUtil F u π ≤ 2 * expUtil F u πA := by
  classical
  obtain ⟨hc, a, ha0, haK, hmono, hmemC, hcov, hsig⟩ := hout
  refine ⟨⟨a, ha0, haK, hmono, hsig⟩, ?_⟩
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; have := πA.sum_sig 0; simp at this
    · exact h
  rw [util_partitional hθ hF01 u ha0 haK hmono hsig]
  choose L R hbL hRb hLC hRC hgap hbd using cell_bound hθ hfull hu0 hπ hc
  have key : ∀ i : Fin n, ∃ k : Fin K, L i < R i → a k = L i ∧ a (k + 1) = R i := by
    intro i
    by_cases hlt : L i < R i
    · obtain ⟨k, hk⟩ := find_interval hmono hmemC hcov (hLC i) (hRC i) hlt (hgap i)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨⟨0, hK⟩, fun h => absurd h hlt⟩
  choose f hf using key
  set S := Finset.univ.filter (fun i : Fin n => L i < R i) with hS
  have step1 : expUtil F u π ≤
      2 * ∑ i : Fin n, F.real (Ioo (L i) (R i)) * u (condMean F (L i) (R i)) := by
    unfold expUtil
    rw [← Finset.sum_fiberwise Finset.univ part (fun s => sigProb F π s * u (postMean F π s)),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hbd i
  have step2 : ∑ i : Fin n, F.real (Ioo (L i) (R i)) * u (condMean F (L i) (R i)) =
      ∑ i ∈ S, F.real (Ioo (L i) (R i)) * u (condMean F (L i) (R i)) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Ioo_eq_empty hi]; simp
  have hinj : Set.InjOn f S := by
    intro i hi i' hi' hii'
    simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
    obtain ⟨e1, e2⟩ := hf i hi
    obtain ⟨e1', e2'⟩ := hf i' hi'
    rw [hii'] at e1 e2
    by_contra hne
    have hm : (L i + R i) / 2 ∈ Ioo (b i) (b (i + 1)) :=
      ⟨by linarith [hbL i], by linarith [hRb i]⟩
    have hm' : (L i + R i) / 2 ∈ Icc (b i') (b (i' + 1)) := by
      have : L i = L i' := e1.symm.trans e1'
      have : R i = R i' := e2.symm.trans e2'
      constructor <;> linarith [hbL i', hRb i']
    exact cell_disj hπ (Ne.symm hne) hm hm'
  have step3 : ∑ i ∈ S, F.real (Ioo (L i) (R i)) * u (condMean F (L i) (R i)) =
      ∑ k ∈ S.image f, F.real (Ioo (a k) (a (k + 1))) * u (condMean F (a k) (a (k + 1))) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨e1, e2⟩ := hf i hi
    rw [e1, e2]
  have step4 : ∑ k ∈ S.image f, F.real (Ioo (a k) (a (k + 1))) * u (condMean F (a k) (a (k + 1)))
      ≤ ∑ k : Fin K, F.real (Ioo (a k) (a (k + 1))) * u (condMean F (a k) (a (k + 1))) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro k _ _
    apply T_nonneg hθ hu0
    · rw [← ha0]; exact mono_seg hmono (Nat.zero_le _) k.2.le
    · rw [← haK]; exact mono_seg hmono (Nat.succ_le_of_lt k.2) le_rfl
  linarith

end part3s

end A1

open ExplainInfoDesign

theorem solution (F : Measure ℝ) (hF : IsContinuousPrior stateInterval F) (u : ℝ → ℝ)
    (hu : IsUtility stateInterval u) (K n : ℕ) (π : Scheme ℝ K) (b : ℕ → ℝ)
    (part : Fin K → Fin n) (hπ : IsBiPoolingWith F π n b part) :
    (∃ c : Fin n → ℝ, IsAlg1Cutoffs F u π b part c) ∧
    (∀ c : Fin n → ℝ, IsAlg1Cutoffs F u π b part c →
      ∃ πA : Scheme ℝ K, IsAlg1Output F u π b part c πA) ∧
    ∀ (c : Fin n → ℝ) (πA : Scheme ℝ K), IsAlg1Output F u π b part c πA →
      IsIntervalPartitional K πA ∧ expUtil F u π ≤ 2 * expUtil F u πA := by
  haveI : IsProbabilityMeasure F := hF.1.isProbability
  haveI : NullSingletonClass F := ⟨fun x => hF.2.1 Real.volume_singleton⟩
  have hF01 : ∀ᵐ θ ∂F, θ ∈ Icc (0 : ℝ) 1 := by
    have h : F (Icc (0 : ℝ) 1)ᶜ = 0 := hF.1.null_compl
    rw [ae_iff]; exact h
  have hθ : Integrable (fun θ : ℝ => θ) F :=
    Integrable.of_bound measurable_id.aestronglyMeasurable 1 (by
      filter_upwards [hF01] with θ h
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
  have hfull : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 < F.real (Ioo x y) := by
    intro x y hx hxy hy
    have := hF.2.2 (Ioo x y) isOpen_Ioo
      ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [measureReal_def]; exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
  have hu0 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ u x :=
    fun x h0 h1 => (hu.mem_Icc x (show x ∈ Icc (0 : ℝ) 1 from ⟨h0, h1⟩)).1
  exact ⟨A1.part1 hθ hfull hπ u, fun c hc => A1.part2 hfull hπ u c hc,
    fun c πA h => A1.part3 hθ hfull hF01 hu0 hπ c πA h⟩
