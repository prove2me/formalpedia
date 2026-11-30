-- Prove2me | solution 1 for MatchingGFT.TightE.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:12:40.721798+00:00
-- url     : https://prove2.me/submissions/403660c1-d1bc-4d3a-8288-2086f96a7ba1

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_c3.hex_7b.Def_MatchingGFT_TightE_Quantile
import Definitions.hex_39.hex_93.Def_MatchingGFT_TightE_Mechanism
import Definitions.hex_37.hex_2d.Def_MatchingGFT_TightE_Regularity
import Definitions.hex_9e.hex_e9.Def_MatchingGFT_TightE_CappedExp
import Theorems.hex_31.hex_4d.Thm_MatchingGFT_TightE_lemma_4_2
import Theorems.hex_50.hex_e0.Thm_MatchingGFT_TightE_section_4_2_display

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Hull
noncomputable def curve (Q : ℝ → ℝ) (x : ℝ) : ℝ := if x = 0 then 0 else x * Q x
noncomputable def hull (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Ico 0 1) g ∧ (∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ g z) ∧ y = g x}
noncomputable def slope (Q : ℝ → ℝ) (ρ : ℝ) : ℝ := derivWithin (hull Q) (Iio ρ) ρ
noncomputable def vfun (Q : ℝ → ℝ) (v : ℝ) : EReal :=
  sSup ((fun ρ : ℝ => ((slope Q ρ : ℝ) : EReal)) '' {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ Q ρ ≤ v})
structure Std (Q : ℝ → ℝ) : Prop where
  anti : AntitoneOn Q (Ioo 0 1)
  lc : ∀ ρ ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt Q (Iio ρ) ρ
  int : IntegrableOn Q (Ioo 0 1)
variable {Q : ℝ → ℝ}
namespace AuxH
theorem curve_small (hQ : Std Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo 0 δ, z * Q z ≤ ε := by
  have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hint : IntegrableOn (fun t => |Q t|) (uIcc 0 (1 / 2)) := by
    rw [uIcc_of_le (by norm_num), integrableOn_Icc_iff_integrableOn_Ioc]
    exact (hQ.int.mono_set hsub).abs
  have hc := intervalIntegral.continuousOn_primitive_interval hint
  have h0 : (0 : ℝ) ∈ uIcc 0 (1 / 2) := left_mem_uIcc
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (hc 0 h0) ε hε
  refine ⟨min δ0 (1 / 2), ⟨lt_min hδ0 (by norm_num), by
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
  intro z hz
  have hz1 : z < 1 / 2 := lt_of_lt_of_le hz.2 (min_le_right _ _)
  have hzδ : z < δ0 := lt_of_lt_of_le hz.2 (min_le_left _ _)
  by_cases hQz : Q z ≤ 0
  · nlinarith [hz.1]
  push Not at hQz
  have hzI : z ∈ uIcc (0 : ℝ) (1 / 2) := by
    rw [uIcc_of_le (by norm_num)]; exact ⟨hz.1.le, hz1.le⟩
  have hF := hδ hzI (by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hzδ)
  simp only [intervalIntegral.integral_same, Real.dist_eq, sub_zero] at hF
  have hIoc : IntegrableOn (fun t => |Q t|) (Ioc 0 z) :=
    (hQ.int.mono_set (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)).abs
  have hmono : ∫ _ in Ioc 0 z, Q z ≤ ∫ t in Ioc 0 z, |Q t| := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) hIoc measurableSet_Ioc
    intro t ht
    have : Q z ≤ Q t := hQ.anti ⟨ht.1, by linarith [ht.2]⟩ ⟨hz.1, by linarith⟩ ht.2
    exact this.trans (le_abs_self _)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hz.1.le, sub_zero, smul_eq_mul] at hmono
  rw [intervalIntegral.integral_of_le hz.1.le] at hF
  have := le_abs_self (∫ t in Ioc 0 z, |Q t|)
  linarith
theorem affine_major (hQ : Std Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ ε + K * z := by
  obtain ⟨δ, hδ, hsmall⟩ := curve_small hQ hε
  refine ⟨max (Q δ) 0, le_max_right _ _, ?_⟩
  intro z hz
  unfold curve
  split_ifs with h0
  · nlinarith [le_max_right (Q δ) 0, hz.1]
  have hzpos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm h0)
  rcases lt_or_ge z δ with hzδ | hzδ
  · have := hsmall z ⟨hzpos, hzδ⟩
    nlinarith [le_max_right (Q δ) 0]
  · have hQ' : Q z ≤ Q δ := hQ.anti hδ ⟨hzpos, hz.2⟩ hzδ
    have : z * Q z ≤ z * max (Q δ) 0 :=
      mul_le_mul_of_nonneg_left (hQ'.trans (le_max_left _ _)) hzpos.le
    linarith
theorem affine_concave (a K : ℝ) : ConcaveOn ℝ (Ico (0 : ℝ) 1) (fun z => a + K * z) := by
  refine ⟨convex_Ico 0 1, fun x _ y _ p q _ _ hpq => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  linear_combination a * hpq
theorem set_nonempty (hQ : Std Q) (x : ℝ) :
    {y : ℝ | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Ico 0 1) g ∧ (∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ g z) ∧
      y = g x}.Nonempty := by
  obtain ⟨K, -, hK⟩ := affine_major hQ one_pos
  exact ⟨1 + K * x, fun z => 1 + K * z, affine_concave 1 K, hK, rfl⟩
theorem set_bdd (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    BddBelow {y : ℝ | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Ico 0 1) g ∧
      (∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ g z) ∧ y = g x} := by
  refine ⟨curve Q x, ?_⟩
  rintro y ⟨g, -, hg, rfl⟩
  exact hg x hx
theorem hull_le' (hQ : Std Q) {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ico 0 1) g)
    (hgQ : ∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ g z) : ∀ x ∈ Ico (0 : ℝ) 1, hull Q x ≤ g x :=
  fun x hx => csInf_le (set_bdd x hx) ⟨g, hg, hgQ, rfl⟩
theorem curve_le_hull' (hQ : Std Q) : ∀ x ∈ Ico (0 : ℝ) 1, curve Q x ≤ hull Q x := by
  intro x hx
  refine le_csInf (set_nonempty hQ x) ?_
  rintro y ⟨g, -, hg, rfl⟩
  exact hg x hx
theorem hull_concave' (hQ : Std Q) : ConcaveOn ℝ (Ico 0 1) (hull Q) := by
  refine ⟨convex_Ico 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Ico (0 : ℝ) 1 := convex_Ico 0 1 hx hy ha hb hab
  refine le_csInf (set_nonempty hQ _) ?_
  rintro w ⟨g, hg, hgQ, rfl⟩
  have h1 := hull_le' hQ hg hgQ x hx
  have h2 := hull_le' hQ hg hgQ y hy
  have h3 := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h3 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
theorem hull_zero' (hQ : Std Q) : hull Q 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨K, -, hK⟩ := affine_major hQ hε
    have := hull_le' hQ (affine_concave ε K) hK 0 h0
    simpa using this
  · have := curve_le_hull' hQ 0 h0
    simpa [curve] using this
theorem hull_contAt0 (hQ : Std Q) : ContinuousWithinAt (hull Q) (Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := affine_major hQ (half_pos hε)
  set q := |Q (1 / 2)|
  refine ⟨min (1 / 2) (ε / (2 * (K + q + 1))), lt_min (by norm_num) (by positivity), ?_⟩
  intro z hz hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hz] at hdist
  have hz1 : z < 1 / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hz2 : z < ε / (2 * (K + q + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hzI : z ∈ Ico (0 : ℝ) 1 := ⟨hz, by linarith⟩
  rw [Real.dist_eq, hull_zero' hQ, sub_zero]
  have hup := hull_le' hQ (affine_concave (ε / 2) K) hK z hzI
  have hlow := curve_le_hull' hQ z hzI
  have hzK : z * (K + q + 1) < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hz2; nlinarith
  have hq0 : 0 ≤ q := abs_nonneg _
  have hlow' : -(z * q) ≤ curve Q z := by
    unfold curve
    split_ifs with h0
    · simp [h0]
    have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm h0)
    have : Q (1 / 2) ≤ Q z := hQ.anti ⟨hzpos, by linarith⟩ ⟨by norm_num, by norm_num⟩ hz1.le
    have : -q ≤ Q z := le_trans (neg_abs_le _) this
    nlinarith
  rw [abs_lt]; constructor <;> nlinarith
theorem hull_cont (hQ : Std Q) : ContinuousOn (hull Q) (Ico 0 1) :=
  (hull_concave' hQ).continuousOn_Ico (hull_contAt0 hQ)
theorem mem_int {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : ρ ∈ interior (Ico (0 : ℝ) 1) := by
  rw [interior_Ico]; exact hρ
theorem diffL (hQ : Std Q) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    DifferentiableWithinAt ℝ (hull Q) (Iio ρ) ρ := by
  have := ((hull_concave' hQ).neg.differentiableWithinAt_Iio_of_mem_interior (mem_int hρ)).neg
  simpa using this
theorem diffR (hQ : Std Q) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    DifferentiableWithinAt ℝ (hull Q) (Ioi ρ) ρ := by
  have := ((hull_concave' hQ).neg.differentiableWithinAt_Ioi_of_mem_interior (mem_int hρ)).neg
  simpa using this
theorem slopeL_le (hQ : Std Q) {y ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (hyρ : y < ρ) : slope Q ρ * (ρ - y) ≤ hull Q ρ - hull Q y := by
  have h := (hull_concave' hQ).leftDeriv_le_slope hy ⟨hρ.1.le, hρ.2⟩ hyρ (diffL hQ hρ)
  rw [slope_def_field, le_div_iff₀ (by linarith)] at h
  exact h
theorem rightD_ge (hQ : Std Q) {y ρ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hyρ : y < ρ) : hull Q ρ - hull Q y ≤ derivWithin (hull Q) (Ioi y) y * (ρ - y) := by
  have h := (hull_concave' hQ).slope_le_rightDeriv ⟨hy.1.le, hy.2⟩ hρ hyρ (diffR hQ hy)
  rw [slope_def_field, div_le_iff₀ (by linarith)] at h
  exact h
theorem R_le_L (hQ : Std Q) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    derivWithin (hull Q) (Ioi ρ) ρ ≤ slope Q ρ := by
  have h := (hull_concave' hQ).neg.leftDeriv_le_rightDeriv_of_mem_interior (mem_int hρ)
  have e1 : derivWithin (-hull Q) (Iio ρ) ρ = -derivWithin (hull Q) (Iio ρ) ρ := derivWithin.neg
  have e2 : derivWithin (-hull Q) (Ioi ρ) ρ = -derivWithin (hull Q) (Ioi ρ) ρ := derivWithin.neg
  rw [e1, e2] at h
  unfold slope; linarith
theorem slope_anti' (hQ : Std Q) : AntitoneOn (slope Q) (Ioo 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have h1 := slopeL_le hQ hy ⟨hx.1.le, hx.2⟩ hlt
  have h2 := rightD_ge hQ hx ⟨hy.1.le, hy.2⟩ hlt
  have h3 := R_le_L hQ hx
  have hpos : 0 < y - x := by linarith
  have : slope Q y ≤ derivWithin (hull Q) (Ioi x) x := le_of_mul_le_mul_right (h1.trans h2) hpos
  linarith
theorem slope_le' (hQ : Std Q) : ∀ ρ ∈ Ioo (0 : ℝ) 1, slope Q ρ ≤ Q ρ := by
  intro ρ hρ
  have hρI : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2⟩
  have hc := curve_le_hull' hQ ρ hρI
  have hcρ : curve Q ρ = ρ * Q ρ := by simp [curve, hρ.1.ne']
  rw [hcρ] at hc
  rcases eq_or_lt_of_le hc with hcont | hnc
  · 
    obtain ⟨s, hsdef⟩ : ∃ s, s = ρ / 2 := ⟨_, rfl⟩
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨by rw [hsdef]; linarith [hρ.1], by rw [hsdef]; linarith [hρ.2]⟩
    have hsρ : s < ρ := by rw [hsdef]; linarith [hρ.1]
    have h1 := slopeL_le hQ hρ ⟨hs.1.le, hs.2⟩ hsρ
    have h2 := curve_le_hull' hQ s ⟨hs.1.le, hs.2⟩
    have hcs : curve Q s = s * Q s := by simp [curve, hs.1.ne']
    rw [hcs] at h2
    have h3 : Q ρ ≤ Q s := hQ.anti hs hρ hsρ.le
    have : slope Q ρ * (ρ - s) ≤ Q ρ * (ρ - s) := by nlinarith [hs.1]
    exact le_of_mul_le_mul_right this (by linarith)
  · by_contra hlt
    push Not at hlt
    set L := slope Q ρ
    set δ := hull Q ρ - ρ * Q ρ with hδdef
    have hδ : 0 < δ := by linarith
    set m := (Q ρ + L) / 2
    set c := L - m
    have hc0 : 0 < c := by simp only [c, m]; linarith
    have hmQ : Q ρ ≤ m := by simp only [m]; linarith
    have hlc : ContinuousWithinAt (fun y => y * Q y) (Iio ρ) ρ :=
      continuousWithinAt_id.mul (hQ.lc ρ hρ)
    obtain ⟨δ1, hδ1, hcl⟩ := Metric.continuousWithinAt_iff.1 hlc (δ / 2) (half_pos hδ)
    set w := min (min δ1 ρ / 2) (δ / (2 * (c + |m|)))
    have hw0 : 0 < w := lt_min (by have := lt_min hδ1 hρ.1; linarith) (by positivity)
    have hw1 : w < δ1 := lt_of_le_of_lt (min_le_left _ _)
      (by have := min_le_left δ1 ρ; have := lt_min hδ1 hρ.1; linarith)
    have hw2 : w < ρ := lt_of_le_of_lt (min_le_left _ _)
      (by have := min_le_right δ1 ρ; have := lt_min hδ1 hρ.1; linarith)
    have hw3 : w * (c + |m|) ≤ δ / 2 := by
      have := min_le_right (min δ1 ρ / 2) (δ / (2 * (c + |m|)))
      have hpos : 0 < c + |m| := by positivity
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    set η := c * w
    have hm_abs : 0 ≤ |m| := abs_nonneg _
    let ℓ : ℝ → ℝ := fun y => hull Q ρ - η + m * (y - ρ)
    have hℓ : ∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ ℓ z := by
      intro y hy
      rcases le_or_gt ρ y with hρy | hyρ
      · have hypos : 0 < y := lt_of_lt_of_le hρ.1 hρy
        have hcy : curve Q y = y * Q y := by simp [curve, hypos.ne']
        rw [hcy]
        have hQy : Q y ≤ Q ρ := hQ.anti hρ ⟨hypos, hy.2⟩ hρy
        have : y * Q y ≤ y * Q ρ := mul_le_mul_of_nonneg_left hQy hypos.le
        have : Q ρ * (y - ρ) ≤ m * (y - ρ) := mul_le_mul_of_nonneg_right hmQ (by linarith)
        simp only [ℓ]
        nlinarith
      rcases le_or_gt y (ρ - w) with hyw | hyw
      · have h1 := slopeL_le hQ hρ hy hyρ
        have h2 := curve_le_hull' hQ y hy
        simp only [ℓ]
        nlinarith
      · have hypos : 0 < y := by linarith
        have hcy : curve Q y = y * Q y := by simp [curve, hypos.ne']
        rw [hcy]
        have hd : dist y ρ < δ1 := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
        have h1 := hcl hyρ hd
        rw [Real.dist_eq] at h1
        have h1' := (abs_lt.1 h1).2
        have hmy : m * (y - ρ) ≥ -(|m| * w) := by
          have : |m * (y - ρ)| ≤ |m| * w := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (by rw [abs_of_neg (by linarith)]; linarith) hm_abs
          linarith [neg_abs_le (m * (y - ρ))]
        simp only [ℓ, η]
        nlinarith
    have hℓc : ConcaveOn ℝ (Ico (0 : ℝ) 1) ℓ := by
      have := affine_concave (hull Q ρ - η - m * ρ) m
      refine this.congr ?_
      intro z _; simp only [ℓ]; ring
    have hg := (hull_concave' hQ).inf hℓc
    have hgQ : ∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ (hull Q ⊓ ℓ) z := fun z hz =>
      le_inf (curve_le_hull' hQ z hz) (hℓ z hz)
    have := hull_le' hQ hg hgQ ρ hρI
    have h2 : (hull Q ⊓ ℓ) ρ ≤ ℓ ρ := inf_le_right
    simp only [ℓ, sub_self, mul_zero, add_zero] at h2
    have : 0 < η := mul_pos hc0 hw0
    linarith
theorem hasR (hQ : Std Q) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (hull Q) (derivWithin (hull Q) (Ioi y) y) (Ioi y) y :=
  (diffR hQ hy).hasDerivWithinAt
theorem countable_LR (hQ : Std Q) :
    {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ derivWithin (hull Q) (Ioi y) y < slope Q y}.Countable := by
  set E := {y : ℝ | y ∈ Ioo (0 : ℝ) 1 ∧ derivWithin (hull Q) (Ioi y) y < slope Q y}
  have hq : ∀ y ∈ E, ∃ q : ℚ, derivWithin (hull Q) (Ioi y) y < q ∧ (q : ℝ) < slope Q y :=
    fun y hy => exists_rat_btwn hy.2
  choose! f hf using hq
  refine (Set.mapsTo_univ f E).countable_of_injOn ?_ Set.countable_univ
  intro y hy z hz hyz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · 
    have h1 := slopeL_le hQ hz.1 ⟨hy.1.1.le, hy.1.2⟩ hlt
    have h2 := rightD_ge hQ hy.1 ⟨hz.1.1.le, hz.1.2⟩ hlt
    have : slope Q z ≤ derivWithin (hull Q) (Ioi y) y :=
      le_of_mul_le_mul_right (h1.trans h2) (by linarith)
    have := (hf y hy).1; have := (hf z hz).2
    rw [hyz] at *; linarith
  · have h1 := slopeL_le hQ hy.1 ⟨hz.1.1.le, hz.1.2⟩ hlt
    have h2 := rightD_ge hQ hz.1 ⟨hy.1.1.le, hy.1.2⟩ hlt
    have : slope Q y ≤ derivWithin (hull Q) (Ioi z) z :=
      le_of_mul_le_mul_right (h1.trans h2) (by linarith)
    have := (hf z hz).1; have := (hf y hy).2
    rw [hyz] at *; linarith
theorem hull_eq_integral' (hQ : Std Q) : ∀ x ∈ Ico (0 : ℝ) 1,
    IntegrableOn (slope Q) (Ioc 0 x) ∧ hull Q x = ∫ ρ in (0 : ℝ)..x, slope Q ρ := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | hxpos
  · subst h0; simp [hull_zero' hQ]
  set R : ℝ → ℝ := fun y => derivWithin (hull Q) (Ioi y) y
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
  have hcont : ContinuousOn (hull Q) (Icc 0 x) :=
    (hull_cont hQ).mono (fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hx.2⟩)
  have hsub : ∀ y ∈ Ioo 0 x, y ∈ Ioo (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
  have hRge : ∀ y ∈ Ioo 0 x, R x ≤ R y := by
    intro y hy
    have h1 := slopeL_le hQ hxI ⟨hy.1.le, (hsub y hy).2⟩ hy.2
    have h2 := rightD_ge hQ (hsub y hy) ⟨hxpos.le, hx.2⟩ hy.2
    have h3 := R_le_L hQ hxI
    have : slope Q x ≤ R y := le_of_mul_le_mul_right (h1.trans h2) (by linarith [hy.2])
    simp only [R] at *; linarith
  have hRint : IntegrableOn R (Ioc 0 x) := by
    have hg : IntegrableOn (fun y => R y - R x) (Ioc 0 x) := by
      apply intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun y => hull Q y - R x * y)
      · exact hcont.sub (continuousOn_const.mul continuousOn_id)
      · intro y hy
        have h2 : HasDerivWithinAt (fun y => R x * y) (R x) (Ioi y) y := by
          simpa using ((hasDerivWithinAt_id y (Ioi y)).const_mul (R x))
        exact (hasR hQ (hsub y hy)).sub h2
      · intro y hy; linarith [hRge y hy]
    have := hg.add (integrableOn_const (s := Ioc 0 x) (C := R x) (by simp))
    refine this.congr_fun (fun y _ => ?_) measurableSet_Ioc
    simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxpos.le hcont
    (fun y hy => hasR hQ (hsub y hy))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxpos.le).2 hRint)
  rw [hull_zero' hQ, sub_zero] at hftc
  have hae : ∀ᵐ y ∂volume, y ∈ Ioc 0 x → slope Q y = R y := by
    have hnull := (countable_LR hQ).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hyI
    have hyI' : y ∈ Ioo (0 : ℝ) 1 := ⟨hyI.1, lt_of_le_of_lt hyI.2 hx.2⟩
    have := R_le_L hQ hyI'
    by_contra hne
    exact hy ⟨hyI', lt_of_le_of_ne this (fun h => hne h.symm)⟩
  have hae' : slope Q =ᵐ[volume.restrict (Ioc 0 x)] R := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]; exact hae
  refine ⟨hRint.congr_fun_ae hae'.symm, ?_⟩
  rw [← hftc, intervalIntegral.integral_of_le hxpos.le, intervalIntegral.integral_of_le hxpos.le]
  exact (integral_congr_ae hae').symm
end AuxH
theorem hull_concave (hQ : Std Q) : ConcaveOn ℝ (Ico 0 1) (hull Q) := AuxH.hull_concave' hQ
theorem curve_le_hull (hQ : Std Q) : ∀ x ∈ Ico (0 : ℝ) 1, curve Q x ≤ hull Q x :=
  AuxH.curve_le_hull' hQ
theorem hull_le (hQ : Std Q) {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ico 0 1) g)
    (hgQ : ∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ g z) : ∀ x ∈ Ico (0 : ℝ) 1, hull Q x ≤ g x :=
  AuxH.hull_le' hQ hg hgQ
theorem hull_zero (hQ : Std Q) : hull Q 0 = 0 := AuxH.hull_zero' hQ
theorem slope_anti (hQ : Std Q) : AntitoneOn (slope Q) (Ioo 0 1) := AuxH.slope_anti' hQ
theorem slope_le (hQ : Std Q) : ∀ ρ ∈ Ioo (0 : ℝ) 1, slope Q ρ ≤ Q ρ := AuxH.slope_le' hQ
theorem hull_eq_integral (hQ : Std Q) : ∀ x ∈ Ico (0 : ℝ) 1,
    IntegrableOn (slope Q) (Ioc 0 x) ∧ hull Q x = ∫ ρ in (0 : ℝ)..x, slope Q ρ :=
  AuxH.hull_eq_integral' hQ
theorem vfun_mono (Q : ℝ → ℝ) : Monotone (vfun Q) := by
  intro a b hab
  exact sSup_le_sSup (image_mono fun ρ hρ => ⟨hρ.1, hρ.2.trans hab⟩)
theorem vfun_le (hQ : Std Q) (v : ℝ) : vfun Q v ≤ (v : EReal) := by
  refine sSup_le ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact EReal.coe_le_coe_iff.2 ((AuxH.slope_le' hQ ρ hρ.1).trans hρ.2)
theorem slope_le_vfun (hQ : Std Q) : ∀ ρ ∈ Ioo (0 : ℝ) 1, ((slope Q ρ : ℝ) : EReal) ≤ vfun Q (Q ρ) := by
  intro ρ hρ
  exact le_sSup ⟨ρ, ⟨hρ, le_rfl⟩, rfl⟩
end MatchingGFT.TightE.Hull

end

section

open MeasureTheory Set Filter Topology
namespace MatchingGFT.TightE.Hull
variable {Q : ℝ → ℝ}
namespace AuxHP
theorem ii (hQ : Std Q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (slope Q) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hull_eq_integral hQ b ⟨ha.trans hab, hb⟩).1.mono_set (Ioc_subset_Ioc_left ha)
theorem int_sub (hQ : Std Q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    hull Q b - hull Q a = ∫ ρ in a..b, slope Q ρ := by
  rw [(hull_eq_integral hQ b ⟨ha.trans hab, hb⟩).2, (hull_eq_integral hQ a ⟨ha, hab.trans_lt hb⟩).2]
  exact intervalIntegral.integral_interval_sub_left (ii hQ le_rfl (ha.trans hab) hb)
    (ii hQ le_rfl ha (hab.trans_lt hb))
theorem chL (hQ : Std Q) {s z : ℝ} (hs : 0 ≤ s) (hsz : s < z) (hz : z < 1) :
    (z - s) * slope Q z ≤ hull Q z - hull Q s := by
  rw [int_sub hQ hs hsz.le hz]
  have h1 : ∫ _ in s..z, slope Q z = (z - s) * slope Q z := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [← h1]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hsz.le intervalIntegrable_const
    (ii hQ hs hsz.le hz) fun x hx => ?_
  exact hQ.anti |> fun _ => slope_anti hQ ⟨hs.trans_lt hx.1, hx.2.trans hz⟩
    ⟨hs.trans_lt hsz, hz⟩ hx.2.le
theorem chR (hQ : Std Q) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    hull Q y - hull Q x ≤ (y - x) * slope Q x := by
  rw [int_sub hQ hx.le hxy.le hy]
  have h1 : ∫ _ in x..y, slope Q x = (y - x) * slope Q x := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [← h1]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hxy.le (ii hQ hx.le hxy.le hy)
    intervalIntegrable_const fun z hz => ?_
  exact slope_anti hQ ⟨hx, hxy.trans hy⟩ ⟨hx.trans hz.1, hz.2.trans hy⟩ hz.1.le
theorem concave_affine (α β : ℝ) : ConcaveOn ℝ (Ico 0 1) (fun z : ℝ => α + β * z) := by
  refine ⟨convex_Ico 0 1, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this; ring_nf; exact le_rfl
theorem aff (hQ : Std Q) {u w : ℝ} (hu : 0 ≤ u) (huw : u < w) (hw : w < 1)
    (hL : ∀ z ∈ Icc u w, curve Q z ≤
      hull Q u + (hull Q w - hull Q u) / (w - u) * (z - u)) :
    ∀ z ∈ Icc u w, hull Q z = hull Q u + (hull Q w - hull Q u) / (w - u) * (z - u) := by
  set m := (hull Q w - hull Q u) / (w - u) with hm
  have hwu : 0 < w - u := by linarith
  have hmw : m * (w - u) = hull Q w - hull Q u := by rw [hm]; field_simp
  let L : ℝ → ℝ := fun z => (hull Q u - m * u) + m * z
  have hLz : ∀ z, L z = hull Q u + m * (z - u) := fun z => by simp only [L]; ring
  have hg : ConcaveOn ℝ (Ico 0 1) (hull Q ⊓ L) := (hull_concave hQ).inf (concave_affine _ _)
  have hge : ∀ z ∈ Ico (0 : ℝ) 1, curve Q z ≤ (hull Q ⊓ L) z := by
    intro z hz
    simp only [Pi.inf_apply, le_inf_iff]
    refine ⟨curve_le_hull hQ z hz, ?_⟩
    rcases lt_or_ge z u with hzu | hzu
    · 
      have hu0 : 0 < u := lt_of_le_of_lt hz.1 hzu
      have h1 := AuxHP.chR hQ hu0 huw hw
      have h2 := AuxHP.chL hQ hz.1 hzu (huw.trans hw)
      have h3 : m ≤ slope Q u := by
        have : m * (w - u) ≤ slope Q u * (w - u) := by linarith
        exact le_of_mul_le_mul_right this hwu
      have h4 : (u - z) * m ≤ (u - z) * slope Q u := mul_le_mul_of_nonneg_left h3 (by linarith)
      rw [hLz]; linarith [curve_le_hull hQ z hz]
    rcases le_or_gt z w with hzw | hzw
    · rw [hLz]; exact hL z ⟨hzu, hzw⟩
    · have h1 := AuxHP.chL hQ hu huw hw
      have h2 := AuxHP.chR hQ (hu.trans_lt huw) hzw hz.2
      have h3 : slope Q w ≤ m := by
        have : slope Q w * (w - u) ≤ m * (w - u) := by linarith
        exact le_of_mul_le_mul_right this hwu
      have h4 : (z - w) * slope Q w ≤ (z - w) * m := mul_le_mul_of_nonneg_left h3 (by linarith)
      rw [hLz]; linarith [curve_le_hull hQ z hz]
  have hle := hull_le hQ hg hge
  intro z hz
  have hz' : z ∈ Ico (0 : ℝ) 1 := ⟨hu.trans hz.1, hz.2.trans_lt hw⟩
  have up : hull Q z ≤ hull Q u + m * (z - u) := by
    have := hle z hz'; simp only [Pi.inf_apply] at this; rw [← hLz]; exact this.trans inf_le_right
  refine le_antisymm up ?_
  rcases eq_or_lt_of_le hz.1 with h | h
  · subst h; simp
  rcases eq_or_lt_of_le hz.2 with h' | h'
  · subst h'; linarith
  have h1 := AuxHP.chL hQ hu h (h'.trans hw)
  have h2 := AuxHP.chR hQ (hu.trans_lt h) h' hw
  have key : (hull Q w - hull Q z) * (z - u) ≤ (hull Q z - hull Q u) * (w - z) := by
    have a1 : (hull Q w - hull Q z) * (z - u) ≤ ((w - z) * slope Q z) * (z - u) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have a2 : ((z - u) * slope Q z) * (w - z) ≤ (hull Q z - hull Q u) * (w - z) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith
  have : m * (z - u) * (w - u) ≤ (hull Q z - hull Q u) * (w - u) := by
    have : m * (z - u) * (w - u) = (hull Q w - hull Q u) * (z - u) := by rw [mul_right_comm, hmw]
    rw [this]; nlinarith
  have := le_of_mul_le_mul_right this hwu
  linarith
theorem slope_const (hQ : Std Q) {u w m : ℝ} (hu : 0 ≤ u) (huw : u < w) (hw : w < 1)
    (haff : ∀ z ∈ Icc u w, hull Q z = hull Q u + m * (z - u)) :
    ∀ ρ ∈ Ioo u w, slope Q ρ = m := by
  intro ρ hρ
  have h1 := AuxHP.chL hQ hu hρ.1 (hρ.2.trans hw)
  have h2 := AuxHP.chR hQ (hu.trans_lt hρ.1) hρ.2 hw
  rw [haff ρ (Ioo_subset_Icc_self hρ)] at h1 h2
  rw [haff w (right_mem_Icc.2 huw.le)] at h2
  have a : (ρ - u) * slope Q ρ ≤ (ρ - u) * m := by linarith
  have b : (w - ρ) * m ≤ (w - ρ) * slope Q ρ := by linarith
  exact le_antisymm (le_of_mul_le_mul_left a (by linarith [hρ.1]))
    (le_of_mul_le_mul_left b (by linarith [hρ.2]))
theorem aff_window (hQ : Std Q) {u w c : ℝ} (hu : 0 ≤ u) (huw : u < w) (hw : w < 1)
    (hc : ∀ z ∈ Ioc u w, curve Q z ≤ c) (hcu : c ≤ hull Q u) (hcw : c ≤ hull Q w) :
    ∀ z ∈ Icc u w, hull Q z = hull Q u + (hull Q w - hull Q u) / (w - u) * (z - u) := by
  apply aff hQ hu huw hw
  intro z hz
  rcases eq_or_lt_of_le hz.1 with h | h
  · rw [← h]; simpa using curve_le_hull hQ u ⟨hu, huw.trans hw⟩
  refine (hc z ⟨h, hz.2⟩).trans ?_
  have hwu : 0 < w - u := by linarith
  have ht0 : 0 ≤ (z - u) / (w - u) := div_nonneg (by linarith) hwu.le
  have ht1 : (z - u) / (w - u) ≤ 1 := (div_le_one hwu).2 (by linarith [hz.2])
  have : (hull Q w - hull Q u) / (w - u) * (z - u) = (z - u) / (w - u) * (hull Q w - hull Q u) := by
    ring
  rw [this]
  nlinarith
theorem curve_pos {z : ℝ} (hz : 0 < z) : curve Q z = z * Q z := by
  simp [curve, hz.ne']
theorem conc3 (hQ : Std Q) {a z b : ℝ} (ha : 0 ≤ a) (haz : a < z) (hzb : z < b) (hb : b < 1) :
    (hull Q b - hull Q z) * (z - a) ≤ (hull Q z - hull Q a) * (b - z) := by
  have h1 := AuxHP.chL hQ ha haz (hzb.trans hb)
  have h2 := AuxHP.chR hQ (ha.trans_lt haz) hzb hb
  have a1 : (hull Q b - hull Q z) * (z - a) ≤ ((b - z) * slope Q z) * (z - a) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have a2 : ((z - a) * slope Q z) * (b - z) ≤ (hull Q z - hull Q a) * (b - z) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  nlinarith
theorem curve_usc (hQ : Std Q) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ z ∈ Ioo (0 : ℝ) 1, |z - x| ≤ κ → curve Q z ≤ curve Q x + ε := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hQ.lc x hx) (ε / 2) (by linarith)
  set M := |Q x| + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min (δ / 2) (ε / (2 * M)), lt_min (by linarith) (by positivity), fun z hz hzx => ?_⟩
  rw [curve_pos hz.1, curve_pos hx.1]
  have hk1 : |z - x| ≤ δ / 2 := hzx.trans (min_le_left _ _)
  have hk2 : |z - x| ≤ ε / (2 * M) := hzx.trans (min_le_right _ _)
  have hb : (z - x) * Q x ≤ ε / 2 := by
    have : (z - x) * Q x ≤ |z - x| * |Q x| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |z - x| * |Q x| ≤ ε / (2 * M) * M := by
      have : |Q x| ≤ M := by rw [hM]; linarith
      calc |z - x| * |Q x| ≤ ε / (2 * M) * |Q x| := mul_le_mul_of_nonneg_right hk2 (abs_nonneg _)
        _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : ε / (2 * M) * M = ε / 2 := by field_simp
    linarith
  have hdec : z * Q z - x * Q x = z * (Q z - Q x) + (z - x) * Q x := by ring
  rcases lt_or_ge z x with hzx' | hzx'
  · have hd : dist z x < δ := by rw [Real.dist_eq]; linarith
    have := hδ' (show z ∈ Iio x from hzx') hd
    rw [Real.dist_eq] at this
    have h4 : z * (Q z - Q x) ≤ ε / 2 := by
      have : z * (Q z - Q x) ≤ z * |Q z - Q x| := mul_le_mul_of_nonneg_left (le_abs_self _) hz.1.le
      have h5 : z * |Q z - Q x| ≤ 1 * |Q z - Q x| :=
        mul_le_mul_of_nonneg_right hz.2.le (abs_nonneg _)
      linarith
    linarith
  · have hq : Q z ≤ Q x := hQ.anti hx hz hzx'
    have : z * (Q z - Q x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz.1.le (by linarith)
    linarith
theorem hull_lsc (hQ : Std Q) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, κ < x ∧ x + κ < 1 ∧ ∀ z, |z - x| ≤ κ → hull Q x - ε ≤ hull Q z := by
  set w := (1 + x) / 2 with hw
  have hxw : x < w := by rw [hw]; linarith [hx.2]
  have hw1 : w < 1 := by rw [hw]; linarith [hx.2]
  set A := |hull Q x| + 1
  set Bv := |hull Q w - hull Q x| + 1
  have hA : 0 < A := by positivity
  have hB : 0 < Bv := by positivity
  set κ := min (min (x / 2) ((1 - x) / 4)) (min (ε * x / A) (ε * (w - x) / Bv)) with hκ
  have hk0 : 0 < κ := by
    have := hx.1; have := hx.2
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min (by positivity) ?_)
    exact div_pos (mul_pos hε (by linarith)) hB
  have hk1 : κ ≤ x / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hk2 : κ ≤ (1 - x) / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hk3 : κ ≤ ε * x / A := (min_le_right _ _).trans (min_le_left _ _)
  have hk4 : κ ≤ ε * (w - x) / Bv := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, hk0, by linarith [hx.1], by linarith [hx.2], fun z hz => ?_⟩
  rw [abs_le] at hz
  rcases lt_trichotomy z x with hzx | hzx | hzx
  · 
    have hz0 : 0 < z := by linarith [hx.1]
    have h := conc3 hQ le_rfl hz0 hzx hx.2
    rw [hull_zero hQ] at h
    have h1 : x * (hull Q x - hull Q z) ≤ (x - z) * hull Q x := by nlinarith
    have h2 : (x - z) * hull Q x ≤ κ * A := by
      have : (x - z) * hull Q x ≤ (x - z) * |hull Q x| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      have h3 : (x - z) * |hull Q x| ≤ κ * A :=
        mul_le_mul (by linarith) (by linarith) (abs_nonneg _) hk0.le
      linarith
    have h4 : κ * A ≤ ε * x := by
      have := mul_le_mul_of_nonneg_right hk3 hA.le
      rwa [div_mul_cancel₀ _ hA.ne'] at this
    have : x * (hull Q x - hull Q z) ≤ x * ε := by linarith
    have := le_of_mul_le_mul_left this hx.1
    linarith
  · subst hzx; linarith
  · have hzw : z < w := by linarith
    have h := conc3 hQ hx.1.le hzx hzw hw1
    have h1 : (hull Q w - hull Q x) * (z - x) ≤ (hull Q z - hull Q x) * (w - x) := by nlinarith
    have h2 : -(κ * Bv) ≤ (hull Q w - hull Q x) * (z - x) := by
      have : -(|hull Q w - hull Q x| * (z - x)) ≤ (hull Q w - hull Q x) * (z - x) := by
        have := neg_abs_le (hull Q w - hull Q x)
        nlinarith
      have h3 : |hull Q w - hull Q x| * (z - x) ≤ Bv * κ :=
        mul_le_mul (by linarith) (by linarith) (by linarith) hB.le
      linarith
    have h4 : κ * Bv ≤ ε * (w - x) := by
      have := mul_le_mul_of_nonneg_right hk4 hB.le
      rwa [div_mul_cancel₀ _ hB.ne'] at this
    have : (hull Q x - ε) * (w - x) ≤ hull Q z * (w - x) := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
theorem nbhd_affine (hQ : Std Q) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hgt : curve Q x < hull Q x) :
    ∃ u w, 0 ≤ u ∧ u < x ∧ x < w ∧ w < 1 ∧ ∀ ρ ∈ Ioo u w, slope Q ρ = slope Q x := by
  set δ := hull Q x - curve Q x
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨κ1, hk1, hu1⟩ := curve_usc hQ hx (half_pos hδ)
  obtain ⟨κ2, hk2, hk2x, hk21, hl2⟩ := hull_lsc hQ hx (half_pos hδ)
  set κ := min κ1 κ2
  have hk : 0 < κ := lt_min hk1 hk2
  have hkk1 : κ ≤ κ1 := min_le_left _ _
  have hkk2 : κ ≤ κ2 := min_le_right _ _
  have hu0 : 0 ≤ x - κ := by linarith
  have hw1 : x + κ < 1 := by linarith
  have key := aff_window hQ (c := hull Q x - δ / 2) hu0 (by linarith) hw1
    (fun z hz => by
      have hz01 : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have : |z - x| ≤ κ1 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      have := hu1 z hz01 this
      simp only [δ] at this ⊢; linarith)
    (hl2 _ (by rw [abs_le]; constructor <;> linarith))
    (hl2 _ (by rw [abs_le]; constructor <;> linarith))
  have hsc := slope_const hQ hu0 (by linarith) hw1 key
  refine ⟨x - κ, x + κ, hu0, by linarith, by linarith, hw1, fun ρ hρ => ?_⟩
  rw [hsc ρ hρ, hsc x ⟨by linarith, by linarith⟩]
theorem level (hQ : Std Q) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (hQab : Q a = Q b) :
    ∀ ρ ∈ Ioo a b, slope Q a = slope Q ρ := by
  set q := Q b with hq
  have hQc : ∀ z ∈ Icc a b, Q z = q := fun z hz => le_antisymm
    (by rw [← hQab]; exact hQ.anti ⟨ha, hab.trans hb⟩ ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩ hz.1)
    (hQ.anti ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩ ⟨ha.trans hab, hb⟩ hz.2)
  have hba : 0 < b - a := by linarith
  have haffL := aff hQ ha.le hab hb (fun z hz => by
    rw [curve_pos (ha.trans_le hz.1), hQc z hz]
    have Da := curve_le_hull hQ a ⟨ha.le, hab.trans hb⟩
    have Db := curve_le_hull hQ b ⟨ha.le.trans hab.le, hb⟩
    rw [curve_pos ha, hQab] at Da
    rw [curve_pos (ha.trans hab)] at Db
    set t := (z - a) / (b - a) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hz.1]) hba.le
    have ht1 : t ≤ 1 := (div_le_one hba).2 (by linarith [hz.2])
    have e1 : (hull Q b - hull Q a) / (b - a) * (z - a) = t * (hull Q b - hull Q a) := by
      rw [ht]; ring
    have e2 : z * q = a * q + t * (b * q - a * q) := by
      rw [ht]; field_simp; ring
    rw [e1, e2]; nlinarith)
  set m := (hull Q b - hull Q a) / (b - a) with hm
  have hsc := slope_const hQ ha.le hab hb haffL
  suffices hsa : slope Q a = m by
    intro ρ hρ; rw [hsa, hsc ρ hρ]
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_ge (curve Q a) (hull Q a) with hc | hc
  · obtain ⟨u, w, hu, hua, haw, hw, hsl⟩ := nbhd_affine hQ ⟨ha, hab.trans hb⟩ hc
    set r := (a + min w b) / 2
    have hr1 : a < r := by have := lt_min haw hab; simp only [r]; linarith
    have hr2 : r < min w b := by have := lt_min haw hab; simp only [r]; linarith
    rw [← hsl r ⟨by linarith, hr2.trans_le (min_le_left _ _)⟩,
      hsc r ⟨hr1, hr2.trans_le (min_le_right _ _)⟩]
  · have hca : hull Q a = a * q := by
      have := curve_le_hull hQ a ⟨ha.le, hab.trans hb⟩
      rw [curve_pos ha, hQab] at this hc; linarith
    have h1 : slope Q a ≤ q := by
      have hs := AuxHP.chL hQ (half_pos ha).le (half_lt_self ha) (hab.trans hb)
      have hcs := curve_le_hull hQ (a / 2) ⟨(half_pos ha).le, (half_lt_self ha).trans (hab.trans hb)⟩
      rw [curve_pos (half_pos ha)] at hcs
      have hQs : q ≤ Q (a / 2) := by
        rw [← hQab]; exact hQ.anti ⟨half_pos ha, (half_lt_self ha).trans (hab.trans hb)⟩
          ⟨ha, hab.trans hb⟩ (half_lt_self ha).le
      have : (a - a / 2) * slope Q a ≤ (a - a / 2) * q := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    have h2 : q ≤ m := by
      have hbq := curve_le_hull hQ b ⟨ha.le.trans hab.le, hb⟩
      rw [curve_pos (ha.trans hab)] at hbq
      have e := haffL b ⟨hab.le, le_rfl⟩
      have : q * (b - a) ≤ m * (b - a) := by rw [← hq] at hbq; nlinarith
      exact le_of_mul_le_mul_right this hba
    have h3 : m ≤ slope Q a := by
      rw [← hsc _ hmid]
      exact slope_anti hQ ⟨ha, hab.trans hb⟩ ⟨hmid.1.trans' ha, hmid.2.trans hb⟩ hmid.1.le
    linarith
theorem vfun_eq_of_const (hQ : Std Q) {u w c : ℝ} (hu : 0 ≤ u) (hw : w ≤ 1)
    (hc : ∀ z ∈ Ioo u w, slope Q z = c) {ρ : ℝ} (hρ : ρ ∈ Ioo u w) :
    vfun Q (Q ρ) = (c : EReal) := by
  have hρ01 : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hu.trans_lt hρ.1, hρ.2.trans_le hw⟩
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨ρ', ⟨hρ', hQle⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    rcases le_or_gt ρ ρ' with h | h
    · rw [← hc ρ hρ]; exact slope_anti hQ hρ01 hρ' h
    · have hQe : Q ρ' = Q ρ := le_antisymm hQle (hQ.anti hρ' hρ01 h.le)
      set r := (max ρ' u + ρ) / 2
      have hm1 : max ρ' u < ρ := max_lt h hρ.1
      have hr1 : max ρ' u < r := by simp only [r]; linarith
      have hr2 : r < ρ := by simp only [r]; linarith
      rw [level hQ hρ'.1 h hρ01.2 hQe r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩,
        hc r ⟨(le_max_right _ _).trans_lt hr1, hr2.trans hρ.2⟩]
  · rw [← hc ρ hρ]; exact slope_le_vfun hQ ρ hρ01
theorem tailR (hQ : Std Q) (hint : IntegrableOn (slope Q) (Ioo 0 1)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ ρ in Ioo (0 : ℝ) 1, slope Q ρ) - hull Q x ≤ (1 - x) * slope Q x := by
  have hsplit : Ioo (0 : ℝ) 1 = Ioc 0 x ∪ Ioo x 1 := (Ioc_union_Ioo_eq_Ioo hx.1.le hx.2).symm
  have hdis : Disjoint (Ioc (0 : ℝ) x) (Ioo x 1) :=
    Set.disjoint_left.2 fun ρ h1 h2 => absurd h1.2 (not_le.2 h2.1)
  rw [hsplit, setIntegral_union hdis measurableSet_Ioo
    (hint.mono_set (Ioc_subset_Ioo_right hx.2)) (hint.mono_set (Ioo_subset_Ioo_left hx.1.le))]
  have hH := hull_eq_integral hQ x ⟨hx.1.le, hx.2⟩
  rw [← intervalIntegral.integral_of_le hx.1.le, ← hH.2]
  have h1 : ∫ ρ in Ioo x 1, slope Q ρ ≤ ∫ _ in Ioo x 1, slope Q x :=
    setIntegral_mono_on (hint.mono_set (Ioo_subset_Ioo_left hx.1.le)) (integrableOn_const (by simp))
      measurableSet_Ioo (fun ρ hρ => slope_anti hQ hx ⟨hx.1.trans hρ.1, hρ.2⟩ hρ.1.le)
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hx.2.le, smul_eq_mul] at h1
  linarith
theorem intOne (hQ : Std Q) {p : ℝ} (hpQ : ∀ ρ ∈ Ioo (0 : ℝ) 1, p ≤ Q ρ) :
    IntegrableOn (slope Q) (Ioo 0 1) := by
  set b : ℕ → ℝ := fun i => 1 - 1 / ((i : ℝ) + 1) with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    simp only [hb]; rw [sub_nonneg, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hb1 : ∀ i, b i < 1 := fun i => by
    simp only [hb]; have : 0 < 1 / ((i : ℝ) + 1) := by positivity
    linarith
  have hQi : ∀ i, IntegrableOn Q (Ioc 0 (b i)) := fun i =>
    hQ.int.mono_set (Ioc_subset_Ioo_right (hb1 i))
  have hsi : ∀ i, IntegrableOn (slope Q) (Ioc 0 (b i)) := fun i =>
    (hull_eq_integral hQ (b i) ⟨hb0 i, hb1 i⟩).1
  have hgi : ∀ i, IntegrableOn (fun ρ => Q ρ - slope Q ρ) (Ioc 0 (b i)) := fun i =>
    (hQi i).sub (hsi i)
  have hbound : ∀ i, (∫ x in Ioc (0 : ℝ) (b i), ‖Q x - slope Q x‖) ≤
      (∫ ρ in Ioo (0 : ℝ) 1, |Q ρ|) + |p| := by
    intro i
    have e1 : ∫ x in Ioc (0 : ℝ) (b i), ‖Q x - slope Q x‖ =
        ∫ x in Ioc (0 : ℝ) (b i), (Q x - slope Q x) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx =>
        Real.norm_of_nonneg (sub_nonneg.2 (slope_le hQ x ⟨hx.1, hx.2.trans_lt (hb1 i)⟩))
    rw [e1, integral_sub (hQi i) (hsi i), ← intervalIntegral.integral_of_le (f := slope Q) (hb0 i),
      ← (hull_eq_integral hQ (b i) ⟨hb0 i, hb1 i⟩).2]
    have hI1 : ∫ x in Ioc (0 : ℝ) (b i), Q x ≤ ∫ ρ in Ioo (0 : ℝ) 1, |Q ρ| := by
      calc ∫ x in Ioc (0 : ℝ) (b i), Q x ≤ ∫ x in Ioc (0 : ℝ) (b i), |Q x| :=
            setIntegral_mono (hQi i) (hQi i).abs (fun x => le_abs_self _)
        _ ≤ ∫ ρ in Ioo (0 : ℝ) 1, |Q ρ| :=
            setIntegral_mono_set hQ.int.abs (ae_of_all _ fun x => abs_nonneg (Q x))
              (Ioc_subset_Ioo_right (hb1 i)).eventuallyLE
    have hhb : -|p| ≤ hull Q (b i) := by
      rcases (hb0 i).lt_or_eq with h | h
      · have h1 := curve_le_hull hQ (b i) ⟨hb0 i, hb1 i⟩
        rw [curve_pos h] at h1
        have hp := hpQ (b i) ⟨h, hb1 i⟩
        have h2 : b i * p ≤ b i * Q (b i) := mul_le_mul_of_nonneg_left hp h.le
        have h3 : 0 ≤ b i * (p + |p|) := mul_nonneg h.le (by linarith [neg_abs_le p])
        have h4 : 0 ≤ (1 - b i) * |p| := mul_nonneg (by linarith [hb1 i]) (abs_nonneg p)
        nlinarith
      · rw [← h, hull_zero hQ]; simp
    linarith
  have hbt : Tendsto b atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at this
    exact this
  have hgI : IntegrableOn (fun ρ => Q ρ - slope Q ρ) (Ioc 0 1) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop) (a := fun _ => (0 : ℝ))
      (b := b) hgi tendsto_const_nhds hbt (Eventually.of_forall hbound)
  have hgO := hgI.mono_set Ioo_subset_Ioc_self
  exact (hQ.int.sub hgO).congr_fun (fun x _ => by simp) measurableSet_Ioo
theorem coreOne (hQ : Std Q) (A : Set ℝ) (hbot : ∀ x ∈ A, vfun Q x ≠ ⊥) (hbdd : BddBelow A)
    (P1 : ∀ ρ ∈ Ioo (0 : ℝ) 1, Q ρ ∈ A) :
    IntegrableOn (slope Q) (Ioo 0 1) ∧ ∫ ρ in Ioo (0 : ℝ) 1, slope Q ρ ≤ sInf A * 1 := by
  have hpQ : ∀ ρ ∈ Ioo (0 : ℝ) 1, sInf A ≤ Q ρ := fun ρ hρ => csInf_le hbdd (P1 ρ hρ)
  have hint := intOne hQ hpQ
  refine ⟨hint, ?_⟩
  rw [mul_one]
  have hAne : A.Nonempty := ⟨_, P1 (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  refine le_csInf hAne fun a ha => ?_
  set ℓ := ∫ ρ in Ioo (0 : ℝ) 1, slope Q ρ with hℓ
  obtain ⟨ρa, hρa, hQa⟩ : ∃ ρ ∈ Ioo (0 : ℝ) 1, Q ρ ≤ a := by
    by_contra h
    push Not at h
    apply hbot a ha
    unfold vfun
    rw [sSup_eq_bot]
    rintro _ ⟨ρ, ⟨hρ, hQρ⟩, rfl⟩
    exact absurd hQρ (not_le.2 (h ρ hρ))
  by_contra hcon
  push Not at hcon
  set δ := (ℓ - a) / 3 with hδ
  have hδ0 : 0 < δ := by linarith
  have hpos : 0 < δ / (|a| + 1) := by positivity
  set x0 := max ρa (1 - δ / (|a| + 1)) with hx0
  have hx0a : ρa ≤ x0 := le_max_left _ _
  have hx00 : 0 < x0 := hρa.1.trans_le hx0a
  have hx01 : x0 < 1 := max_lt hρa.2 (by linarith)
  have h1x0 : 0 < 1 - x0 := by linarith
  have h1x : (1 - x0) * |a| ≤ δ := by
    have : 1 - x0 ≤ δ / (|a| + 1) := by
      have := le_max_right ρa (1 - δ / (|a| + 1)); linarith
    calc (1 - x0) * |a| ≤ δ / (|a| + 1) * |a| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg a]
  have hQle : ∀ z ∈ Ico x0 1, Q z ≤ a := fun z hz =>
    (hQ.anti hρa ⟨hx00.trans_le hz.1, hz.2⟩ (hx0a.trans hz.1)).trans hQa
  have hs0 : slope Q x0 ≤ a := (slope_le hQ x0 ⟨hx00, hx01⟩).trans (hQle x0 ⟨le_rfl, hx01⟩)
  have t0 := tailR hQ hint ⟨hx00, hx01⟩
  have hsa : (1 - x0) * slope Q x0 ≤ δ := by
    calc (1 - x0) * slope Q x0 ≤ (1 - x0) * a := mul_le_mul_of_nonneg_left hs0 h1x0.le
      _ ≤ (1 - x0) * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) h1x0.le
      _ ≤ δ := h1x
  set sL := (a + δ - hull Q x0) / (1 - x0) with hsL
  have hsLe : sL * (1 - x0) = a + δ - hull Q x0 := by rw [hsL]; field_simp
  have hsL0 : sL ≤ 0 := by
    by_contra h; push Not at h
    have := mul_pos h h1x0
    linarith
  have hsLs : sL < slope Q x0 := by
    by_contra h; push Not at h
    have := mul_le_mul_of_nonneg_left h h1x0.le
    nlinarith
  have hG : ∀ z ∈ Ico (0 : ℝ) 1, hull Q z ≤ hull Q x0 + sL * (z - x0) := by
    have hLc : ConcaveOn ℝ (Ico 0 1) (fun z : ℝ => hull Q x0 + sL * (z - x0)) := by
      have h := concave_affine (hull Q x0 - sL * x0) sL
      convert h using 1; funext z; ring
    have hconc := (hull_concave hQ).inf hLc
    have hmaj : ∀ z ∈ Ico (0 : ℝ) 1,
        curve Q z ≤ (hull Q ⊓ fun z : ℝ => hull Q x0 + sL * (z - x0)) z := by
      intro z hz
      refine le_min (curve_le_hull hQ z hz) ?_
      rcases le_or_gt z x0 with hzx | hzx
      · refine (curve_le_hull hQ z hz).trans ?_
        rcases hzx.lt_or_eq with hzx | hzx
        · have h1 := chL hQ hz.1 hzx hx01
          have h2 := mul_le_mul_of_nonneg_left hsLs.le (by linarith : (0 : ℝ) ≤ x0 - z)
          nlinarith
        · rw [hzx]; simp
      · rw [curve_pos (hx00.trans hzx)]
        have hQz := hQle z ⟨hzx.le, hz.2⟩
        have h1 : z * Q z ≤ z * a := mul_le_mul_of_nonneg_left hQz (by linarith)
        have h2 : -((1 - z) * a) ≤ (1 - z) * |a| := by
          have := mul_le_mul_of_nonneg_left (neg_le_abs a) (by linarith [hz.2] : (0 : ℝ) ≤ 1 - z)
          linarith
        have h3 : (1 - z) * |a| ≤ (1 - x0) * |a| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have h4 : sL * (1 - x0) ≤ sL * (z - x0) :=
          mul_le_mul_of_nonpos_left (by linarith [hz.2]) hsL0
        nlinarith
    intro z hz
    exact (hull_le hQ hconc hmaj z hz).trans inf_le_right
  set x := (x0 + 1) / 2 with hx
  have hx0x : x0 < x := by linarith
  have hx1 : x < 1 := by linarith
  have t1 := tailR hQ hint ⟨by linarith, hx1⟩
  have h2 := hG x ⟨by linarith, hx1⟩
  have hsx : slope Q x ≤ sL := by
    have h1 := chL hQ hx00.le hx0x hx1
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_left h (by linarith : (0 : ℝ) < x - x0)
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hsx (by linarith : (0 : ℝ) ≤ 1 - x)
  nlinarith
theorem coreLt (hQ : Std Q) (A : Set ℝ)
    (hup : ∀ x ∈ A, ∀ y, x ≤ y → (∃ ρ ∈ Ioo (0 : ℝ) 1, y ≤ Q ρ) → y ∈ A)
    (hinv : ∀ x y, (∃ ρ ∈ Ioo (0 : ℝ) 1, Q ρ ≤ x) → (∃ ρ ∈ Ioo (0 : ℝ) 1, Q ρ ≤ y) →
      (∃ ρ ∈ Ioo (0 : ℝ) 1, x ≤ Q ρ) → (∃ ρ ∈ Ioo (0 : ℝ) 1, y ≤ Q ρ) →
      vfun Q x = vfun Q y → (x ∈ A ↔ y ∈ A))
    {xs : ℝ} (hxs0 : 0 < xs) (hxs1 : xs < 1)
    (P1 : ∀ ρ ∈ Ioo 0 xs, Q ρ ∈ A) (P2 : ∀ ρ ∈ Ioo xs 1, Q ρ ∉ A) :
    IntegrableOn (slope Q) (Ioo 0 xs) ∧ ∫ ρ in Ioo 0 xs, slope Q ρ ≤ sInf A * xs := by
  have hxs : xs ∈ Ioo (0 : ℝ) 1 := ⟨hxs0, hxs1⟩
  have hHI := hull_eq_integral hQ xs ⟨hxs0.le, hxs1⟩
  refine ⟨hHI.1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxs0.le, ← hHI.2]
  set p := sInf A with hp
  have hAne : A.Nonempty := ⟨_, P1 (xs / 2) ⟨by linarith, by linarith⟩⟩
  have f2 : ∀ ρ ∈ Ioo xs 1, Q ρ ≤ p := by
    intro ρ hρ
    by_contra h; push Not at h
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hAne h
    exact P2 ρ hρ (hup a ha (Q ρ) hlt.le ⟨ρ, ⟨hxs0.trans hρ.1, hρ.2⟩, le_rfl⟩)
  rcases lt_or_ge (curve Q xs) (hull Q xs) with hgt | hle
  · exfalso
    obtain ⟨u, w, hu, hux, hxw, hw, hc⟩ := nbhd_affine hQ hxs hgt
    set ρ1 := (u + xs) / 2 with hρ1
    set ρ2 := (xs + w) / 2 with hρ2
    have h1 : ρ1 ∈ Ioo u w := ⟨by linarith, by linarith⟩
    have h2 : ρ2 ∈ Ioo u w := ⟨by linarith, by linarith⟩
    have h1' : ρ1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h2' : ρ2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have e1 := vfun_eq_of_const hQ hu hw.le hc h1
    have e2 := vfun_eq_of_const hQ hu hw.le hc h2
    have := hinv (Q ρ1) (Q ρ2) ⟨ρ1, h1', le_rfl⟩ ⟨ρ2, h2', le_rfl⟩ ⟨ρ1, h1', le_rfl⟩
      ⟨ρ2, h2', le_rfl⟩ (e1.trans e2.symm)
    exact P2 ρ2 ⟨by linarith, by linarith⟩ (this.1 (P1 ρ1 ⟨by linarith, by linarith⟩))
  · rw [curve_pos hxs0] at hle
    rcases le_or_gt (Q xs) p with hq | hq
    · have := mul_le_mul_of_nonneg_left hq hxs0.le
      linarith
    · exfalso
      have hcl := curve_le_hull hQ xs ⟨hxs0.le, hxs1⟩
      rw [curve_pos hxs0] at hcl
      set δ := hull Q xs - xs * p with hδ
      have hδ0 : 0 < δ := by have := mul_lt_mul_of_pos_left hq hxs0; linarith
      set ε := δ / 4 with hε
      have hε0 : 0 < ε := by positivity
      obtain ⟨κ, hκ, -, hκ1, hκl⟩ := hull_lsc hQ hxs hε0
      have hpos : 0 < ε / (|p| + 1) := by positivity
      set κ' := min κ (ε / (|p| + 1)) with hκ'
      have hκ'0 : 0 < κ' := lt_min hκ hpos
      have hκ'κ : κ' ≤ κ := min_le_left _ _
      have hκ'p : κ' * |p| ≤ ε := by
        have : κ' ≤ ε / (|p| + 1) := min_le_right _ _
        calc κ' * |p| ≤ ε / (|p| + 1) * |p| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
          _ ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg p]
      set w := xs + κ' with hw
      have hw1 : w < 1 := by linarith
      have hxw : xs < w := by linarith
      have hcw : ∀ z ∈ Ioc xs w, curve Q z ≤ hull Q xs - ε := by
        intro z hz
        have hz0 : 0 < z := hxs0.trans hz.1
        rw [curve_pos hz0]
        have hQz := f2 z ⟨hz.1, hz.2.trans_lt hw1⟩
        have h1 : z * Q z ≤ z * p := mul_le_mul_of_nonneg_left hQz hz0.le
        have h2 : (z - xs) * p ≤ κ' * |p| := by
          calc (z - xs) * p ≤ (z - xs) * |p| :=
                mul_le_mul_of_nonneg_left (le_abs_self p) (by linarith [hz.1])
            _ ≤ κ' * |p| := mul_le_mul_of_nonneg_right (by linarith [hz.2]) (abs_nonneg _)
        have h3 : z * p = xs * p + (z - xs) * p := by ring
        linarith
      have hwl : hull Q xs - ε ≤ hull Q w :=
        hκl w (by rw [abs_of_nonneg (by linarith)]; linarith)
      have haff := aff_window hQ hxs0.le hxw hw1 hcw (by linarith) hwl
      have hsl := slope_const hQ hxs0.le hxw hw1 haff
      set m := (hull Q w - hull Q xs) / (w - xs) with hm
      set v := (p + Q xs) / 2 with hv
      set ρ2 := (xs + w) / 2 with hρ2
      have hρ2w : ρ2 ∈ Ioo xs w := ⟨by linarith, by linarith⟩
      have hρ2' : ρ2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ2w.1], by linarith [hρ2w.2]⟩
      have hQ2 : Q ρ2 ≤ p := f2 ρ2 ⟨hρ2w.1, hρ2w.2.trans hw1⟩
      have e2 := vfun_eq_of_const hQ hxs0.le hw1.le hsl hρ2w
      have ev : vfun Q v = (m : EReal) := by
        unfold vfun
        refine le_antisymm (sSup_le ?_) ?_
        · rintro _ ⟨ρ, ⟨hρ, hQρ⟩, rfl⟩
          have hρx : xs < ρ := by
            by_contra h; push Not at h
            have := hQ.anti hρ hxs h
            linarith
          set r := (xs + min ρ w) / 2 with hr
          have hmin1 := lt_min hρx hxw
          have hmin2 := min_le_right ρ w
          have hmin3 := min_le_left ρ w
          have hrr : r ∈ Ioo xs w := ⟨by linarith, by linarith⟩
          have hrρ : r ≤ ρ := by linarith
          rw [EReal.coe_le_coe_iff, ← hsl r hrr]
          exact slope_anti hQ ⟨by linarith [hrr.1], by linarith [hrr.2]⟩ hρ hrρ
        · rw [← hsl ρ2 hρ2w]
          exact le_sSup ⟨ρ2, ⟨hρ2', by linarith⟩, rfl⟩
      have hvA : v ∈ A := by
        obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt hAne (show p < v by linarith)
        exact hup a ha v hlt.le ⟨xs, hxs, by linarith⟩
      have := hinv v (Q ρ2) ⟨ρ2, hρ2', by linarith⟩ ⟨ρ2, hρ2', le_rfl⟩ ⟨xs, hxs, by linarith⟩
        ⟨ρ2, hρ2', le_rfl⟩ (ev.trans e2.symm)
      exact P2 ρ2 ⟨hρ2w.1, hρ2w.2.trans hw1⟩ (this.1 hvA)
end AuxHP
theorem vfun_ae (hQ : Std Q) :
    ∀ᵐ ρ ∂(volume.restrict (Ioo (0 : ℝ) 1)), vfun Q (Q ρ) = ((slope Q ρ : ℝ) : EReal) := by
  set g : ℝ → ℝ := fun x => -slope Q x
  have hg : MonotoneOn g (Ioo 0 1) := fun a ha b hb hab => neg_le_neg (slope_anti hQ ha hb hab)
  have hC := hg.countable_not_continuousWithinAt_Iio
  have h0 := hC.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ρ hρC hρ
  by_contra hne
  have hlt : ((slope Q ρ : ℝ) : EReal) < vfun Q (Q ρ) :=
    lt_of_le_of_ne (slope_le_vfun hQ ρ hρ) (Ne.symm hne)
  obtain ⟨_, ⟨ρ', ⟨hρ', hQle⟩, rfl⟩, hlt'⟩ := lt_sSup_iff.1 hlt
  rw [EReal.coe_lt_coe_iff] at hlt'
  have hρ'ρ : ρ' < ρ := by
    by_contra h; push Not at h
    exact absurd (slope_anti hQ hρ hρ' h) (not_le.2 hlt')
  have hQe : Q ρ' = Q ρ := le_antisymm hQle (hQ.anti hρ' hρ hρ'ρ.le)
  have hlev := AuxHP.level hQ hρ'.1 hρ'ρ hρ.2 hQe
  apply hρC
  refine ⟨hρ, fun hcont => ?_⟩
  have hc2 : ContinuousWithinAt g (Ioo ρ' ρ) ρ :=
    hcont.mono fun r hr => ⟨⟨hρ'.1.trans hr.1, hr.2.trans hρ.2⟩, hr.2⟩
  have := right_nhdsWithin_Ioo_neBot hρ'ρ
  have h1 : Tendsto g (𝓝[Ioo ρ' ρ] ρ) (𝓝 (-slope Q ρ')) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [g]; rw [hlev r hr]
  have := tendsto_nhds_unique hc2.tendsto h1
  simp only [g, neg_inj] at this
  linarith
theorem payment (hQ : Std Q) (A : Set ℝ)
    (hup : ∀ x ∈ A, ∀ y, x ≤ y → (∃ ρ ∈ Ioo (0 : ℝ) 1, y ≤ Q ρ) → y ∈ A)
    (hinv : ∀ x y, (∃ ρ ∈ Ioo (0 : ℝ) 1, Q ρ ≤ x) → (∃ ρ ∈ Ioo (0 : ℝ) 1, Q ρ ≤ y) →
      (∃ ρ ∈ Ioo (0 : ℝ) 1, x ≤ Q ρ) → (∃ ρ ∈ Ioo (0 : ℝ) 1, y ≤ Q ρ) →
      vfun Q x = vfun Q y → (x ∈ A ↔ y ∈ A))
    (hbot : ∀ x ∈ A, vfun Q x ≠ ⊥) (hbdd : BddBelow A) :
    IntegrableOn (slope Q) {ρ | ρ ∈ Ioo (0 : ℝ) 1 ∧ Q ρ ∈ A} ∧
    ∫ ρ in {ρ | ρ ∈ Ioo (0 : ℝ) 1 ∧ Q ρ ∈ A}, slope Q ρ ≤
      sInf A * (volume {ρ | ρ ∈ Ioo (0 : ℝ) 1 ∧ Q ρ ∈ A}).toReal := by
  set I := {ρ | ρ ∈ Ioo (0 : ℝ) 1 ∧ Q ρ ∈ A} with hIdef
  have hseg : ∀ ρ ∈ I, ∀ ρ' ∈ Ioo (0 : ℝ) 1, ρ' ≤ ρ → ρ' ∈ I := fun ρ hρ ρ' hρ' hle =>
    ⟨hρ', hup _ hρ.2 _ (hQ.anti hρ' hρ.1 hle) ⟨ρ', hρ', le_rfl⟩⟩
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [hI]; simp
  have hbddI : BddAbove I := ⟨1, fun ρ hρ => hρ.1.2.le⟩
  obtain ⟨ρ0, hρ0⟩ := hI
  set xs := sSup I with hxs
  have hxs0 : 0 < xs := hρ0.1.1.trans_le (le_csSup hbddI hρ0)
  have hxs1 : xs ≤ 1 := csSup_le ⟨ρ0, hρ0⟩ fun ρ hρ => hρ.1.2.le
  have P1 : ∀ ρ ∈ Ioo 0 xs, Q ρ ∈ A := by
    intro ρ hρ
    obtain ⟨ρ', hρ', hlt⟩ := exists_lt_of_lt_csSup ⟨ρ0, hρ0⟩ hρ.2
    exact (hseg ρ' hρ' ρ ⟨hρ.1, hρ.2.trans_le hxs1⟩ hlt.le).2
  have P2 : ∀ ρ ∈ Ioo xs 1, Q ρ ∉ A := fun ρ hρ hA =>
    absurd (le_csSup hbddI ⟨⟨hxs0.trans hρ.1, hρ.2⟩, hA⟩) (not_le.2 hρ.1)
  have hcore : IntegrableOn (slope Q) (Ioo 0 xs) ∧
      ∫ ρ in Ioo 0 xs, slope Q ρ ≤ sInf A * xs := by
    rcases hxs1.lt_or_eq with h | h
    · exact AuxHP.coreLt hQ A hup hinv hxs0 h P1 P2
    · rw [h] at P1 ⊢; exact AuxHP.coreOne hQ A hbot hbdd P1
  by_cases hmem : xs ∈ I
  · have hIeq : I = Ioc 0 xs := by
      ext ρ
      refine ⟨fun hρ => ⟨hρ.1.1, le_csSup hbddI hρ⟩, fun hρ => ?_⟩
      exact hseg xs hmem ρ ⟨hρ.1, hρ.2.trans_lt hmem.1.2⟩ hρ.2
    rw [hIeq, integrableOn_Ioc_iff_integrableOn_Ioo, integral_Ioc_eq_integral_Ioo,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero]
    exact hcore
  · have hIeq : I = Ioo 0 xs := by
      ext ρ
      refine ⟨fun hρ => ⟨hρ.1.1, lt_of_le_of_ne (le_csSup hbddI hρ) ?_⟩, fun hρ => ?_⟩
      · rintro rfl; exact hmem hρ
      · exact ⟨⟨hρ.1, hρ.2.trans_le hxs1⟩, P1 ρ hρ⟩
    rw [hIeq, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), sub_zero]
    exact hcore
end MatchingGFT.TightE.Hull

end

section

open MeasureTheory Set Filter Topology
namespace MatchingGFT.TightE.Bridge.AuxB
theorem meas_sSup_family (P : ℝ → ℝ → Prop) (hP : ∀ ρ ρ' x, ρ ≤ ρ' → P ρ' x → P ρ x) :
    Measurable (fun ρ => sSup {x | P ρ x}) := by
  set S : ℝ → Set ℝ := fun ρ => {x | P ρ x} with hS
  have hmono : ∀ ρ ρ', ρ ≤ ρ' → S ρ' ⊆ S ρ := fun ρ ρ' h x hx => hP ρ ρ' x h hx
  set I : Set ℝ := {ρ | (S ρ).Nonempty ∧ BddAbove (S ρ)} with hI
  have hIoc : I.OrdConnected := by
    refine ⟨fun a ha b hb ρ hρ => ?_⟩
    exact ⟨hb.1.mono (hmono _ _ hρ.2), ha.2.mono (hmono _ _ hρ.1)⟩
  have hoff : ∀ ρ, ρ ∉ I → sSup (S ρ) = 0 := by
    intro ρ hρ
    by_cases hne : (S ρ).Nonempty
    · have : ¬ BddAbove (S ρ) := fun hb => hρ ⟨hne, hb⟩
      exact Real.sSup_of_not_bddAbove this
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Real.sSup_empty
  have hanti : ∀ ρ ∈ I, ∀ ρ' ∈ I, ρ ≤ ρ' → sSup (S ρ') ≤ sSup (S ρ) :=
    fun ρ hρ ρ' hρ' h => csSup_le_csSup hρ.2 hρ'.1 (hmono _ _ h)
  refine measurable_of_Iio fun a => ?_
  have : (fun ρ => sSup {x | P ρ x}) ⁻¹' Iio a =
      {ρ | ρ ∈ I ∧ sSup (S ρ) < a} ∪ (Iᶜ ∩ {_ρ | (0 : ℝ) < a}) := by
    ext ρ
    simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
    by_cases hρ : ρ ∈ I
    · simp [hρ, hS]
    · simp only [hρ, false_and, not_false_eq_true, true_and, false_or]
      rw [show sSup {x | P ρ x} = sSup (S ρ) from rfl, hoff ρ hρ]
  rw [this]
  refine MeasurableSet.union ?_ ?_
  · refine Set.OrdConnected.measurableSet ⟨fun b hb c hc ρ hρ => ?_⟩
    have hρI : ρ ∈ I := hIoc.out hb.1 hc.1 hρ
    exact ⟨hρI, lt_of_le_of_lt (hanti b hb.1 ρ hρI hρ.1) hb.2⟩
  · exact (hIoc.measurableSet.compl).inter (MeasurableSet.const _)
theorem meas_sInf_family (P : ℝ → ℝ → Prop) (hP : ∀ ρ ρ' x, ρ ≤ ρ' → P ρ' x → P ρ x) :
    Measurable (fun ρ => sInf {x | P ρ x}) := by
  have h := meas_sSup_family (fun ρ x => P ρ (-x)) (fun ρ ρ' x h1 h2 => hP ρ ρ' (-x) h1 h2)
  have : (fun ρ => sInf {x | P ρ x}) = fun ρ => -sSup {x | P ρ (-x)} := by
    funext ρ; rw [Real.sInf_def]; rfl
  rw [this]; exact h.neg
theorem iInter_Ici (s : ℝ) : ⋂ n : ℕ, Ici (s - 1 / ((n : ℝ) + 1)) = Ici s := by
  ext x
  simp only [mem_iInter, mem_Ici]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := h n
    linarith
  · intro h n
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
theorem iInter_Iic (s : ℝ) : ⋂ n : ℕ, Iic (s + 1 / ((n : ℝ) + 1)) = Iic s := by
  ext x
  simp only [mem_iInter, mem_Iic]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := h n
    linarith
  · intro h n
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
theorem real_Ici_ge (F : Measure ℝ) [IsFiniteMeasure F] (s ρ : ℝ)
    (h : ∀ n : ℕ, ρ ≤ F.real (Ici (s - 1 / ((n : ℝ) + 1)))) : ρ ≤ F.real (Ici s) := by
  have hanti : Antitone fun n : ℕ => Ici (s - 1 / ((n : ℝ) + 1)) := by
    intro n m hnm
    apply Ici_subset_Ici.mpr
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ici.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [iInter_Ici] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top F (Ici s))).comp ht
  exact ge_of_tendsto' ht' fun n => h n
theorem real_Iic_ge (F : Measure ℝ) [IsFiniteMeasure F] (s ρ : ℝ)
    (h : ∀ n : ℕ, ρ ≤ F.real (Iic (s + 1 / ((n : ℝ) + 1)))) : ρ ≤ F.real (Iic s) := by
  have hanti : Antitone fun n : ℕ => Iic (s + 1 / ((n : ℝ) + 1)) := by
    intro n m hnm
    apply Iic_subset_Iic.mpr
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Iic.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [iInter_Iic] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top F (Iic s))).comp ht
  exact ge_of_tendsto' ht' fun n => h n
theorem exists_Ici_gt (F : Measure ℝ) [IsProbabilityMeasure F] (ρ : ℝ) (hρ : ρ < 1) :
    ∃ x : ℝ, ρ ≤ F.real (Ici x) := by
  have hmono : Monotone fun n : ℕ => Ici (-(n : ℝ)) := by
    intro n m h; apply Ici_subset_Ici.mpr; have : (n : ℝ) ≤ m := by exact_mod_cast h
    linarith
  have ht := tendsto_measure_iUnion_atTop (μ := F) hmono
  have hU : ⋃ n : ℕ, Ici (-(n : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_Ici, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (-x); exact ⟨n, by linarith⟩
  rw [hU, measure_univ] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  simp only [ENNReal.toReal_one] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (lt_mem_nhds hρ)).exists
  exact ⟨-(n : ℝ), hn.le⟩
theorem exists_Ici_lt (F : Measure ℝ) [IsProbabilityMeasure F] (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ x : ℝ, F.real (Ici x) < ρ := by
  have hanti : Antitone fun n : ℕ => Ici ((n : ℝ)) := by
    intro n m h; apply Ici_subset_Ici.mpr; exact_mod_cast h
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ici.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have hU : ⋂ n : ℕ, Ici ((n : ℝ)) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, hn⟩
  rw [hU, measure_empty] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simp only [ENNReal.toReal_zero] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hρ)).exists
  exact ⟨n, hn⟩
theorem exists_Iic_gt (F : Measure ℝ) [IsProbabilityMeasure F] (ρ : ℝ) (hρ : ρ < 1) :
    ∃ x : ℝ, ρ ≤ F.real (Iic x) := by
  have hmono : Monotone fun n : ℕ => Iic ((n : ℝ)) := by
    intro n m h; apply Iic_subset_Iic.mpr; exact_mod_cast h
  have ht := tendsto_measure_iUnion_atTop (μ := F) hmono
  have hU : ⋃ n : ℕ, Iic ((n : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x
  rw [hU, measure_univ] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  simp only [ENNReal.toReal_one] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (lt_mem_nhds hρ)).exists
  exact ⟨n, hn.le⟩
theorem exists_Iic_lt (F : Measure ℝ) [IsProbabilityMeasure F] (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ x : ℝ, F.real (Iic x) < ρ := by
  have hanti : Antitone fun n : ℕ => Iic (-(n : ℝ)) := by
    intro n m h; apply Iic_subset_Iic.mpr; have : (n : ℝ) ≤ m := by exact_mod_cast h
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Iic.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have hU : ⋂ n : ℕ, Iic (-(n : ℝ)) = ∅ := by
    ext x; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact ⟨n, by linarith⟩
  rw [hU, measure_empty] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simp only [ENNReal.toReal_zero] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hρ)).exists
  exact ⟨-(n : ℝ), hn⟩
theorem bq_ge_iff (F : Measure ℝ) [IsProbabilityMeasure F] {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) : x ≤ buyerQuantile F ρ ↔ ρ ≤ F.real (Ici x) := by
  set S := {x : ℝ | ρ ≤ F.real (Ici x)} with hS
  have hne : S.Nonempty := exists_Ici_gt F ρ hρ.2
  have hbdd : BddAbove S := by
    obtain ⟨y, hy⟩ := exists_Ici_lt F ρ hρ.1
    refine ⟨y, fun z hz => ?_⟩
    by_contra hzy; push Not at hzy
    have : F.real (Ici z) ≤ F.real (Ici y) := measureReal_mono (Ici_subset_Ici.mpr hzy.le)
    have hz' : ρ ≤ F.real (Ici z) := hz
    linarith
  unfold buyerQuantile
  rw [← hS]
  constructor
  · intro hx
    have hs : ρ ≤ F.real (Ici (sSup S)) := by
      apply real_Ici_ge
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup hne (show sSup S - 1 / ((n : ℝ) + 1) < sSup S by
        linarith)
      exact le_trans (hyS : ρ ≤ F.real (Ici y)) (measureReal_mono (Ici_subset_Ici.mpr hy.le))
    exact le_trans hs (measureReal_mono (Ici_subset_Ici.mpr hx))
  · intro hx; exact le_csSup hbdd hx
theorem sq_le_iff (G : Measure ℝ) [IsProbabilityMeasure G] {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (x : ℝ) : sellerQuantile G σ ≤ x ↔ σ ≤ G.real (Iic x) := by
  set T := {x : ℝ | σ ≤ G.real (Iic x)} with hT
  have hne : T.Nonempty := exists_Iic_gt G σ hσ.2
  have hbdd : BddBelow T := by
    obtain ⟨y, hy⟩ := exists_Iic_lt G σ hσ.1
    refine ⟨y, fun z hz => ?_⟩
    by_contra hzy; push Not at hzy
    have : G.real (Iic z) ≤ G.real (Iic y) := measureReal_mono (Iic_subset_Iic.mpr hzy.le)
    have hz' : σ ≤ G.real (Iic z) := hz
    linarith
  unfold sellerQuantile
  rw [← hT]
  constructor
  · intro hx
    have hs : σ ≤ G.real (Iic (sInf T)) := by
      apply real_Iic_ge
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨y, hyT, hy⟩ := exists_lt_of_csInf_lt hne (show sInf T < sInf T + 1 / ((n : ℝ) + 1) by
        linarith)
      exact le_trans (hyT : σ ≤ G.real (Iic y)) (measureReal_mono (Iic_subset_Iic.mpr hy.le))
    exact le_trans hs (measureReal_mono (Iic_subset_Iic.mpr hx))
  · intro hx; exact csInf_le hbdd hx
end MatchingGFT.TightE.Bridge.AuxB
namespace MatchingGFT.TightE.Bridge
open AuxB
variable {F G : Measure ℝ}
theorem measurable_buyerQuantile (F : Measure ℝ) : Measurable (buyerQuantile F) := by
  have := meas_sSup_family (fun ρ x => ρ ≤ F.real (Ici x)) (fun ρ ρ' x h1 h2 => le_trans h1 h2)
  exact this
theorem measurable_sellerQuantile (G : Measure ℝ) : Measurable (sellerQuantile G) := by
  have := meas_sInf_family (fun ρ x => ρ ≤ G.real (Iic x)) (fun ρ ρ' x h1 h2 => le_trans h1 h2)
  exact this
theorem buyerQuantile_anti (F : Measure ℝ) [IsProbabilityMeasure F] :
    AntitoneOn (buyerQuantile F) (Ioo 0 1) := by
  intro ρ hρ ρ' hρ' h
  rw [bq_ge_iff F hρ]
  exact le_trans h ((bq_ge_iff F hρ' _).mp le_rfl)
theorem sellerQuantile_mono (G : Measure ℝ) [IsProbabilityMeasure G] :
    MonotoneOn (sellerQuantile G) (Ioo 0 1) := by
  intro σ hσ σ' hσ' h
  rw [sq_le_iff G hσ]
  exact le_trans h ((sq_le_iff G hσ' _).mp le_rfl)
theorem buyerQuantile_lc (F : Measure ℝ) [IsProbabilityMeasure F] :
    ∀ ρ ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt (buyerQuantile F) (Iio ρ) ρ := by
  intro ρ hρ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hρ.1] with y hy
    exact lt_of_lt_of_le ha (buyerQuantile_anti F ⟨hy.1, hy.2.trans hρ.2⟩ hρ hy.2.le)
  · have h1 : F.real (Ici b) < ρ := by
      by_contra hc; push Not at hc
      have := (bq_ge_iff F hρ b).mpr hc
      linarith
    have h2 : max (F.real (Ici b)) 0 < ρ := max_lt h1 hρ.1
    filter_upwards [Ioo_mem_nhdsLT h2] with y hy
    have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have hyb : F.real (Ici b) < y := lt_of_le_of_lt (le_max_left _ _) hy.1
    by_contra hc; push Not at hc
    have := (bq_ge_iff F ⟨hy0, hy.2.trans hρ.2⟩ b).mp hc
    linarith
theorem sellerQuantile_lc (G : Measure ℝ) [IsProbabilityMeasure G] :
    ∀ σ ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt (sellerQuantile G) (Iio σ) σ := by
  intro σ hσ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h1 : G.real (Iic a) < σ := by
      by_contra hc; push Not at hc
      have := (sq_le_iff G hσ a).mpr hc
      linarith
    have h2 : max (G.real (Iic a)) 0 < σ := max_lt h1 hσ.1
    filter_upwards [Ioo_mem_nhdsLT h2] with y hy
    have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have hya : G.real (Iic a) < y := lt_of_le_of_lt (le_max_left _ _) hy.1
    by_contra hc; push Not at hc
    have := (sq_le_iff G ⟨hy0, hy.2.trans hσ.2⟩ a).mp hc
    linarith
  · filter_upwards [Ioo_mem_nhdsLT hσ.1] with y hy
    exact lt_of_le_of_lt (sellerQuantile_mono G ⟨hy.1, hy.2.trans hσ.2⟩ hσ hy.2.le) hb
theorem volume_Ioo_inter_Iic (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    volume (Ioo (0 : ℝ) 1 ∩ Iic c) = ENNReal.ofReal c := by
  rcases eq_or_lt_of_le hc1 with h | h
  · subst h
    rw [Set.inter_eq_left.mpr (fun x hx => (mem_Iic.mpr hx.2.le)), Real.volume_Ioo]; simp
  · have : Ioo (0 : ℝ) 1 ∩ Iic c = Ioc 0 c := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, lt_of_le_of_lt h3 h⟩, h3⟩
    rw [this, Real.volume_Ioc, sub_zero]
theorem map_buyerQuantile (F : Measure ℝ) [IsProbabilityMeasure F] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (buyerQuantile F) = F := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [Measure.map_apply (measurable_buyerQuantile F) measurableSet_Ici,
    Measure.restrict_apply (measurable_buyerQuantile F measurableSet_Ici)]
  have : buyerQuantile F ⁻¹' Ici a ∩ Ioo 0 1 = Ioo (0 : ℝ) 1 ∩ Iic (F.real (Ici a)) := by
    ext ρ; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (bq_ge_iff F h2 a).mp h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨(bq_ge_iff F h1 a).mpr h2, h1⟩
  rw [this, volume_Ioo_inter_Iic _ measureReal_nonneg measureReal_le_one, ofReal_measureReal]
theorem map_sellerQuantile (G : Measure ℝ) [IsProbabilityMeasure G] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (sellerQuantile G) = G := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (measurable_sellerQuantile G) measurableSet_Iic,
    Measure.restrict_apply (measurable_sellerQuantile G measurableSet_Iic)]
  have : sellerQuantile G ⁻¹' Iic a ∩ Ioo 0 1 = Ioo (0 : ℝ) 1 ∩ Iic (G.real (Iic a)) := by
    ext ρ; simp only [mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (sq_le_iff G h2 a).mp h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨(sq_le_iff G h1 a).mpr h2, h1⟩
  rw [this, volume_Ioo_inter_Iic _ measureReal_nonneg measureReal_le_one, ofReal_measureReal]
theorem buyerQuantile_nonneg (hF : IsTypeLaw F) : ∀ ρ ∈ Ioo (0 : ℝ) 1, 0 ≤ buyerQuantile F ρ := by
  have := hF.1
  intro ρ hρ
  rw [bq_ge_iff F hρ]
  have h1 : F (Ici 0) = 1 := by
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), hF.2.1, measure_univ]
    simp
  have : F.real (Ici 0) = 1 := by simp [Measure.real, h1]
  rw [this]; exact hρ.2.le
theorem sellerQuantile_nonneg (hG : IsTypeLaw G) : ∀ σ ∈ Ioo (0 : ℝ) 1, 0 ≤ sellerQuantile G σ := by
  have := hG.1
  intro σ hσ
  by_contra hc; push Not at hc
  have h := (sq_le_iff G hσ (sellerQuantile G σ)).mp le_rfl
  have h0 : G.real (Iic (sellerQuantile G σ)) = 0 := by
    have : G (Iic (sellerQuantile G σ)) = 0 :=
      measure_mono_null (Iic_subset_Iio.mpr hc) hG.2.1
    simp [Measure.real, this]
  linarith [hσ.1]
theorem integrableOn_buyerQuantile (hF : IsTypeLaw F) : IntegrableOn (buyerQuantile F) (Ioo 0 1) := by
  have := hF.1
  have h := hF.2.2
  rw [← map_buyerQuantile F] at h
  have := (integrable_map_measure (g := fun x : ℝ => x) (f := buyerQuantile F)
    (measurable_id.aestronglyMeasurable) (measurable_buyerQuantile F).aemeasurable).mp h
  exact this
theorem integrableOn_sellerQuantile (hG : IsTypeLaw G) :
    IntegrableOn (sellerQuantile G) (Ioo 0 1) := by
  have := hG.1
  have h := hG.2.2
  rw [← map_sellerQuantile G] at h
  have := (integrable_map_measure (g := fun x : ℝ => x) (f := sellerQuantile G)
    (measurable_id.aestronglyMeasurable) (measurable_sellerQuantile G).aemeasurable).mp h
  exact this
theorem buyerQuantile_std (hF : IsTypeLaw F) : Hull.Std (buyerQuantile F) := by
  have := hF.1
  exact ⟨buyerQuantile_anti F, buyerQuantile_lc F, integrableOn_buyerQuantile hF⟩
theorem sellerQuantile_std (hG : IsTypeLaw G) : Hull.Std (fun σ => -sellerQuantile G σ) := by
  have := hG.1
  refine ⟨fun a ha b hb h => neg_le_neg (sellerQuantile_mono G ha hb h), fun σ hσ => ?_,
    (integrableOn_sellerQuantile hG).neg⟩
  exact (sellerQuantile_lc G σ hσ).neg
end MatchingGFT.TightE.Bridge
namespace MatchingGFT.TightE.Bridge.AuxB
variable {F G : Measure ℝ}
theorem tendsto_rev (hF : IsTypeLaw F) :
    Tendsto (fun ρ => ρ * buyerQuantile F ρ) (𝓝[<] 1)
      (𝓝 (Function.leftLim (fun ρ => ρ * buyerQuantile F ρ) 1)) := by
  have := hF.1
  have hQ := buyerQuantile_std hF
  have h1 : Tendsto (buyerQuantile F) (𝓝[<] 1) (𝓝 (sInf (buyerQuantile F '' Ioo 0 1))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_left ⟨1/2, by norm_num, by norm_num⟩ hQ.anti
      ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact buyerQuantile_nonneg hF y hy⟩
  have h2 : Tendsto (fun ρ => ρ * buyerQuantile F ρ) (𝓝[<] 1)
      (𝓝 (1 * sInf (buyerQuantile F '' Ioo 0 1))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul h1
  rwa [leftLim_eq_of_tendsto h2]
theorem chord_ext {h : ℝ → ℝ} (hc : ConcaveOn ℝ (Ico 0 1) h) {x z w : ℝ} (hx : 0 ≤ x)
    (hxz : x < z) (hzw : z < w) (hw : w < 1) :
    h w ≤ h z + (h z - h x) / (z - x) * (w - z) := by
  have := hc.slope_anti_adjacent ⟨hx, hxz.trans (hzw.trans hw)⟩ ⟨hx.trans (hxz.trans hzw).le, hw⟩
    hxz hzw
  have hp : 0 < w - z := sub_pos.mpr hzw
  rw [div_le_iff₀ hp] at this
  linarith
noncomputable def ext1 (F : Measure ℝ) (x : ℝ) : ℝ :=
  if x < 1 then Hull.hull (buyerQuantile F) x else Function.leftLim (fun ρ => ρ * buyerQuantile F ρ) 1
theorem ext1_key (hF : IsTypeLaw F) {x z : ℝ} (a b : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (hz : z = a * x + b) :
    a * Hull.hull (buyerQuantile F) x + b * Function.leftLim (fun ρ => ρ * buyerQuantile F ρ) 1 ≤
      Hull.hull (buyerQuantile F) z := by
  set Q := buyerQuantile F
  set h := Hull.hull Q
  set R1 := Function.leftLim (fun ρ => ρ * Q ρ) 1
  have hQ := buyerQuantile_std hF
  have hxz : x < z := by rw [hz]; nlinarith
  have hz1 : z < 1 := by rw [hz]; nlinarith
  set s := (h z - h x) / (z - x)
  have hR : R1 ≤ h z + s * (1 - z) := by
    have hl : Tendsto (fun w => h z + s * (w - z)) (𝓝[<] 1) (𝓝 (h z + s * (1 - z))) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun w => h z + s * (w - z)).tendsto 1)
    refine le_of_tendsto_of_tendsto (tendsto_rev hF) hl ?_
    filter_upwards [Ioo_mem_nhdsLT hz1] with w hw
    have hw0 : 0 < w := lt_of_le_of_lt hx (hxz.trans hw.1)
    have h1 : Hull.curve Q w ≤ h w := Hull.curve_le_hull hQ w ⟨hw0.le, hw.2⟩
    have h2 := chord_ext (Hull.hull_concave hQ) hx hxz hw.1 hw.2
    simp only [Hull.curve, hw0.ne', if_false] at h1
    linarith
  have hxzs : h x = h z - s * (z - x) := by
    have : z - x ≠ 0 := (sub_pos.mpr hxz).ne'
    simp only [s]; field_simp; ring
  have e1 : z - x = b * (1 - x) := by rw [hz]; have : a = 1 - b := by linarith
                                      subst this; ring
  have e2 : 1 - z = a * (1 - x) := by rw [hz]; have : b = 1 - a := by linarith
                                      subst this; ring
  have : a * h x + b * (h z + s * (1 - z)) = h z := by
    rw [hxzs, e1, e2]; have : b = 1 - a := by linarith
    subst this; ring
  nlinarith
theorem ext1_concave (hF : IsTypeLaw F) : ConcaveOn ℝ (Icc 0 1) (ext1 F) := by
  have hQ := buyerQuantile_std hF
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hc := Hull.hull_concave hQ
  by_cases hx1 : x < 1 <;> by_cases hy1 : y < 1
  · have hz1 : a * x + b * y < 1 := by
      rcases eq_or_lt_of_le ha with h | h
      · subst h; simp at hab; subst hab; simpa using hy1
      · nlinarith
    simp only [ext1, hx1, hy1, hz1, if_true]
    have := hc.2 ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ ha hb hab
    simpa [smul_eq_mul] using this
  · have hy' : y = 1 := le_antisymm hy.2 (not_lt.mp hy1)
    subst hy'
    rcases eq_or_lt_of_le hb with h | h
    · subst h; simp at hab; subst hab; simp
    rcases eq_or_lt_of_le ha with h' | h'
    · subst h'; simp at hab; subst hab; simp
    have hz1 : a * x + b * 1 < 1 := by nlinarith
    simp only [ext1, hx1, hz1, lt_irrefl, if_true, if_false]
    exact ext1_key hF a b hx.1 hx1 h' h hab (by ring)
  · have hx' : x = 1 := le_antisymm hx.2 (not_lt.mp hx1)
    subst hx'
    rcases eq_or_lt_of_le hb with h | h
    · subst h; simp at hab; subst hab; simp
    rcases eq_or_lt_of_le ha with h' | h'
    · subst h'; simp at hab; subst hab; simp
    have hz1 : a * 1 + b * y < 1 := by nlinarith
    simp only [ext1, hy1, hz1, lt_irrefl, if_true, if_false]
    have := ext1_key hF b a hy.1 hy1 h h' (by linarith) (by ring : a * 1 + b * y = b * y + a)
    linarith
  · have hx' : x = 1 := le_antisymm hx.2 (not_lt.mp hx1)
    have hy' : y = 1 := le_antisymm hy.2 (not_lt.mp hy1)
    subst hx' hy'
    have : a * 1 + b * 1 = 1 := by linarith
    simp only [ext1, this, lt_irrefl, if_false]
    rw [← add_mul, hab, one_mul]
theorem ext1_ge (hF : IsTypeLaw F) : ∀ z ∈ Icc (0 : ℝ) 1, revCurve F z ≤ ext1 F z := by
  have hQ := buyerQuantile_std hF
  intro z hz
  by_cases hz1 : z < 1
  · have := Hull.curve_le_hull hQ z ⟨hz.1, hz1⟩
    simp only [ext1, hz1, if_true]
    unfold revCurve; unfold Hull.curve at this
    rw [if_neg hz1.ne]; exact this
  · have hz' : z = 1 := le_antisymm hz.2 (not_lt.mp hz1)
    subst hz'
    simp [ext1, revCurve]
theorem revHull_eq (hF : IsTypeLaw F) : ∀ x ∈ Ico (0 : ℝ) 1,
    revHull F x = Hull.hull (buyerQuantile F) x := by
  have hQ := buyerQuantile_std hF
  intro x hx
  have hmem : Hull.hull (buyerQuantile F) x ∈ {y : ℝ | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) g ∧
      (∀ z ∈ Icc (0 : ℝ) 1, revCurve F z ≤ g z) ∧ y = g x} :=
    ⟨ext1 F, ext1_concave hF, ext1_ge hF, by simp [ext1, hx.2]⟩
  unfold revHull
  apply le_antisymm
  · refine csInf_le ⟨revCurve F x, ?_⟩ hmem
    rintro _ ⟨g, _, hg, rfl⟩; exact hg x ⟨hx.1, hx.2.le⟩
  · refine le_csInf ⟨_, hmem⟩ ?_
    rintro _ ⟨g, hgc, hg, rfl⟩
    refine Hull.hull_le hQ (hgc.subset Ico_subset_Icc_self (convex_Ico 0 1)) (fun z hz => ?_) x hx
    have := hg z ⟨hz.1, hz.2.le⟩
    unfold revCurve at this; unfold Hull.curve; rwa [if_neg (ne_of_lt hz.2)] at this
end MatchingGFT.TightE.Bridge.AuxB
namespace MatchingGFT.TightE.Bridge
open AuxB
variable {F G : Measure ℝ}
theorem ironedSlopeBuyer_eq (hF : IsTypeLaw F) :
    ∀ ρ ∈ Ioo (0 : ℝ) 1, ironedSlopeBuyer F ρ = Hull.slope (buyerQuantile F) ρ := by
  intro ρ hρ
  unfold ironedSlopeBuyer Hull.slope
  apply Filter.EventuallyEq.derivWithin_eq
  · filter_upwards [Ioo_mem_nhdsLT hρ.1] with y hy
    exact revHull_eq hF y ⟨hy.1.le, hy.2.trans hρ.2⟩
  · exact revHull_eq hF ρ ⟨hρ.1.le, hρ.2⟩
theorem virtualValue_eq (hF : IsTypeLaw F) (v : ℝ) :
    virtualValue F v = Hull.vfun (buyerQuantile F) v := by
  unfold virtualValue Hull.vfun
  congr 1
  refine Set.image_congr fun ρ hρ => ?_
  rw [ironedSlopeBuyer_eq hF ρ hρ.1]
end MatchingGFT.TightE.Bridge
namespace MatchingGFT.TightE.Bridge.AuxB
variable {F G : Measure ℝ}
theorem ereal_sInf_neg (S : Set EReal) : sInf (Neg.neg '' S) = -sSup S := by
  apply le_antisymm
  · rw [EReal.le_neg]
    refine sSup_le fun s hs => ?_
    rw [EReal.le_neg]
    exact sInf_le ⟨s, hs, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    exact EReal.neg_le_neg_iff.mpr (le_sSup hs)
theorem tendsto_cost (hG : IsTypeLaw G) :
    Tendsto (fun σ => ((σ * sellerQuantile G σ : ℝ) : EReal)) (𝓝[<] 1)
      (𝓝 (Function.leftLim (fun σ => ((σ * sellerQuantile G σ : ℝ) : EReal)) 1)) := by
  have := hG.1
  have hmono : MonotoneOn (fun σ => ((σ * sellerQuantile G σ : ℝ) : EReal)) (Ioo 0 1) := by
    intro a ha b hb hab
    simp only
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul hab (sellerQuantile_mono G ha hb hab)
      (sellerQuantile_nonneg hG a ha) hb.1.le)
  have h := MonotoneOn.tendsto_nhdsWithin_Ioo_left (⟨1/2, by norm_num, by norm_num⟩ :
    (Ioo (0 : ℝ) 1).Nonempty) hmono (OrderTop.bddAbove _)
  rwa [leftLim_eq_of_tendsto h]
theorem zero_le_costCurve (hG : IsTypeLaw G) : ∀ z ∈ Icc (0 : ℝ) 1,
    ((0 : ℝ) : EReal) ≤ costCurve G z := by
  intro z hz
  unfold costCurve
  by_cases h0 : z = 0
  · simp [h0]
  by_cases h1 : z = 1
  · subst h1
    simp only [one_ne_zero, if_false, if_true]
    refine ge_of_tendsto (tendsto_cost hG) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with w hw
    exact EReal.coe_le_coe_iff.mpr (mul_nonneg hw.1.le (sellerQuantile_nonneg hG w hw))
  · simp only [h0, h1, if_false]
    exact EReal.coe_le_coe_iff.mpr
      (mul_nonneg hz.1 (sellerQuantile_nonneg hG z ⟨lt_of_le_of_ne hz.1 (Ne.symm h0),
        lt_of_le_of_ne hz.2 h1⟩))
theorem costHull_eq (hG : IsTypeLaw G) : ∀ x ∈ Ico (0 : ℝ) 1,
    costHull G x = -Hull.hull (fun σ => -sellerQuantile G σ) x := by
  have hQ := sellerQuantile_std hG
  set Q' : ℝ → ℝ := fun σ => -sellerQuantile G σ with hQ'def
  set k : ℝ → ℝ := fun z => -Hull.hull Q' z with hkdef
  have hk : ConvexOn ℝ (Ico 0 1) k := (Hull.hull_concave hQ).neg
  have hk0 : k 0 ≤ 0 := by
    have := Hull.curve_le_hull hQ 0 ⟨le_rfl, by norm_num⟩
    simp only [Hull.curve, if_true] at this
    simp only [hkdef]; linarith
  have hkz : ∀ z ∈ Ioo (0 : ℝ) 1, k z ≤ z * sellerQuantile G z := by
    intro z hz
    have := Hull.curve_le_hull hQ z ⟨hz.1.le, hz.2⟩
    simp only [Hull.curve, hz.1.ne', if_false, hQ'def] at this
    simp only [hkdef, hQ'def]; linarith
  intro x hx
  unfold costHull
  apply le_antisymm
  · refine csSup_le ⟨0, fun _ => 0, convexOn_const 0 (convex_Icc 0 1),
      fun z hz => zero_le_costCurve hG z hz, rfl⟩ ?_
    rintro _ ⟨g, hgc, hg, rfl⟩
    have hmaj : ∀ z ∈ Ico (0 : ℝ) 1, Hull.curve Q' z ≤ (fun z => -g z) z := by
      intro z hz
      have := hg z ⟨hz.1, hz.2.le⟩
      unfold costCurve at this
      by_cases h0 : z = 0
      · simp only [h0, if_true] at this ⊢
        simp only [Hull.curve, if_true]
        have := EReal.coe_le_coe_iff.mp (by simpa using this : ((g 0 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal))
        linarith
      · simp only [h0, ne_of_lt hz.2, if_false] at this
        have := EReal.coe_le_coe_iff.mp this
        simp only [Hull.curve, h0, if_false, hQ'def]
        linarith
    have := Hull.hull_le hQ (hgc.neg.subset Ico_subset_Icc_self (convex_Ico 0 1)) hmaj x hx
    simp only [Pi.neg_apply] at this
    linarith
  · 
    set c : ℝ := (x + 1) / 2 with hc
    have hxc : x < c := by rw [hc]; linarith [hx.2]
    have hc1 : c < 1 := by rw [hc]; linarith [hx.2]
    have hc0 : 0 < c := lt_of_le_of_lt hx.1 hxc
    set S := (fun z => (k c - k z) / (c - z)) '' Ico 0 c with hS
    have hslope : ∀ z ∈ Ico (0 : ℝ) c, ∀ w ∈ Ioo c 1, (k c - k z) / (c - z) ≤ (k w - k c) / (w - c) :=
      fun z hz w hw => hk.slope_mono_adjacent ⟨hz.1, hz.2.trans hc1⟩ ⟨hc0.le.trans hw.1.le, hw.2⟩
        hz.2 hw.1
    have hSne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hc0⟩, rfl⟩
    have hw0 : (c + 1) / 2 ∈ Ioo c 1 := ⟨by linarith, by linarith⟩
    have hSbdd : BddAbove S := ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact hslope z hz _ hw0⟩
    set s := sSup S with hsdef
    have hs_le : ∀ w ∈ Ioo c 1, s ≤ (k w - k c) / (w - c) :=
      fun w hw => csSup_le hSne (by rintro _ ⟨z, hz, rfl⟩; exact hslope z hz w hw)
    have hs_ge : ∀ z ∈ Ico (0 : ℝ) c, (k c - k z) / (c - z) ≤ s :=
      fun z hz => le_csSup hSbdd ⟨z, hz, rfl⟩
    set g : ℝ → ℝ := fun z => if z ≤ c then k z else k c + s * (z - c) with hgdef
    have gk : ∀ w, w ≤ c → g w = k w := fun w hw => by simp [hgdef, hw]
    have gl : ∀ w, c ≤ w → g w = k c + s * (w - c) := by
      intro w hw
      by_cases h : w ≤ c
      · have : w = c := le_antisymm h hw
        subst this; simp [hgdef]
      · simp [hgdef, h]
    have hline_le : ∀ w ∈ Ioo c 1, k c + s * (w - c) ≤ k w := by
      intro w hw
      have h1 := hs_le w hw
      have hp : 0 < w - c := sub_pos.mpr hw.1
      rw [le_div_iff₀ hp] at h1
      linarith
    have hgconv : ConvexOn ℝ (Icc 0 1) g := by
      refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_Icc 0 1, ?_⟩
      intro p q r hp hr hpq hqr
      by_cases hrc : r ≤ c
      · rw [gk p (hpq.le.trans (hqr.le.trans hrc)), gk q (hqr.le.trans hrc), gk r hrc]
        exact hk.slope_mono_adjacent ⟨hp.1, hpq.trans (hqr.trans (lt_of_le_of_lt hrc hc1))⟩
          ⟨hp.1.trans (hpq.trans hqr).le, lt_of_le_of_lt hrc hc1⟩ hpq hqr
      push Not at hrc
      by_cases hcp : c ≤ p
      · rw [gl p hcp, gl q (hcp.trans hpq.le), gl r (hcp.trans (hpq.trans hqr).le)]
        have e1 : (k c + s * (q - c) - (k c + s * (p - c))) / (q - p) = s := by
          rw [div_eq_iff (sub_pos.mpr hpq).ne']; ring
        have e2 : (k c + s * (r - c) - (k c + s * (q - c))) / (r - q) = s := by
          rw [div_eq_iff (sub_pos.mpr hqr).ne']; ring
        rw [e1, e2]
      push Not at hcp
      have hpI : p ∈ Ico (0 : ℝ) c := ⟨hp.1, hcp⟩
      by_cases hqc : q ≤ c
      · rw [gk p hcp.le, gk q hqc, gl r hrc.le]
        set A := (k q - k p) / (q - p)
        rcases eq_or_lt_of_le hqc with hqe | hqlt
        · subst hqe
          have hA : A ≤ s := hs_ge p hpI
          have e2 : (k c + s * (r - c) - k c) / (r - c) = s := by
            rw [div_eq_iff (sub_pos.mpr hqr).ne']; ring
          rw [e2]; exact hA
        · have hB : A ≤ (k c - k q) / (c - q) :=
            hk.slope_mono_adjacent ⟨hp.1, hcp.trans hc1⟩ ⟨hc0.le, hc1⟩ hpq hqlt
          have hBs := hs_ge q ⟨hp.1.trans hpq.le, hqlt⟩
          set Bv := (k c - k q) / (c - q)
          have hBe : k c - k q = Bv * (c - q) := by
            simp only [Bv]; field_simp
          rw [le_div_iff₀ (sub_pos.mpr hqr)]
          have h1 : A * (c - q) ≤ Bv * (c - q) := mul_le_mul_of_nonneg_right hB (sub_pos.mpr hqlt).le
          have h2 : A * (r - c) ≤ s * (r - c) :=
            mul_le_mul_of_nonneg_right (hB.trans hBs) (sub_pos.mpr hrc).le
          nlinarith
      · push Not at hqc
        rw [gk p hcp.le, gl q hqc.le, gl r hrc.le]
        have e2 : (k c + s * (r - c) - (k c + s * (q - c))) / (r - q) = s := by
          rw [div_eq_iff (sub_pos.mpr hqr).ne']; ring
        rw [e2]
        have hB' := hs_ge p hpI
        set Bv := (k c - k p) / (c - p)
        have hBe : k c - k p = Bv * (c - p) := by
          simp only [Bv]; field_simp
        rw [div_le_iff₀ (sub_pos.mpr hpq)]
        have h1 : Bv * (c - p) ≤ s * (c - p) := mul_le_mul_of_nonneg_right hB' (sub_pos.mpr hcp).le
        nlinarith
    have hgmin : ∀ z ∈ Icc (0 : ℝ) 1, ((g z : ℝ) : EReal) ≤ costCurve G z := by
      intro z hz
      unfold costCurve
      by_cases h0 : z = 0
      · subst h0
        simp only [if_true]
        rw [gk 0 hc0.le]; exact_mod_cast hk0
      by_cases h1 : z = 1
      · subst h1
        simp only [one_ne_zero, if_false, if_true]
        rw [gl 1 hc1.le]
        have hl : Tendsto (fun w => ((k c + s * (w - c) : ℝ) : EReal)) (𝓝[<] 1)
            (𝓝 ((k c + s * (1 - c) : ℝ) : EReal)) :=
          tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_coe_real_ereal.comp (by fun_prop : Continuous fun w => k c + s * (w - c))).tendsto 1)
        refine le_of_tendsto_of_tendsto hl (tendsto_cost hG) ?_
        filter_upwards [Ioo_mem_nhdsLT hc1] with w hw
        exact EReal.coe_le_coe_iff.mpr ((hline_le w hw).trans (hkz w ⟨hc0.trans hw.1, hw.2⟩))
      simp only [h0, h1, if_false]
      have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hz.1 (Ne.symm h0), lt_of_le_of_ne hz.2 h1⟩
      apply EReal.coe_le_coe_iff.mpr
      by_cases hzc : z ≤ c
      · rw [gk z hzc]; exact hkz z hz'
      · push Not at hzc
        rw [gl z hzc.le]; exact (hline_le z ⟨hzc, hz'.2⟩).trans (hkz z hz')
    refine le_csSup ⟨if x = 0 then 0 else x * sellerQuantile G x, ?_⟩ ⟨g, hgconv, hgmin, ?_⟩
    · rintro _ ⟨g', _, hg', rfl⟩
      have := hg' x ⟨hx.1, hx.2.le⟩
      unfold costCurve at this
      by_cases h0 : x = 0
      · simp only [h0, if_true] at this ⊢
        exact_mod_cast this
      · simp only [h0, ne_of_lt hx.2, if_false] at this ⊢
        exact_mod_cast this
    · rw [gk x hxc.le]
end MatchingGFT.TightE.Bridge.AuxB
namespace MatchingGFT.TightE.Bridge
open AuxB
variable {F G : Measure ℝ}
theorem ironedSlopeSeller_eq (hG : IsTypeLaw G) :
    ∀ σ ∈ Ioo (0 : ℝ) 1,
      ironedSlopeSeller G σ = -Hull.slope (fun σ => -sellerQuantile G σ) σ := by
  intro σ hσ
  unfold ironedSlopeSeller Hull.slope
  rw [← derivWithin.neg]
  apply Filter.EventuallyEq.derivWithin_eq
  · filter_upwards [Ioo_mem_nhdsLT hσ.1] with y hy
    exact costHull_eq hG y ⟨hy.1.le, hy.2.trans hσ.2⟩
  · exact costHull_eq hG σ ⟨hσ.1.le, hσ.2⟩
theorem virtualCost_eq (hG : IsTypeLaw G) (c : ℝ) :
    virtualCost G c = -Hull.vfun (fun σ => -sellerQuantile G σ) (-c) := by
  unfold virtualCost Hull.vfun
  rw [← ereal_sInf_neg, Set.image_image]
  have hset : {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ -sellerQuantile G ρ ≤ -c} =
      {σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ c ≤ sellerQuantile G σ} := by
    ext ρ; simp
  rw [hset]
  congr 1
  refine Set.image_congr fun σ hσ => ?_
  rw [ironedSlopeSeller_eq hG σ hσ.1, EReal.coe_neg]
end MatchingGFT.TightE.Bridge

end

section

open MeasureTheory Set
open scoped Pointwise
namespace MatchingGFT.TightE.VV
variable {F G : Measure ℝ}
theorem virtualValue_le (hF : IsTypeLaw F) (v : ℝ) : virtualValue F v ≤ (v : EReal) := by
  rw [Bridge.virtualValue_eq hF]; exact Hull.vfun_le (Bridge.buyerQuantile_std hF) v
theorem le_virtualCost (hG : IsTypeLaw G) (c : ℝ) : (c : EReal) ≤ virtualCost G c := by
  rw [Bridge.virtualCost_eq hG, EReal.le_neg]
  have := Hull.vfun_le (Bridge.sellerQuantile_std hG) (-c)
  simpa using this
theorem virtualValue_mono (F : Measure ℝ) : Monotone (virtualValue F) := by
  intro a b hab
  unfold virtualValue
  exact sSup_le_sSup (Set.image_mono fun ρ hρ => ⟨hρ.1, hρ.2.trans hab⟩)
theorem virtualCost_mono (G : Measure ℝ) : Monotone (virtualCost G) := by
  intro a b hab
  unfold virtualCost
  exact sInf_le_sInf (Set.image_mono fun ρ hρ => ⟨hρ.1, hab.trans hρ.2⟩)
theorem measurable_virtualValue (F : Measure ℝ) : Measurable (virtualValue F) :=
  (virtualValue_mono F).measurable
theorem measurable_virtualCost (G : Measure ℝ) : Measurable (virtualCost G) :=
  (virtualCost_mono G).measurable
theorem virtualValue_quantile_ne_bot (hF : IsTypeLaw F) :
    ∀ ρ ∈ Ioo (0 : ℝ) 1, virtualValue F (buyerQuantile F ρ) ≠ ⊥ := by
  intro ρ hρ h
  rw [Bridge.virtualValue_eq hF] at h
  have := Hull.slope_le_vfun (Bridge.buyerQuantile_std hF) ρ hρ
  rw [h, le_bot_iff] at this
  exact EReal.coe_ne_bot _ this
theorem virtualCost_quantile_ne_top (hG : IsTypeLaw G) :
    ∀ σ ∈ Ioo (0 : ℝ) 1, virtualCost G (sellerQuantile G σ) ≠ ⊤ := by
  intro σ hσ h
  rw [Bridge.virtualCost_eq hG] at h
  have := Hull.slope_le_vfun (Bridge.sellerQuantile_std hG) σ hσ
  have h' : Hull.vfun (fun σ => -sellerQuantile G σ) (-sellerQuantile G σ) = ⊥ := by
    rw [← EReal.neg_eq_top_iff]; exact h
  rw [h', le_bot_iff] at this
  exact EReal.coe_ne_bot _ this
theorem revenue_le (hF : IsTypeLaw F) : ∀ x ∈ Ioo (0 : ℝ) 1,
    IntegrableOn (fun ρ => (virtualValue F (buyerQuantile F ρ)).toReal) (Ioc 0 x) ∧
    x * buyerQuantile F x ≤ ∫ ρ in (0 : ℝ)..x, (virtualValue F (buyerQuantile F ρ)).toReal := by
  intro x hx
  have hQ := Bridge.buyerQuantile_std hF
  obtain ⟨hint, heq⟩ := Hull.hull_eq_integral hQ x ⟨hx.1.le, hx.2⟩
  have hsub : Ioc 0 x ⊆ Ioo (0 : ℝ) 1 := fun y hy => ⟨hy.1, hy.2.trans_lt hx.2⟩
  have hae : (fun ρ => (virtualValue F (buyerQuantile F ρ)).toReal) =ᵐ[volume.restrict (Ioc 0 x)]
      Hull.slope (buyerQuantile F) := by
    have h2 : ∀ᵐ ρ ∂(volume.restrict (Ioc (0 : ℝ) x)),
        Hull.vfun (buyerQuantile F) (buyerQuantile F ρ) = ((Hull.slope (buyerQuantile F) ρ : ℝ) : EReal) :=
      ae_restrict_of_ae_restrict_of_subset hsub (Hull.vfun_ae hQ)
    filter_upwards [h2] with ρ hρ
    rw [Bridge.virtualValue_eq hF, hρ, EReal.toReal_coe]
  refine ⟨hint.congr hae.symm, ?_⟩
  have hc := Hull.curve_le_hull hQ x ⟨hx.1.le, hx.2⟩
  simp only [Hull.curve, hx.1.ne', if_false] at hc
  rw [intervalIntegral.integral_of_le hx.1.le, integral_congr_ae hae,
    ← intervalIntegral.integral_of_le hx.1.le, ← heq]
  exact hc
theorem cost_ge (hG : IsTypeLaw G) : ∀ y ∈ Ioo (0 : ℝ) 1,
    IntegrableOn (fun σ => (virtualCost G (sellerQuantile G σ)).toReal) (Ioc 0 y) ∧
    ∫ σ in (0 : ℝ)..y, (virtualCost G (sellerQuantile G σ)).toReal ≤ y * sellerQuantile G y := by
  intro y hy
  have hQ := Bridge.sellerQuantile_std hG
  obtain ⟨hint, heq⟩ := Hull.hull_eq_integral hQ y ⟨hy.1.le, hy.2⟩
  have hsub : Ioc 0 y ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨hz.1, hz.2.trans_lt hy.2⟩
  have hae : (fun σ => (virtualCost G (sellerQuantile G σ)).toReal) =ᵐ[volume.restrict (Ioc 0 y)]
      fun σ => -Hull.slope (fun σ => -sellerQuantile G σ) σ := by
    have h2 : ∀ᵐ σ ∂(volume.restrict (Ioc (0 : ℝ) y)),
        Hull.vfun (fun σ => -sellerQuantile G σ) (-sellerQuantile G σ) =
          ((Hull.slope (fun σ => -sellerQuantile G σ) σ : ℝ) : EReal) :=
      ae_restrict_of_ae_restrict_of_subset hsub (Hull.vfun_ae hQ)
    filter_upwards [h2] with σ hσ
    rw [Bridge.virtualCost_eq hG, hσ, ← EReal.coe_neg, EReal.toReal_coe]
  refine ⟨hint.neg.congr hae.symm, ?_⟩
  have hc := Hull.curve_le_hull hQ y ⟨hy.1.le, hy.2⟩
  simp only [Hull.curve, hy.1.ne', if_false] at hc
  rw [intervalIntegral.integral_of_le hy.1.le, integral_congr_ae hae, integral_neg,
    ← intervalIntegral.integral_of_le hy.1.le, ← heq]
  linarith
theorem payment_buyer (hF : IsTypeLaw F) (A : Set ℝ) (hA0 : A ⊆ Ici 0)
    (hup : ∀ x ∈ A, ∀ y, x ≤ y → y ∈ A)
    (hinv : ∀ x y, 0 ≤ x → 0 ≤ y → virtualValue F x = virtualValue F y → (x ∈ A ↔ y ∈ A))
    (hbot : ∀ x ∈ A, virtualValue F x ≠ ⊥) :
    Integrable (A.indicator fun v => (virtualValue F v).toReal) F ∧
    ∫ v, A.indicator (fun v => (virtualValue F v).toReal) v ∂F ≤ sInf A * F.real A := by
  have hQ := Bridge.buyerQuantile_std hF
  have hnn := Bridge.buyerQuantile_nonneg hF
  have hQm := Bridge.measurable_buyerQuantile F
  have : IsProbabilityMeasure F := hF.1
  have hAm : MeasurableSet A :=
    Set.OrdConnected.measurableSet ⟨fun x hx _ _ z hz => hup x hx z hz.1⟩
  obtain ⟨hI, hle⟩ := Hull.payment hQ A (fun x hx y hxy _ => hup x hx y hxy)
    (fun x y ⟨ρ, hρ, hx⟩ ⟨ρ', hρ', hy⟩ _ _ hxy => by
      rw [← Bridge.virtualValue_eq hF, ← Bridge.virtualValue_eq hF] at hxy
      exact hinv x y ((hnn ρ hρ).trans hx) ((hnn ρ' hρ').trans hy) hxy)
    (fun x hx => by rw [← Bridge.virtualValue_eq hF]; exact hbot x hx)
    ⟨0, fun x hx => hA0 hx⟩
  have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (buyerQuantile F) = F :=
    Bridge.map_buyerQuantile F
  have hJ : MeasurableSet (buyerQuantile F ⁻¹' A) := hQm hAm
  have hIJ : {ρ | ρ ∈ Ioo (0 : ℝ) 1 ∧ buyerQuantile F ρ ∈ A} = buyerQuantile F ⁻¹' A ∩ Ioo 0 1 := by
    ext ρ; simp [and_comm]
  rw [hIJ] at hI hle
  have hgm : Measurable fun v => (virtualValue F v).toReal := (measurable_virtualValue F).ereal_toReal
  have hcomp : (fun ρ => A.indicator (fun v => (virtualValue F v).toReal) (buyerQuantile F ρ))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (buyerQuantile F ⁻¹' A).indicator (Hull.slope (buyerQuantile F)) := by
    filter_upwards [Hull.vfun_ae hQ] with ρ hρ
    by_cases h : buyerQuantile F ρ ∈ A
    · have hJρ : ρ ∈ buyerQuantile F ⁻¹' A := h
      rw [indicator_of_mem h, indicator_of_mem hJρ, Bridge.virtualValue_eq hF, hρ, EReal.toReal_coe]
    · have hJρ : ρ ∉ buyerQuantile F ⁻¹' A := h
      rw [indicator_of_notMem h, indicator_of_notMem hJρ]
  have hint_slope : Integrable ((buyerQuantile F ⁻¹' A).indicator (Hull.slope (buyerQuantile F)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [integrable_indicator_iff hJ]
    unfold IntegrableOn; rw [Measure.restrict_restrict hJ]; exact hI
  have hreal : F.real A = (volume (buyerQuantile F ⁻¹' A ∩ Ioo 0 1)).toReal := by
    nth_rewrite 1 [← hmap]
    rw [Measure.real, Measure.map_apply hQm hAm, Measure.restrict_apply hJ]
  have e1 := integrable_map_measure (μ := volume.restrict (Ioo (0 : ℝ) 1)) (f := buyerQuantile F)
    (hgm.indicator hAm).aestronglyMeasurable hQm.aemeasurable
  have e2 := integral_map (μ := volume.restrict (Ioo (0 : ℝ) 1)) hQm.aemeasurable
    (hgm.indicator hAm).aestronglyMeasurable
  rw [hmap] at e1 e2
  refine ⟨e1.2 (hint_slope.congr hcomp.symm), ?_⟩
  rw [hreal, e2, integral_congr_ae hcomp, integral_indicator hJ, Measure.restrict_restrict hJ]
  exact hle
theorem payment_seller (hG : IsTypeLaw G) (B : Set ℝ) (hB0 : B ⊆ Ici 0)
    (hdown : ∀ x ∈ B, ∀ y, 0 ≤ y → y ≤ x → y ∈ B)
    (hinv : ∀ x y, 0 ≤ x → 0 ≤ y → virtualCost G x = virtualCost G y → (x ∈ B ↔ y ∈ B))
    (htop : ∀ x ∈ B, virtualCost G x ≠ ⊤) (hbdd : BddAbove B) :
    Integrable (B.indicator fun c => (virtualCost G c).toReal) G ∧
    sSup B * G.real B ≤ ∫ c, B.indicator (fun c => (virtualCost G c).toReal) c ∂G := by
  have hQ := Bridge.sellerQuantile_std hG
  have hnn := Bridge.sellerQuantile_nonneg hG
  have hQm := Bridge.measurable_sellerQuantile G
  have : IsProbabilityMeasure G := hG.1
  have hBm : MeasurableSet B :=
    Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => hdown y hy z ((hB0 hx).trans hz.1) hz.2⟩
  obtain ⟨hI, hle⟩ := Hull.payment hQ (-B)
    (fun x hx y hxy ⟨ρ, hρ, hy⟩ => by
      have hy' : y ≤ -sellerQuantile G ρ := hy
      have := hnn ρ hρ
      rw [Set.mem_neg] at hx ⊢
      exact hdown (-x) hx (-y) (by linarith) (by linarith))
    (fun x y _ _ ⟨ρ, hρ, hx⟩ ⟨ρ', hρ', hy⟩ hxy => by
      have hx' : x ≤ -sellerQuantile G ρ := hx
      have hy' : y ≤ -sellerQuantile G ρ' := hy
      have := hnn ρ hρ
      have := hnn ρ' hρ'
      simp only [Set.mem_neg]
      apply hinv (-x) (-y) (by linarith) (by linarith)
      rw [Bridge.virtualCost_eq hG, Bridge.virtualCost_eq hG, neg_neg, neg_neg, hxy])
    (fun x hx h => by
      rw [Set.mem_neg] at hx
      apply htop _ hx
      rw [Bridge.virtualCost_eq hG, neg_neg, h, EReal.neg_bot])
    (bddBelow_neg.2 hbdd)
  have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (sellerQuantile G) = G :=
    Bridge.map_sellerQuantile G
  have hJ : MeasurableSet (sellerQuantile G ⁻¹' B) := hQm hBm
  have hIJ : {ρ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (fun σ => -sellerQuantile G σ) ρ ∈ -B} =
      sellerQuantile G ⁻¹' B ∩ Ioo 0 1 := by
    ext ρ; simp [and_comm]
  rw [hIJ, Real.sInf_neg] at hle
  rw [hIJ] at hI
  have hgm : Measurable fun c => (virtualCost G c).toReal := (measurable_virtualCost G).ereal_toReal
  have hcomp : (fun σ => B.indicator (fun c => (virtualCost G c).toReal) (sellerQuantile G σ))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (sellerQuantile G ⁻¹' B).indicator (fun σ => -Hull.slope (fun σ => -sellerQuantile G σ) σ) := by
    filter_upwards [Hull.vfun_ae hQ] with σ hσ
    by_cases h : sellerQuantile G σ ∈ B
    · have hJσ : σ ∈ sellerQuantile G ⁻¹' B := h
      rw [indicator_of_mem h, indicator_of_mem hJσ, Bridge.virtualCost_eq hG]
      have hσ' : Hull.vfun (fun σ => -sellerQuantile G σ) (-sellerQuantile G σ) =
          ((Hull.slope (fun σ => -sellerQuantile G σ) σ : ℝ) : EReal) := hσ
      rw [hσ', ← EReal.coe_neg, EReal.toReal_coe]
    · have hJσ : σ ∉ sellerQuantile G ⁻¹' B := h
      rw [indicator_of_notMem h, indicator_of_notMem hJσ]
  have hint_slope : Integrable ((sellerQuantile G ⁻¹' B).indicator
      (fun σ => -Hull.slope (fun σ => -sellerQuantile G σ) σ)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [integrable_indicator_iff hJ]
    unfold IntegrableOn; rw [Measure.restrict_restrict hJ]; exact hI.neg
  have hreal : G.real B = (volume (sellerQuantile G ⁻¹' B ∩ Ioo 0 1)).toReal := by
    nth_rewrite 1 [← hmap]
    rw [Measure.real, Measure.map_apply hQm hBm, Measure.restrict_apply hJ]
  have e1 := integrable_map_measure (μ := volume.restrict (Ioo (0 : ℝ) 1)) (f := sellerQuantile G)
    (hgm.indicator hBm).aestronglyMeasurable hQm.aemeasurable
  have e2 := integral_map (μ := volume.restrict (Ioo (0 : ℝ) 1)) hQm.aemeasurable
    (hgm.indicator hBm).aestronglyMeasurable
  rw [hmap] at e1 e2
  refine ⟨e1.2 (hint_slope.congr hcomp.symm), ?_⟩
  rw [hreal, e2, integral_congr_ae hcomp, integral_indicator hJ, Measure.restrict_restrict hJ,
    integral_neg]
  linarith
end MatchingGFT.TightE.VV

end

section

open MeasureTheory Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace MatchingGFT.TightE.Comb
variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
variable (m : Market B S) (rank : Finset (B × S) → ℕ)
namespace AuxC
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
theorem add_ne_top' {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp_all
  all_goals (rw [← EReal.coe_add]; exact EReal.coe_ne_top _)
theorem sum_ne_top {ι : Type*} (s : Finset ι) (f : ι → EReal) (h : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_ne_top' (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum_shift {ι α : Type*} [AddCommMonoid α] [DecidableEq ι] (M : Finset ι) (p : ι → Prop)
    (huniq : ∀ e ∈ M, ∀ e' ∈ M, p e → p e' → e = e') (w w' : ι → α) (d : α)
    (hw : ∀ e ∈ M, ¬ p e → w' e = w e) (hw' : ∀ e ∈ M, p e → w' e = w e + d) :
    ((∃ e ∈ M, p e) → ∑ e ∈ M, w' e = (∑ e ∈ M, w e) + d) ∧
    ((¬ ∃ e ∈ M, p e) → ∑ e ∈ M, w' e = ∑ e ∈ M, w e) := by
  constructor
  · rintro ⟨e0, he0, hp0⟩
    have hM : M = insert e0 (M.erase e0) := (Finset.insert_erase he0).symm
    have hrest : ∀ e ∈ M.erase e0, ¬ p e := by
      intro e he hpe
      exact (Finset.ne_of_mem_erase he) (huniq e (Finset.mem_of_mem_erase he) e0 he0 hpe hp0)
    have h1 : ∑ e ∈ M.erase e0, w' e = ∑ e ∈ M.erase e0, w e :=
      Finset.sum_congr rfl fun e he => hw e (Finset.mem_of_mem_erase he) (hrest e he)
    rw [hM, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_insert (Finset.notMem_erase _ _),
      h1, hw' e0 he0 hp0]
    abel
  · intro hex
    exact Finset.sum_congr rfl fun e he => hw e he fun hp => hex ⟨e, he, hp⟩
theorem shift_id1 (a b c : ℝ) :
    ((b : EReal) - (c : EReal)) = ((a : EReal) - (c : EReal)) + ((b - a : ℝ) : EReal) := by
  rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
theorem shift_id2 (φ : EReal) (c x : ℝ) :
    φ - (x : EReal) = (φ - (c : EReal)) + ((c - x : ℝ) : EReal) := by
  induction φ using EReal.rec
  · simp
  · rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  · simp [-EReal.coe_sub]
theorem shift_id3 (ψ : EReal) (v x : ℝ) :
    (x : EReal) - ψ = ((v : EReal) - ψ) + ((x - v : ℝ) : EReal) := by
  induction ψ using EReal.rec
  · simp [-EReal.coe_sub]
  · rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
  · simp
end AuxC
theorem tbm_spec (hm : m.IsValid) (hrank : IsTieOrder m rank) (score : Finset (B × S) → EReal) :
    tieBrokenMax m rank score ∈ m.family ∧
    (∀ M' ∈ m.family, score M' ≤ score (tieBrokenMax m rank score)) ∧
    ∀ M' ∈ m.family, score M' = score (tieBrokenMax m rank score) →
      rank (tieBrokenMax m rank score) ≤ rank M' := by
  classical
  have hex : ∃ M, M ∈ m.family ∧ (∀ M' ∈ m.family, score M' ≤ score M) ∧
      ∀ M' ∈ m.family, score M' = score M → rank M ≤ rank M' := by
    obtain ⟨M1, hM1, hmax⟩ := m.family.exists_max_image score hm.family_nonempty
    have hT : (m.family.filter (fun M => score M = score M1)).Nonempty :=
      ⟨M1, Finset.mem_filter.2 ⟨hM1, rfl⟩⟩
    obtain ⟨M2, hM2, hmin⟩ := (m.family.filter (fun M => score M = score M1)).exists_min_image rank hT
    rw [Finset.mem_filter] at hM2
    refine ⟨M2, hM2.1, fun M' hM' => hM2.2 ▸ hmax M' hM', fun M' hM' heq => ?_⟩
    exact hmin M' (Finset.mem_filter.2 ⟨hM', heq.trans hM2.2⟩)
  exact Classical.epsilon_spec hex
theorem tbm_eq_of (hm : m.IsValid) (hrank : IsTieOrder m rank) (score : Finset (B × S) → EReal)
    (M : Finset (B × S)) (hM : M ∈ m.family) (hmax : ∀ M' ∈ m.family, score M' ≤ score M)
    (hrk : ∀ M' ∈ m.family, score M' = score M → rank M ≤ rank M') :
    tieBrokenMax m rank score = M := by
  obtain ⟨h1, h2, h3⟩ := tbm_spec m rank hm hrank score
  have he : score M = score (tieBrokenMax m rank score) := le_antisymm (h2 M hM) (hmax _ h1)
  exact hrank (Finset.mem_coe.2 h1) (Finset.mem_coe.2 hM)
    (le_antisymm (h3 M hM he) (hrk _ h1 he.symm))
theorem tbm_stable (hm : m.IsValid) (hrank : IsTieOrder m rank) (s s' : Finset (B × S) → EReal)
    (h1 : ∀ M ∈ m.family, s' M ≤ s' (tieBrokenMax m rank s))
    (h2 : ∀ M ∈ m.family, s' M = s' (tieBrokenMax m rank s) → s M = s (tieBrokenMax m rank s)) :
    tieBrokenMax m rank s' = tieBrokenMax m rank s := by
  obtain ⟨h0, -, h3⟩ := tbm_spec m rank hm hrank s
  refine tbm_eq_of m rank hm hrank s' _ h0 h1 ?_
  intro M' hM' heq
  exact h3 M' hM' (h2 M' hM' heq)
theorem family_subset_edges (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family) :
    M ⊆ m.edges := by
  exact (hm.family_matching M hM).1
theorem family_unique (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family) :
    (∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') ∧ (∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') := by
  have h := (hm.family_matching M hM).2
  exact ⟨fun e he e' he' h1 => h e he e' he' (Or.inl h1), fun e he e' he' h2 => h e he e' he' (Or.inr h2)⟩
namespace AuxC
theorem empty_mem (hm : m.IsValid) : (∅ : Finset (B × S)) ∈ m.family := by
  obtain ⟨M, hM⟩ := hm.family_nonempty
  exact hm.family_downward M hM ∅ (Finset.empty_subset _)
theorem tbm_shift (hm : m.IsValid) (hrank : IsTieOrder m rank) (s s' : Finset (B × S) → EReal)
    (P : Finset (B × S) → Prop) (d : ℝ) (hd : 0 ≤ d) (hP0 : P (tieBrokenMax m rank s))
    (hshift : ∀ M ∈ m.family, (P M → s' M = s M + (d : EReal)) ∧ (¬ P M → s' M = s M)) :
    tieBrokenMax m rank s' = tieBrokenMax m rank s := by
  obtain ⟨h0, hmax, -⟩ := tbm_spec m rank hm hrank s
  have hs0 : s' (tieBrokenMax m rank s) = s (tieBrokenMax m rank s) + d := (hshift _ h0).1 hP0
  have hd' : (0 : EReal) ≤ (d : EReal) := by exact_mod_cast hd
  apply tbm_stable m rank hm hrank s s'
  · intro M hM
    rw [hs0]
    by_cases hP : P M
    · rw [(hshift M hM).1 hP]
      have := hmax M hM
      gcongr
    · rw [(hshift M hM).2 hP]
      exact (hmax M hM).trans (le_add_of_nonneg_right hd')
  · intro M hM heq
    rw [hs0] at heq
    by_cases hP : P M
    · rw [(hshift M hM).1 hP] at heq
      have := congrArg (fun x => x - (d : EReal)) heq
      simpa [EReal.add_sub_cancel_right] using this
    · rw [(hshift M hM).2 hP] at heq
      exact le_antisymm (hmax M hM) (heq ▸ le_add_of_nonneg_right hd')
theorem edge_core (hm : m.IsValid) (w : B × S → EReal) (hw : ∀ e, w e ≠ ⊤) (M0 : Finset (B × S))
    (h0 : M0 ∈ m.family) (hmax : ∀ M' ∈ m.family, ∑ e ∈ M', w e ≤ ∑ e ∈ M0, w e)
    (e : B × S) (he : e ∈ M0) : w e ≠ ⊥ ∧ 0 ≤ w e := by
  classical
  have hnn : (0 : EReal) ≤ ∑ e ∈ M0, w e := by simpa using hmax ∅ (empty_mem m hm)
  have hle := hmax _ (hm.family_downward _ h0 _ (Finset.erase_subset e M0))
  rw [← Finset.add_sum_erase _ _ he] at hnn hle
  have hr : ∑ x ∈ M0.erase e, w x ≠ ⊤ := sum_ne_top _ _ (fun i _ => hw i)
  have hwb : w e ≠ ⊥ := by
    intro hb; rw [hb, EReal.bot_add] at hnn; simp at hnn
  have hrb : ∑ x ∈ M0.erase e, w x ≠ ⊥ := by
    intro hb; rw [hb, EReal.add_bot] at hnn; simp at hnn
  refine ⟨hwb, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, w e = a := ⟨(w e).toReal, (EReal.coe_toReal (hw e) hwb).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∑ x ∈ M0.erase e, w x = b :=
    ⟨_, (EReal.coe_toReal hr hrb).symm⟩
  rw [ha, hb] at hle
  rw [ha]
  rw [← EReal.coe_add] at hle
  norm_cast at hle ⊢
  linarith
theorem gsom_term_ne_top (hm : m.IsValid) (t : Profile B S) (e : B × S) :
    virtualValue (m.buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal) ≠ ⊤ := by
  have h1 := VV.virtualValue_le (hm.buyerLaw_valid e.1) (t.1 e.1)
  have h2 : virtualValue (m.buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal) ≤
      ((t.1 e.1 - t.2 e.2 : ℝ) : EReal) := by
    rw [EReal.coe_sub]; exact EReal.sub_le_sub h1 le_rfl
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
theorem gbom_term_ne_top (hm : m.IsValid) (t : Profile B S) (e : B × S) :
    ((t.1 e.1 : ℝ) : EReal) - virtualCost (m.sellerLaw e.2) (t.2 e.2) ≠ ⊤ := by
  have h1 := VV.le_virtualCost (hm.sellerLaw_valid e.2) (t.2 e.2)
  have h2 : ((t.1 e.1 : ℝ) : EReal) - virtualCost (m.sellerLaw e.2) (t.2 e.2) ≤
      ((t.1 e.1 - t.2 e.2 : ℝ) : EReal) := by
    rw [EReal.coe_sub]; exact EReal.sub_le_sub le_rfl h1
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
end AuxC
theorem firstBest_edge (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {e : B × S} (he : e ∈ firstBest m rank t) : t.2 e.2 ≤ t.1 e.1 := by
  obtain ⟨h0, hmax, -⟩ := tbm_spec m rank hm hrank (fun M => (gft M t : EReal))
  have := AuxC.edge_core m hm (fun e => ((t.1 e.1 - t.2 e.2 : ℝ) : EReal)) (fun _ => EReal.coe_ne_top _)
    (firstBest m rank t) h0 (fun M' hM' => by
      have key : ∀ M : Finset (B × S), ((gft M t : ℝ) : EReal) =
          ∑ e ∈ M, ((t.1 e.1 - t.2 e.2 : ℝ) : EReal) := fun M => AuxC.coe_sum _ _
      rw [← key, ← key]; exact hmax M' hM') e he
  have h2 := this.2
  norm_cast at h2
  linarith
theorem gsom_edge (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {e : B × S} (he : e ∈ (gsom m rank).alloc t) :
    virtualValue (m.buyerLaw e.1) (t.1 e.1) ≠ ⊥ ∧
      ((t.2 e.2 : ℝ) : EReal) ≤ virtualValue (m.buyerLaw e.1) (t.1 e.1) := by
  obtain ⟨h0, hmax, -⟩ := tbm_spec m rank hm hrank (sellerVirtualSurplus m t)
  have := AuxC.edge_core m hm _ (AuxC.gsom_term_ne_top m hm t) ((gsom m rank).alloc t) h0 hmax e he
  obtain ⟨h1, h2⟩ := this
  have hb : virtualValue (m.buyerLaw e.1) (t.1 e.1) ≠ ⊥ := by
    intro hb; rw [hb] at h1; simp at h1
  refine ⟨hb, ?_⟩
  have htop : virtualValue (m.buyerLaw e.1) (t.1 e.1) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (VV.virtualValue_le (hm.buyerLaw_valid e.1) _)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, virtualValue (m.buyerLaw e.1) (t.1 e.1) = a :=
    ⟨_, (EReal.coe_toReal htop hb).symm⟩
  rw [ha] at h2 ⊢
  rw [← EReal.coe_sub] at h2
  norm_cast at h2 ⊢
  linarith
theorem gbom_edge (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {e : B × S} (he : e ∈ (gbom m rank).alloc t) :
    virtualCost (m.sellerLaw e.2) (t.2 e.2) ≠ ⊤ ∧
      virtualCost (m.sellerLaw e.2) (t.2 e.2) ≤ ((t.1 e.1 : ℝ) : EReal) := by
  obtain ⟨h0, hmax, -⟩ := tbm_spec m rank hm hrank (buyerVirtualSurplus m t)
  have := AuxC.edge_core m hm _ (AuxC.gbom_term_ne_top m hm t) ((gbom m rank).alloc t) h0 hmax e he
  obtain ⟨h1, h2⟩ := this
  have ht : virtualCost (m.sellerLaw e.2) (t.2 e.2) ≠ ⊤ := by
    intro ht; rw [ht] at h1; simp at h1
  refine ⟨ht, ?_⟩
  have hbot : virtualCost (m.sellerLaw e.2) (t.2 e.2) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (VV.le_virtualCost (hm.sellerLaw_valid e.2) _)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, virtualCost (m.sellerLaw e.2) (t.2 e.2) = a :=
    ⟨_, (EReal.coe_toReal ht hbot).symm⟩
  rw [ha] at h2 ⊢
  rw [← EReal.coe_sub] at h2
  norm_cast at h2 ⊢
  linarith
theorem firstBest_buyer_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (i : B)
    (x : ℝ) (hi : buyerMatched (firstBest m rank t) i) (hx : t.1 i ≤ x) :
    firstBest m rank (updateBuyer t i x) = firstBest m rank t := by
  classical
  refine AuxC.tbm_shift m rank hm hrank _ _ (fun M => buyerMatched M i) (x - t.1 i) (by linarith) hi ?_
  intro M hM
  have hu := family_unique m hm hM
  have key := AuxC.sum_shift M (fun e => e.1 = i)
    (fun e he e' he' h1 h2 => hu.1 e he e' he' (h1.trans h2.symm))
    (fun e => t.1 e.1 - t.2 e.2)
    (fun e => (updateBuyer t i x).1 e.1 - (updateBuyer t i x).2 e.2) (x - t.1 i)
    (fun e _ hne => by simp [updateBuyer, Function.update_apply, hne])
    (fun e _ heq => by simp [updateBuyer, Function.update_apply, heq])
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · show ((gft M (updateBuyer t i x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal) + _
    rw [← EReal.coe_add]; congr 1; exact key.1 hP
  · show ((gft M (updateBuyer t i x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal)
    congr 1; exact key.2 hP
theorem firstBest_seller_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (j : S)
    (x : ℝ) (hj : sellerMatched (firstBest m rank t) j) (hx : x ≤ t.2 j) :
    firstBest m rank (updateSeller t j x) = firstBest m rank t := by
  classical
  refine AuxC.tbm_shift m rank hm hrank _ _ (fun M => sellerMatched M j) (t.2 j - x) (by linarith) hj ?_
  intro M hM
  have hu := family_unique m hm hM
  have key := AuxC.sum_shift M (fun e => e.2 = j)
    (fun e he e' he' h1 h2 => hu.2 e he e' he' (h1.trans h2.symm))
    (fun e => t.1 e.1 - t.2 e.2)
    (fun e => (updateSeller t j x).1 e.1 - (updateSeller t j x).2 e.2) (t.2 j - x)
    (fun e _ hne => by simp [updateSeller, Function.update_apply, hne])
    (fun e _ heq => by simp [updateSeller, Function.update_apply, heq])
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · show ((gft M (updateSeller t j x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal) + _
    rw [← EReal.coe_add]; congr 1; exact key.1 hP
  · show ((gft M (updateSeller t j x) : ℝ) : EReal) = ((gft M t : ℝ) : EReal)
    congr 1; exact key.2 hP
theorem gsom_buyer_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (i : B)
    (x : ℝ) (hi : buyerMatched ((gsom m rank).alloc t) i)
    (hx : virtualValue (m.buyerLaw i) (t.1 i) ≤ virtualValue (m.buyerLaw i) x) :
    (gsom m rank).alloc (updateBuyer t i x) = (gsom m rank).alloc t := by
  classical
  have hF := hm.buyerLaw_valid i
  obtain ⟨e0, he0, he0i⟩ := hi
  have hfin := gsom_edge m rank hm hrank t he0
  rw [he0i] at hfin
  have hatop : virtualValue (m.buyerLaw i) (t.1 i) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (VV.virtualValue_le hF _)
  have hbtop : virtualValue (m.buyerLaw i) x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (VV.virtualValue_le hF _)
  have hbbot : virtualValue (m.buyerLaw i) x ≠ ⊥ := ne_bot_of_le_ne_bot hfin.1 hx
  obtain ⟨a, ha⟩ : ∃ a : ℝ, virtualValue (m.buyerLaw i) (t.1 i) = a :=
    ⟨_, (EReal.coe_toReal hatop hfin.1).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, virtualValue (m.buyerLaw i) x = b :=
    ⟨_, (EReal.coe_toReal hbtop hbbot).symm⟩
  have hab : a ≤ b := by rw [ha, hb] at hx; exact_mod_cast hx
  refine AuxC.tbm_shift m rank hm hrank (sellerVirtualSurplus m t)
    (sellerVirtualSurplus m (updateBuyer t i x)) (fun M => buyerMatched M i) (b - a) (by linarith)
    ⟨e0, he0, he0i⟩ ?_
  intro M hM
  have hu := family_unique m hm hM
  exact AuxC.sum_shift M (fun e => e.1 = i)
    (fun e he e' he' h1 h2 => hu.1 e he e' he' (h1.trans h2.symm)) _ _ _
    (fun e _ hne => by simp [updateBuyer, Function.update_apply, hne])
    (fun e _ heq => by
      obtain ⟨i', j'⟩ := e
      simp only at heq
      subst heq
      simp only [updateBuyer, Function.update_self]
      rw [ha, hb]; exact AuxC.shift_id1 a b _)
theorem gsom_buyer_inv (t : Profile B S) (i : B) (x : ℝ)
    (hx : virtualValue (m.buyerLaw i) (t.1 i) = virtualValue (m.buyerLaw i) x) :
    (gsom m rank).alloc (updateBuyer t i x) = (gsom m rank).alloc t := by
  classical
  show tieBrokenMax m rank (sellerVirtualSurplus m (updateBuyer t i x)) =
    tieBrokenMax m rank (sellerVirtualSurplus m t)
  congr 1
  funext M
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨i', j'⟩ := e
  by_cases h : i' = i
  · subst h; simp [updateBuyer, hx]
  · simp [updateBuyer, Function.update_apply, h]
theorem gsom_seller_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (j : S)
    (x : ℝ) (hj : sellerMatched ((gsom m rank).alloc t) j) (hx : x ≤ t.2 j) :
    (gsom m rank).alloc (updateSeller t j x) = (gsom m rank).alloc t := by
  classical
  refine AuxC.tbm_shift m rank hm hrank (sellerVirtualSurplus m t)
    (sellerVirtualSurplus m (updateSeller t j x)) (fun M => sellerMatched M j) (t.2 j - x)
    (by linarith) hj ?_
  intro M hM
  have hu := family_unique m hm hM
  exact AuxC.sum_shift M (fun e => e.2 = j)
    (fun e he e' he' h1 h2 => hu.2 e he e' he' (h1.trans h2.symm)) _ _ _
    (fun e _ hne => by simp [updateSeller, Function.update_apply, hne])
    (fun e _ heq => by
      obtain ⟨i', j'⟩ := e
      simp only at heq
      subst heq
      simp only [updateSeller, Function.update_self]
      exact AuxC.shift_id2 _ _ _)
theorem gbom_buyer_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (i : B)
    (x : ℝ) (hi : buyerMatched ((gbom m rank).alloc t) i) (hx : t.1 i ≤ x) :
    (gbom m rank).alloc (updateBuyer t i x) = (gbom m rank).alloc t := by
  classical
  refine AuxC.tbm_shift m rank hm hrank (buyerVirtualSurplus m t)
    (buyerVirtualSurplus m (updateBuyer t i x)) (fun M => buyerMatched M i) (x - t.1 i)
    (by linarith) hi ?_
  intro M hM
  have hu := family_unique m hm hM
  exact AuxC.sum_shift M (fun e => e.1 = i)
    (fun e he e' he' h1 h2 => hu.1 e he e' he' (h1.trans h2.symm)) _ _ _
    (fun e _ hne => by simp [updateBuyer, Function.update_apply, hne])
    (fun e _ heq => by
      obtain ⟨i', j'⟩ := e
      simp only at heq
      subst heq
      simp only [updateBuyer, Function.update_self]
      exact AuxC.shift_id3 _ _ _)
theorem gbom_seller_mono (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (j : S)
    (x : ℝ) (hj : sellerMatched ((gbom m rank).alloc t) j)
    (hx : virtualCost (m.sellerLaw j) x ≤ virtualCost (m.sellerLaw j) (t.2 j)) :
    (gbom m rank).alloc (updateSeller t j x) = (gbom m rank).alloc t := by
  classical
  have hG := hm.sellerLaw_valid j
  obtain ⟨e0, he0, he0j⟩ := hj
  have hfin := gbom_edge m rank hm hrank t he0
  rw [he0j] at hfin
  have hcbot : virtualCost (m.sellerLaw j) (t.2 j) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (VV.le_virtualCost hG _)
  have hxbot : virtualCost (m.sellerLaw j) x ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (VV.le_virtualCost hG _)
  have hxtop : virtualCost (m.sellerLaw j) x ≠ ⊤ := ne_top_of_le_ne_top hfin.1 hx
  obtain ⟨a, ha⟩ : ∃ a : ℝ, virtualCost (m.sellerLaw j) (t.2 j) = a :=
    ⟨_, (EReal.coe_toReal hfin.1 hcbot).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, virtualCost (m.sellerLaw j) x = b :=
    ⟨_, (EReal.coe_toReal hxtop hxbot).symm⟩
  have hab : b ≤ a := by rw [ha, hb] at hx; exact_mod_cast hx
  refine AuxC.tbm_shift m rank hm hrank (buyerVirtualSurplus m t)
    (buyerVirtualSurplus m (updateSeller t j x)) (fun M => sellerMatched M j) (a - b) (by linarith)
    ⟨e0, he0, he0j⟩ ?_
  intro M hM
  have hu := family_unique m hm hM
  exact AuxC.sum_shift M (fun e => e.2 = j)
    (fun e he e' he' h1 h2 => hu.2 e he e' he' (h1.trans h2.symm)) _ _ _
    (fun e _ hne => by simp [updateSeller, Function.update_apply, hne])
    (fun e _ heq => by
      obtain ⟨i', j'⟩ := e
      simp only at heq
      subst heq
      simp only [updateSeller, Function.update_self]
      rw [ha, hb, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring)
theorem gbom_seller_inv (t : Profile B S) (j : S) (x : ℝ)
    (hx : virtualCost (m.sellerLaw j) x = virtualCost (m.sellerLaw j) (t.2 j)) :
    (gbom m rank).alloc (updateSeller t j x) = (gbom m rank).alloc t := by
  classical
  show tieBrokenMax m rank (buyerVirtualSurplus m (updateSeller t j x)) =
    tieBrokenMax m rank (buyerVirtualSurplus m t)
  congr 1
  funext M
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨i', j'⟩ := e
  by_cases h : j' = j
  · subst h; simp [updateSeller, hx]
  · simp [updateSeller, Function.update_apply, h]
theorem gft_le_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {M : Finset (B × S)} (hM : M ∈ m.family) : gft M t ≤ gft (firstBest m rank t) t := by
  obtain ⟨-, hmax, -⟩ := tbm_spec m rank hm hrank (fun M => (gft M t : EReal))
  exact_mod_cast hmax M hM
theorem gsom_gft_ge (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {M : Finset (B × S)} (hM : M ∈ m.family) :
    ∑ e ∈ M, (max (virtualValue (m.buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal)) 0).toReal ≤
      gft ((gsom m rank).alloc t) t := by
  classical
  obtain ⟨-, hmax, -⟩ := tbm_spec m rank hm hrank (sellerVirtualSurplus m t)
  have hwtop := AuxC.gsom_term_ne_top m hm t
  have hM' : M.filter (fun e => 0 < virtualValue (m.buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal))
      ∈ m.family := hm.family_downward M hM _ (Finset.filter_subset _ _)
  rw [← Finset.sum_filter_of_ne (p := fun e =>
      0 < virtualValue (m.buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal))
    (fun e _ hne => by
      by_contra h; apply hne; rw [max_eq_right (not_lt.1 h)]; simp)]
  have h2 : ((∑ e ∈ M.filter (fun e => 0 < virtualValue (m.buyerLaw e.1) (t.1 e.1) -
      ((t.2 e.2 : ℝ) : EReal)), (max (virtualValue (m.buyerLaw e.1) (t.1 e.1) -
      ((t.2 e.2 : ℝ) : EReal)) 0).toReal : ℝ) : EReal) =
      sellerVirtualSurplus m t (M.filter (fun e => 0 < virtualValue (m.buyerLaw e.1) (t.1 e.1) -
        ((t.2 e.2 : ℝ) : EReal))) := by
    rw [AuxC.coe_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hpos := (Finset.mem_filter.1 he).2
    rw [max_eq_left hpos.le]
    exact EReal.coe_toReal (hwtop e) (ne_bot_of_gt hpos)
  have h4 : sellerVirtualSurplus m t ((gsom m rank).alloc t) ≤
      ((gft ((gsom m rank).alloc t) t : ℝ) : EReal) := by
    unfold gft; rw [AuxC.coe_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub (VV.virtualValue_le (hm.buyerLaw_valid e.1) _) le_rfl
  have h5 := (h2 ▸ (hmax _ hM')).trans h4
  exact_mod_cast h5
theorem gbom_gft_ge (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    {M : Finset (B × S)} (hM : M ∈ m.family) :
    ∑ e ∈ M, (max (((t.1 e.1 : ℝ) : EReal) - virtualCost (m.sellerLaw e.2) (t.2 e.2)) 0).toReal ≤
      gft ((gbom m rank).alloc t) t := by
  classical
  obtain ⟨-, hmax, -⟩ := tbm_spec m rank hm hrank (buyerVirtualSurplus m t)
  have hwtop := AuxC.gbom_term_ne_top m hm t
  have hM' : M.filter (fun e => 0 < ((t.1 e.1 : ℝ) : EReal) - virtualCost (m.sellerLaw e.2) (t.2 e.2))
      ∈ m.family := hm.family_downward M hM _ (Finset.filter_subset _ _)
  rw [← Finset.sum_filter_of_ne (p := fun e =>
      0 < ((t.1 e.1 : ℝ) : EReal) - virtualCost (m.sellerLaw e.2) (t.2 e.2))
    (fun e _ hne => by
      by_contra h; apply hne; rw [max_eq_right (not_lt.1 h)]; simp)]
  have h2 : ((∑ e ∈ M.filter (fun e => 0 < ((t.1 e.1 : ℝ) : EReal) -
      virtualCost (m.sellerLaw e.2) (t.2 e.2)), (max (((t.1 e.1 : ℝ) : EReal) -
      virtualCost (m.sellerLaw e.2) (t.2 e.2)) 0).toReal : ℝ) : EReal) =
      buyerVirtualSurplus m t (M.filter (fun e => 0 < ((t.1 e.1 : ℝ) : EReal) -
        virtualCost (m.sellerLaw e.2) (t.2 e.2))) := by
    rw [AuxC.coe_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hpos := (Finset.mem_filter.1 he).2
    rw [max_eq_left hpos.le]
    exact EReal.coe_toReal (hwtop e) (ne_bot_of_gt hpos)
  have h4 : buyerVirtualSurplus m t ((gbom m rank).alloc t) ≤
      ((gft ((gbom m rank).alloc t) t : ℝ) : EReal) := by
    unfold gft; rw [AuxC.coe_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub le_rfl (VV.le_virtualCost (hm.sellerLaw_valid e.2) _)
  have h5 := (h2 ▸ (hmax _ hM')).trans h4
  exact_mod_cast h5
end MatchingGFT.TightE.Comb

end

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Meas
variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
variable (m : Market B S) (rank : Finset (B × S) → ℕ)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
theorem AuxM.sellerMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (sellerMeasure m) := by
  haveI := fun j => (hm.sellerLaw_valid j).1
  unfold sellerMeasure; infer_instance
theorem AuxM.buyerMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (buyerMeasure m) := by
  haveI := fun i => (hm.buyerLaw_valid i).1
  unfold buyerMeasure; infer_instance
theorem typeMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (typeMeasure m) := by
  haveI := AuxM.sellerMeasure_isProb m hm
  haveI := AuxM.buyerMeasure_isProb m hm
  unfold typeMeasure; infer_instance
theorem AuxM.mp_buyer (hm : m.IsValid) (i : B) :
    MeasurePreserving (fun t : Profile B S => t.1 i) (typeMeasure m) (m.buyerLaw i) := by
  haveI := AuxM.sellerMeasure_isProb m hm
  haveI := fun i => (hm.buyerLaw_valid i).1
  have h1 : MeasurePreserving Prod.fst ((buyerMeasure m).prod (sellerMeasure m)) (buyerMeasure m) :=
    measurePreserving_fst
  have h2 : MeasurePreserving (Function.eval i) (buyerMeasure m) (m.buyerLaw i) :=
    measurePreserving_eval _ i
  exact h2.comp h1
theorem AuxM.mp_seller (hm : m.IsValid) (j : S) :
    MeasurePreserving (fun t : Profile B S => t.2 j) (typeMeasure m) (m.sellerLaw j) := by
  haveI := AuxM.buyerMeasure_isProb m hm
  haveI := AuxM.sellerMeasure_isProb m hm
  haveI := fun j => (hm.sellerLaw_valid j).1
  have h1 : MeasurePreserving Prod.snd ((buyerMeasure m).prod (sellerMeasure m)) (sellerMeasure m) :=
    measurePreserving_snd
  have h2 : MeasurePreserving (Function.eval j) (sellerMeasure m) (m.sellerLaw j) :=
    measurePreserving_eval _ j
  exact h2.comp h1
theorem ae_nonneg (hm : m.IsValid) : ∀ᵐ t ∂(typeMeasure m), IsNonnegProfile t := by
  have hb : ∀ i, ∀ᵐ t ∂(typeMeasure m), 0 ≤ t.1 i := by
    intro i
    have : ∀ᵐ x ∂(m.buyerLaw i), 0 ≤ x := by
      rw [ae_iff]
      show m.buyerLaw i {x | ¬ 0 ≤ x} = 0
      simp only [not_le]; exact (hm.buyerLaw_valid i).2.1
    exact (AuxM.mp_buyer m hm i).quasiMeasurePreserving.ae this
  have hs : ∀ j, ∀ᵐ t ∂(typeMeasure m), 0 ≤ t.2 j := by
    intro j
    have : ∀ᵐ x ∂(m.sellerLaw j), 0 ≤ x := by
      rw [ae_iff]
      show m.sellerLaw j {x | ¬ 0 ≤ x} = 0
      simp only [not_le]; exact (hm.sellerLaw_valid j).2.1
    exact (AuxM.mp_seller m hm j).quasiMeasurePreserving.ae this
  filter_upwards [ae_all_iff.2 hb, ae_all_iff.2 hs] with t h1 h2 using ⟨h1, h2⟩
theorem integrable_buyer (hm : m.IsValid) (i : B) :
    Integrable (fun t : Profile B S => t.1 i) (typeMeasure m) :=
  (AuxM.mp_buyer m hm i).integrable_comp_of_integrable (g := fun x : ℝ => x) (hm.buyerLaw_valid i).2.2
theorem integrable_seller (hm : m.IsValid) (j : S) :
    Integrable (fun t : Profile B S => t.2 j) (typeMeasure m) :=
  (AuxM.mp_seller m hm j).integrable_comp_of_integrable (g := fun x : ℝ => x) (hm.sellerLaw_valid j).2.2
theorem measurableSet_tbm (hm : m.IsValid) (hrank : IsTieOrder m rank)
    (score : Profile B S → Finset (B × S) → EReal) (hs : ∀ M, Measurable fun t => score t M)
    (M : Finset (B × S)) : MeasurableSet {t | tieBrokenMax m rank (score t) = M} := by
  have key : {t | tieBrokenMax m rank (score t) = M} = {t | M ∈ m.family ∧ ∀ M' ∈ m.family,
      score t M' ≤ score t M ∧ (score t M' = score t M → rank M ≤ rank M')} := by
    ext t; simp only [mem_ofPred_eq]; constructor
    · rintro rfl
      obtain ⟨h1, h2, h3⟩ := Comb.tbm_spec m rank hm hrank (score t)
      exact ⟨h1, fun M' hM' => ⟨h2 M' hM', h3 M' hM'⟩⟩
    · rintro ⟨h1, h2⟩
      exact Comb.tbm_eq_of m rank hm hrank (score t) M h1 (fun M' hM' => (h2 M' hM').1)
        (fun M' hM' => (h2 M' hM').2)
  rw [key]
  by_cases hM : M ∈ m.family
  · simp only [hM, true_and]
    have : {t | ∀ M' ∈ m.family, score t M' ≤ score t M ∧ (score t M' = score t M → rank M ≤ rank M')}
        = ⋂ M' ∈ m.family, ({t | score t M' ≤ score t M} ∩
          ({t | score t M' ≤ score t M ∧ score t M ≤ score t M'}ᶜ ∪ {_t | rank M ≤ rank M'})) := by
      ext t
      simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_union, mem_compl_iff]
      constructor
      · intro h M' hM'
        refine ⟨(h M' hM').1, ?_⟩
        by_cases hr : rank M ≤ rank M'
        · exact Or.inr hr
        · left; rintro ⟨a, b⟩; exact hr ((h M' hM').2 (le_antisymm a b))
      · intro h M' hM'
        refine ⟨(h M' hM').1, fun heq => ?_⟩
        rcases (h M' hM').2 with h' | h'
        · exact absurd ⟨heq.le, heq.ge⟩ h'
        · exact h'
    rw [this]
    refine Finset.measurableSet_biInter _ fun M' _ => ?_
    exact (measurableSet_le (hs M') (hs M)).inter
      (((measurableSet_le (hs M') (hs M)).inter (measurableSet_le (hs M) (hs M'))).compl.union
        (MeasurableSet.const _))
  · simp [hM]
theorem AuxM.measurable_gft (M : Finset (B × S)) : Measurable fun t : Profile B S => gft M t := by
  unfold gft
  exact Finset.measurable_sum M fun e _ =>
    ((measurable_pi_apply e.1).comp measurable_fst).sub ((measurable_pi_apply e.2).comp measurable_snd)
theorem AuxM.measurable_ereal_sub {α : Type*} [MeasurableSpace α] {f g : α → EReal}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x - g x := by
  simp_rw [sub_eq_add_neg]; exact hf.add (continuous_neg.measurable.comp hg)
theorem measurableSet_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) (M : Finset (B × S)) :
    MeasurableSet {t | firstBest m rank t = M} :=
  measurableSet_tbm m rank hm hrank (fun t M => ((gft M t : ℝ) : EReal))
    (fun M => (AuxM.measurable_gft M).coe_real_ereal) M
theorem measurableSet_gsom (hm : m.IsValid) (hrank : IsTieOrder m rank) (M : Finset (B × S)) :
    MeasurableSet {t | (gsom m rank).alloc t = M} := by
  refine measurableSet_tbm m rank hm hrank (fun t M => sellerVirtualSurplus m t M) (fun M => ?_) M
  unfold sellerVirtualSurplus
  exact Finset.measurable_sum M fun e _ => AuxM.measurable_ereal_sub
    ((VV.measurable_virtualValue _).comp ((measurable_pi_apply e.1).comp measurable_fst))
    ((measurable_pi_apply e.2).comp measurable_snd).coe_real_ereal
theorem measurableSet_gbom (hm : m.IsValid) (hrank : IsTieOrder m rank) (M : Finset (B × S)) :
    MeasurableSet {t | (gbom m rank).alloc t = M} := by
  refine measurableSet_tbm m rank hm hrank (fun t M => buyerVirtualSurplus m t M) (fun M => ?_) M
  unfold buyerVirtualSurplus
  exact Finset.measurable_sum M fun e _ => AuxM.measurable_ereal_sub
    ((measurable_pi_apply e.1).comp measurable_fst).coe_real_ereal
    ((VV.measurable_virtualCost _).comp ((measurable_pi_apply e.2).comp measurable_snd))
theorem measurable_of_alloc (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (f : Finset (B × S) → Profile B S → ℝ)
    (hf : ∀ M, Measurable (f M)) : Measurable fun t => f (alloc t) t := by
  intro U hU
  have : (fun t => f (alloc t) t) ⁻¹' U = ⋃ M : Finset (B × S), {t | alloc t = M} ∩ (f M) ⁻¹' U := by
    ext t; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
  rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (hf M hU)
theorem integrable_gft_alloc (hm : m.IsValid) (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (hfam : ∀ t, alloc t ∈ m.family) :
    Integrable (fun t => gft (alloc t) t) (typeMeasure m) := by
  have hg : Integrable (fun t : Profile B S => ∑ e ∈ m.edges, (|t.1 e.1| + |t.2 e.2|))
      (typeMeasure m) :=
    integrable_finsetSum _ fun e _ => (integrable_buyer m hm e.1).abs.add (integrable_seller m hm e.2).abs
  refine hg.mono' (measurable_of_alloc alloc halloc (fun M t => gft M t)
    AuxM.measurable_gft).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  unfold gft
  calc |∑ e ∈ alloc t, (t.1 e.1 - t.2 e.2)| ≤ ∑ e ∈ alloc t, |t.1 e.1 - t.2 e.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ alloc t, (|t.1 e.1| + |t.2 e.2|) := Finset.sum_le_sum fun e _ => abs_sub _ _
    _ ≤ ∑ e ∈ m.edges, (|t.1 e.1| + |t.2 e.2|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Comb.family_subset_edges m hm (hfam t))
          (fun e _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
theorem integrable_gft_firstBest (hm : m.IsValid) (hrank : IsTieOrder m rank) :
    Integrable (fun t => gft (firstBest m rank t) t) (typeMeasure m) :=
  integrable_gft_alloc m hm _ (measurableSet_firstBest m rank hm hrank)
    (fun t => (Comb.tbm_spec m rank hm hrank _).1)
theorem integrable_gft_gsom (hm : m.IsValid) (hrank : IsTieOrder m rank) :
    Integrable (fun t => gft ((gsom m rank).alloc t) t) (typeMeasure m) :=
  integrable_gft_alloc m hm _ (measurableSet_gsom m rank hm hrank)
    (fun t => (Comb.tbm_spec m rank hm hrank _).1)
theorem integrable_gft_gbom (hm : m.IsValid) (hrank : IsTieOrder m rank) :
    Integrable (fun t => gft ((gbom m rank).alloc t) t) (typeMeasure m) :=
  integrable_gft_alloc m hm _ (measurableSet_gbom m rank hm hrank)
    (fun t => (Comb.tbm_spec m rank hm hrank _).1)
theorem AuxM.updateBuyer_self (t : Profile B S) (i : B) : updateBuyer t i (t.1 i) = t := by
  simp [updateBuyer]
theorem AuxM.updateSeller_self (t : Profile B S) (j : S) : updateSeller t j (t.2 j) = t := by
  simp [updateSeller]
theorem AuxM.buyerPay_bounds (alloc : Profile B S → Finset (B × S)) (t : Profile B S)
    (ht : IsNonnegProfile t) (i : B) :
    0 ≤ (thresholdMechanism alloc).buyerPay t i ∧ (thresholdMechanism alloc).buyerPay t i ≤ t.1 i := by
  simp only [thresholdMechanism]
  split_ifs with h
  · have hmem : t.1 i ∈ {x : ℝ | 0 ≤ x ∧ buyerMatched (alloc (updateBuyer t i x)) i} :=
      ⟨ht.1 i, by rw [AuxM.updateBuyer_self]; exact h⟩
    exact ⟨le_csInf ⟨_, hmem⟩ fun x hx => hx.1, csInf_le ⟨0, fun x hx => hx.1⟩ hmem⟩
  · exact ⟨le_rfl, ht.1 i⟩
theorem AuxM.sellerPay_bounds (alloc : Profile B S → Finset (B × S)) (t : Profile B S)
    (ht : IsNonnegProfile t) (j : S) (U : ℝ) (hU0 : 0 ≤ U)
    (hU : ∀ x, 0 ≤ x → sellerMatched (alloc (updateSeller t j x)) j → x ≤ U) :
    0 ≤ (thresholdMechanism alloc).sellerPay t j ∧ (thresholdMechanism alloc).sellerPay t j ≤ U := by
  simp only [thresholdMechanism]
  split_ifs with h
  · have hmem : t.2 j ∈ {x : ℝ | 0 ≤ x ∧ sellerMatched (alloc (updateSeller t j x)) j} :=
      ⟨ht.2 j, by rw [AuxM.updateSeller_self]; exact h⟩
    exact ⟨le_trans (ht.2 j) (le_csSup ⟨U, fun x hx => hU x hx.1 hx.2⟩ hmem),
      csSup_le ⟨_, hmem⟩ fun x hx => hU x hx.1 hx.2⟩
  · exact ⟨le_rfl, hU0⟩
theorem AuxM.measurableSet_matched_buyer (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (i : B) (q : ℝ) :
    MeasurableSet {t : Profile B S | buyerMatched (alloc (updateBuyer t i q)) i} := by
  have h0 : MeasurableSet {t : Profile B S | buyerMatched (alloc t) i} := by
    have : {t : Profile B S | buyerMatched (alloc t) i} =
        ⋃ M : Finset (B × S), {t | alloc t = M} ∩ {_t | buyerMatched M i} := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
    rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (MeasurableSet.const _)
  have hu : Measurable fun t : Profile B S => updateBuyer t i q :=
    (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  exact hu h0
theorem AuxM.measurableSet_matched_seller (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (j : S) (q : ℝ) :
    MeasurableSet {t : Profile B S | sellerMatched (alloc (updateSeller t j q)) j} := by
  have h0 : MeasurableSet {t : Profile B S | sellerMatched (alloc t) j} := by
    have : {t : Profile B S | sellerMatched (alloc t) j} =
        ⋃ M : Finset (B × S), {t | alloc t = M} ∩ {_t | sellerMatched M j} := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
    rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (MeasurableSet.const _)
  have hu : Measurable fun t : Profile B S => updateSeller t j q :=
    measurable_fst.prodMk (measurable_update_left.comp measurable_snd)
  exact hu h0
theorem AuxM.measurable_buyerPay (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M})
    (hup : ∀ (t : Profile B S) (i : B) (x y : ℝ), 0 ≤ x → x ≤ y →
      buyerMatched (alloc (updateBuyer t i x)) i → buyerMatched (alloc (updateBuyer t i y)) i)
    (i : B) : Measurable fun t => (thresholdMechanism alloc).buyerPay t i := by
  set P : Profile B S → ℝ → Prop := fun t x => buyerMatched (alloc (updateBuyer t i x)) i with hPdef
  have hP : ∀ x, Measurable fun t => P t x := fun x =>
    measurableSet_setOfPred.1 (AuxM.measurableSet_matched_buyer alloc halloc i x)
  have hp : Measurable fun t => sInf {x : ℝ | 0 ≤ x ∧ P t x} := by
    refine measurable_of_Iio fun a => ?_
    have : (fun t => sInf {x : ℝ | 0 ≤ x ∧ P t x}) ⁻¹' Iio a =
        {t | (∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < a ∧ P t q) ∨
          ((∀ q : ℚ, 0 ≤ (q : ℝ) → ¬ P t q) ∧ 0 < a)} := by
      ext t
      simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
      by_cases hne : ({x : ℝ | 0 ≤ x ∧ P t x}).Nonempty
      · have hbdd : BddBelow {x : ℝ | 0 ≤ x ∧ P t x} := ⟨0, fun x hx => hx.1⟩
        constructor
        · intro hlt
          obtain ⟨x, hx, hxa⟩ := exists_lt_of_csInf_lt hne hlt
          obtain ⟨q, hxq, hqa⟩ := exists_rat_btwn hxa
          exact Or.inl ⟨q, hx.1.trans hxq.le, hqa, hup t i x q hx.1 hxq.le hx.2⟩
        · rintro (⟨q, hq0, hqa, hq⟩ | ⟨hno, _⟩)
          · exact lt_of_le_of_lt (csInf_le hbdd ⟨hq0, hq⟩) hqa
          · exfalso
            obtain ⟨x, hx0, hx⟩ := hne
            obtain ⟨q, hxq, -⟩ := exists_rat_btwn (lt_add_one x)
            exact hno q (hx0.trans hxq.le) (hup t i x q hx0 hxq.le hx)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Real.sInf_empty]
        constructor
        · intro ha
          refine Or.inr ⟨fun q hq0 hq => ?_, ha⟩
          have : (q : ℝ) ∈ ({x : ℝ | 0 ≤ x ∧ P t x}) := ⟨hq0, hq⟩
          rw [hne] at this; exact this
        · rintro (⟨q, hq0, hqa, hq⟩ | ⟨_, ha⟩)
          · have : (q : ℝ) ∈ ({x : ℝ | 0 ≤ x ∧ P t x}) := ⟨hq0, hq⟩
            rw [hne] at this; exact absurd this (Set.notMem_empty _)
          · exact ha
    rw [this]
    exact measurableSet_setOfPred.2 ((Measurable.exists fun q : ℚ =>
      measurable_const.and (measurable_const.and (hP (q : ℝ)))).or
      ((Measurable.forall fun q : ℚ => measurable_const.imp (hP (q : ℝ)).not).and measurable_const))
  have hmatch : MeasurableSet {t : Profile B S | buyerMatched (alloc t) i} := by
    have : {t : Profile B S | buyerMatched (alloc t) i} =
        ⋃ M : Finset (B × S), {t | alloc t = M} ∩ {_t | buyerMatched M i} := by
      ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
    rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (MeasurableSet.const _)
  simp only [thresholdMechanism]
  exact Measurable.ite hmatch hp measurable_const
theorem AuxM.measurableSet_matched0_seller (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (j : S) :
    MeasurableSet {t : Profile B S | sellerMatched (alloc t) j} := by
  have : {t : Profile B S | sellerMatched (alloc t) j} =
      ⋃ M : Finset (B × S), {t | alloc t = M} ∩ {_t | sellerMatched M j} := by
    ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨alloc t, rfl, h⟩, by rintro ⟨M, rfl, h⟩; exact h⟩
  rw [this]; exact MeasurableSet.iUnion fun M => (halloc M).inter (MeasurableSet.const _)
theorem AuxM.measurable_sellerPay (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M})
    (hdown : ∀ (t : Profile B S) (j : S) (x y : ℝ), 0 ≤ y → y ≤ x →
      sellerMatched (alloc (updateSeller t j x)) j → sellerMatched (alloc (updateSeller t j y)) j)
    (j : S) : Measurable fun t => (thresholdMechanism alloc).sellerPay t j := by
  set P : Profile B S → ℝ → Prop := fun t x => sellerMatched (alloc (updateSeller t j x)) j with hPdef
  have hP : ∀ x, Measurable fun t => P t x := fun x =>
    measurableSet_setOfPred.1 (AuxM.measurableSet_matched_seller alloc halloc j x)
  have hq : Measurable fun t => sSup {x : ℝ | 0 ≤ x ∧ P t x} := by
    refine measurable_of_Ioi fun a => ?_
    have : (fun t => sSup {x : ℝ | 0 ≤ x ∧ P t x}) ⁻¹' Ioi a =
        {t | ((∃ n : ℕ, ¬ P t n) ∧ (∃ r : ℚ, 0 ≤ (r : ℝ) ∧ a < r ∧ P t r)) ∨
          (((∀ n : ℕ, P t n) ∨ ¬ P t 0) ∧ a < 0)} := by
      ext t
      simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
      by_cases hb : ∃ n : ℕ, ¬ P t n
      · obtain ⟨n, hn⟩ := hb
        have hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ P t x} := by
          refine ⟨n, fun x hx => ?_⟩
          by_contra hlt; push Not at hlt
          exact hn (hdown t j x n (Nat.cast_nonneg n) hlt.le hx.2)
        by_cases hne : ({x : ℝ | 0 ≤ x ∧ P t x}).Nonempty
        · rw [lt_csSup_iff hbdd hne]
          constructor
          · rintro ⟨x, hx, hax⟩
            refine Or.inl ⟨⟨n, hn⟩, ?_⟩
            by_cases ha : a < 0
            · exact ⟨0, by simp, by simpa using ha, by
                simpa using hdown t j x 0 le_rfl hx.1 hx.2⟩
            · push Not at ha
              obtain ⟨r, har, hrx⟩ := exists_rat_btwn hax
              exact ⟨r, ha.trans har.le, har, hdown t j x r (ha.trans har.le) hrx.le hx.2⟩
          · rintro (⟨-, r, hr0, har, hr⟩ | ⟨hh, ha⟩)
            · exact ⟨r, ⟨hr0, hr⟩, har⟩
            · exfalso
              rcases hh with hh | hh
              · exact hn (hh n)
              · obtain ⟨x, hx0, hx⟩ := hne
                exact hh (by simpa using hdown t j x 0 le_rfl hx0 hx)
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          rw [hne, Real.sSup_empty]
          have h0 : ¬ P t 0 := by
            intro h
            have : (0 : ℝ) ∈ ({x : ℝ | 0 ≤ x ∧ P t x}) := ⟨le_rfl, h⟩
            rw [hne] at this; exact this
          constructor
          · intro ha; exact Or.inr ⟨Or.inr h0, ha⟩
          · rintro (⟨-, r, hr0, -, hr⟩ | ⟨-, ha⟩)
            · have : (r : ℝ) ∈ ({x : ℝ | 0 ≤ x ∧ P t x}) := ⟨hr0, hr⟩
              rw [hne] at this; exact absurd this (Set.notMem_empty _)
            · exact ha
      · push Not at hb
        have hnb : ¬ BddAbove {x : ℝ | 0 ≤ x ∧ P t x} := by
          rintro ⟨b, hb'⟩
          obtain ⟨n, hn⟩ := exists_nat_gt b
          exact absurd (hb' ⟨Nat.cast_nonneg n, hb n⟩) (not_le.2 hn)
        rw [Real.sSup_of_not_bddAbove hnb]
        constructor
        · intro ha; exact Or.inr ⟨Or.inl hb, ha⟩
        · rintro (⟨⟨n, hn⟩, -⟩ | ⟨-, ha⟩)
          · exact absurd (hb n) hn
          · exact ha
    rw [this]
    exact measurableSet_setOfPred.2 (((Measurable.exists fun n : ℕ => (hP (n : ℝ)).not).and
      (Measurable.exists fun r : ℚ => measurable_const.and (measurable_const.and (hP (r : ℝ))))).or
      (((Measurable.forall fun n : ℕ => hP (n : ℝ)).or (hP 0).not).and measurable_const))
  simp only [thresholdMechanism]
  exact Measurable.ite (AuxM.measurableSet_matched0_seller alloc halloc j) hq measurable_const
theorem AuxM.updateBuyer_idem (t : Profile B S) (i : B) (x y : ℝ) :
    updateBuyer (updateBuyer t i x) i y = updateBuyer t i y := by
  simp [updateBuyer]
theorem AuxM.updateSeller_idem (t : Profile B S) (j : S) (x y : ℝ) :
    updateSeller (updateSeller t j x) j y = updateSeller t j y := by
  simp [updateSeller]
theorem AuxM.gsom_up (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (i : B) (x y : ℝ)
    (hxy : x ≤ y) (h : buyerMatched ((gsom m rank).alloc (updateBuyer t i x)) i) :
    buyerMatched ((gsom m rank).alloc (updateBuyer t i y)) i := by
  have := Comb.gsom_buyer_mono m rank hm hrank (updateBuyer t i x) i y h
    (by simpa [updateBuyer] using VV.virtualValue_mono _ hxy)
  rw [AuxM.updateBuyer_idem] at this; rw [this]; exact h
theorem AuxM.gbom_up (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (i : B) (x y : ℝ)
    (hxy : x ≤ y) (h : buyerMatched ((gbom m rank).alloc (updateBuyer t i x)) i) :
    buyerMatched ((gbom m rank).alloc (updateBuyer t i y)) i := by
  have := Comb.gbom_buyer_mono m rank hm hrank (updateBuyer t i x) i y h (by simpa [updateBuyer] using hxy)
  rw [AuxM.updateBuyer_idem] at this; rw [this]; exact h
theorem AuxM.gsom_down (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (j : S) (x y : ℝ)
    (hyx : y ≤ x) (h : sellerMatched ((gsom m rank).alloc (updateSeller t j x)) j) :
    sellerMatched ((gsom m rank).alloc (updateSeller t j y)) j := by
  have := Comb.gsom_seller_mono m rank hm hrank (updateSeller t j x) j y h (by simpa [updateSeller] using hyx)
  rw [AuxM.updateSeller_idem] at this; rw [this]; exact h
theorem AuxM.gbom_down (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S) (j : S) (x y : ℝ)
    (hyx : y ≤ x) (h : sellerMatched ((gbom m rank).alloc (updateSeller t j x)) j) :
    sellerMatched ((gbom m rank).alloc (updateSeller t j y)) j := by
  have := Comb.gbom_seller_mono m rank hm hrank (updateSeller t j x) j y h
    (by simpa [updateSeller] using VV.virtualCost_mono _ hyx)
  rw [AuxM.updateSeller_idem] at this; rw [this]; exact h
theorem gsom_buyerPay_bounds (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    (ht : IsNonnegProfile t) (i : B) :
    0 ≤ (gsom m rank).buyerPay t i ∧ (gsom m rank).buyerPay t i ≤ t.1 i :=
  AuxM.buyerPay_bounds _ t ht i
theorem gsom_sellerPay_bounds (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    (ht : IsNonnegProfile t) (j : S) :
    0 ≤ (gsom m rank).sellerPay t j ∧ (gsom m rank).sellerPay t j ≤ ∑ i, t.1 i := by
  refine AuxM.sellerPay_bounds _ t ht j _ (Finset.sum_nonneg fun i _ => ht.1 i) fun x hx hmat => ?_
  obtain ⟨⟨i', j'⟩, he, hej⟩ := hmat
  simp only at hej; subst hej
  have h := (Comb.gsom_edge m rank hm hrank (updateSeller t j' x)
    (he : (i', j') ∈ (gsom m rank).alloc (updateSeller t j' x))).2
  simp only [updateSeller, Function.update_self] at h
  have h2 := h.trans (VV.virtualValue_le (hm.buyerLaw_valid i') (t.1 i'))
  exact (EReal.coe_le_coe_iff.1 h2).trans
    (Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ i'))
theorem gbom_buyerPay_bounds (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    (ht : IsNonnegProfile t) (i : B) :
    0 ≤ (gbom m rank).buyerPay t i ∧ (gbom m rank).buyerPay t i ≤ t.1 i :=
  AuxM.buyerPay_bounds _ t ht i
theorem gbom_sellerPay_bounds (hm : m.IsValid) (hrank : IsTieOrder m rank) (t : Profile B S)
    (ht : IsNonnegProfile t) (j : S) :
    0 ≤ (gbom m rank).sellerPay t j ∧ (gbom m rank).sellerPay t j ≤ ∑ i, t.1 i := by
  refine AuxM.sellerPay_bounds _ t ht j _ (Finset.sum_nonneg fun i _ => ht.1 i) fun x hx hmat => ?_
  obtain ⟨⟨i', j'⟩, he, hej⟩ := hmat
  simp only at hej; subst hej
  have h := (Comb.gbom_edge m rank hm hrank (updateSeller t j' x)
    (he : (i', j') ∈ (gbom m rank).alloc (updateSeller t j' x))).2
  simp only [updateSeller, Function.update_self] at h
  have h2 := (VV.le_virtualCost (hm.sellerLaw_valid j') x).trans h
  exact (EReal.coe_le_coe_iff.1 h2).trans
    (Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ i'))
theorem measurable_gsom_buyerPay (hm : m.IsValid) (hrank : IsTieOrder m rank) (i : B) :
    Measurable fun t => (gsom m rank).buyerPay t i :=
  AuxM.measurable_buyerPay _ (measurableSet_gsom m rank hm hrank)
    (fun t i x y _ hxy h => AuxM.gsom_up m rank hm hrank t i x y hxy h) i
theorem measurable_gsom_sellerPay (hm : m.IsValid) (hrank : IsTieOrder m rank) (j : S) :
    Measurable fun t => (gsom m rank).sellerPay t j :=
  AuxM.measurable_sellerPay _ (measurableSet_gsom m rank hm hrank)
    (fun t j x y _ hyx h => AuxM.gsom_down m rank hm hrank t j x y hyx h) j
theorem measurable_gbom_buyerPay (hm : m.IsValid) (hrank : IsTieOrder m rank) (i : B) :
    Measurable fun t => (gbom m rank).buyerPay t i :=
  AuxM.measurable_buyerPay _ (measurableSet_gbom m rank hm hrank)
    (fun t i x y _ hxy h => AuxM.gbom_up m rank hm hrank t i x y hxy h) i
theorem measurable_gbom_sellerPay (hm : m.IsValid) (hrank : IsTieOrder m rank) (j : S) :
    Measurable fun t => (gbom m rank).sellerPay t j :=
  AuxM.measurable_sellerPay _ (measurableSet_gbom m rank hm hrank)
    (fun t j x y _ hyx h => AuxM.gbom_down m rank hm hrank t j x y hyx h) j
theorem AuxM.integrable_of_bounds (hm : m.IsValid) (f : Profile B S → ℝ) (hf : Measurable f)
    (g : Profile B S → ℝ) (hg : Integrable g (typeMeasure m))
    (hb : ∀ t, IsNonnegProfile t → 0 ≤ f t ∧ f t ≤ g t) : Integrable f (typeMeasure m) := by
  refine hg.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg m hm] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hb t ht).1]; exact (hb t ht).2
theorem AuxM.integrable_sum_buyer (hm : m.IsValid) :
    Integrable (fun t : Profile B S => ∑ i, t.1 i) (typeMeasure m) :=
  integrable_finsetSum _ fun i _ => integrable_buyer m hm i
theorem integrable_gsom_buyerPay (hm : m.IsValid) (hrank : IsTieOrder m rank) (i : B) :
    Integrable (fun t => (gsom m rank).buyerPay t i) (typeMeasure m) :=
  AuxM.integrable_of_bounds m hm _ (measurable_gsom_buyerPay m rank hm hrank i) _
    (integrable_buyer m hm i) fun t ht => gsom_buyerPay_bounds m rank hm hrank t ht i
theorem integrable_gsom_sellerPay (hm : m.IsValid) (hrank : IsTieOrder m rank) (j : S) :
    Integrable (fun t => (gsom m rank).sellerPay t j) (typeMeasure m) :=
  AuxM.integrable_of_bounds m hm _ (measurable_gsom_sellerPay m rank hm hrank j) _
    (AuxM.integrable_sum_buyer m hm) fun t ht => gsom_sellerPay_bounds m rank hm hrank t ht j
theorem integrable_gbom_buyerPay (hm : m.IsValid) (hrank : IsTieOrder m rank) (i : B) :
    Integrable (fun t => (gbom m rank).buyerPay t i) (typeMeasure m) :=
  AuxM.integrable_of_bounds m hm _ (measurable_gbom_buyerPay m rank hm hrank i) _
    (integrable_buyer m hm i) fun t ht => gbom_buyerPay_bounds m rank hm hrank t ht i
theorem integrable_gbom_sellerPay (hm : m.IsValid) (hrank : IsTieOrder m rank) (j : S) :
    Integrable (fun t => (gbom m rank).sellerPay t j) (typeMeasure m) :=
  AuxM.integrable_of_bounds m hm _ (measurable_gbom_sellerPay m rank hm hrank j) _
    (AuxM.integrable_sum_buyer m hm) fun t ht => gbom_sellerPay_bounds m rank hm hrank t ht j
end MatchingGFT.TightE.Meas

end

section

open MeasureTheory Set Filter Topology
open scoped Pointwise
namespace MatchingGFT.TightE.Scale
namespace AuxS
noncomputable def emul (a : ℝ) (ha : 0 < a) : EReal ≃o EReal where
  toFun x := (a : EReal) * x
  invFun x := ((a⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    simp only
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne', EReal.coe_one, one_mul]
  right_inv x := by
    simp only
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul]
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk]
    constructor
    · intro h
      have h2 := mul_le_mul_of_nonneg_left h
        (show (0 : EReal) ≤ ((a⁻¹ : ℝ) : EReal) by exact_mod_cast (inv_pos.2 ha).le)
      rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne', EReal.coe_one,
        one_mul, one_mul] at h2
    · intro h; exact mul_le_mul_of_nonneg_left h (by exact_mod_cast ha.le)
theorem emul_apply (a : ℝ) (ha : 0 < a) (x : EReal) : emul a ha x = (a : EReal) * x := rfl
theorem leftLim_homeo {β γ : Type*} [TopologicalSpace β] [TopologicalSpace γ] [T2Space β]
    [T2Space γ] (e : β ≃ₜ γ) (f : ℝ → β) (a : ℝ) :
    Function.leftLim (fun x => e (f x)) a = e (Function.leftLim f a) := by
  by_cases h : ∃ y, Tendsto f (𝓝[<] a) (𝓝 y)
  · obtain ⟨y, hy⟩ := h
    rw [leftLim_eq_of_tendsto hy]; exact leftLim_eq_of_tendsto ((e.continuous.tendsto y).comp hy)
  · have h' : ¬ ∃ z, Tendsto (fun x => e (f x)) (𝓝[<] a) (𝓝 z) := by
      rintro ⟨z, hz⟩
      apply h
      refine ⟨e.symm z, ?_⟩
      have := (e.symm.continuous.tendsto z).comp hz
      simpa [Function.comp_def] using this
    rw [leftLim_eq_of_not_tendsto _ h', leftLim_eq_of_not_tendsto _ h]
variable {F : Measure ℝ} {Λ : ℝ}
theorem meas_div (Λ : ℝ) : Measurable fun x : ℝ => x / Λ := measurable_id.div_const Λ
theorem real_map (F : Measure ℝ) (Λ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (F.map fun x => x / Λ).real s = F.real ((fun x : ℝ => x / Λ) ⁻¹' s) :=
  map_measureReal_apply (meas_div Λ) hs
theorem pre_Ici (hΛ : 0 < Λ) (x : ℝ) : (fun y : ℝ => y / Λ) ⁻¹' Ici x = Ici (Λ * x) := by
  ext y; simp only [mem_preimage, mem_Ici]; rw [le_div_iff₀ hΛ, mul_comm]
theorem pre_Ioi (hΛ : 0 < Λ) (x : ℝ) : (fun y : ℝ => y / Λ) ⁻¹' Ioi x = Ioi (Λ * x) := by
  ext y; simp only [mem_preimage, mem_Ioi]; rw [lt_div_iff₀ hΛ, mul_comm]
theorem pre_Iic (hΛ : 0 < Λ) (x : ℝ) : (fun y : ℝ => y / Λ) ⁻¹' Iic x = Iic (Λ * x) := by
  ext y; simp only [mem_preimage, mem_Iic]; rw [div_le_iff₀ hΛ, mul_comm]
theorem pre_Iio (hΛ : 0 < Λ) (x : ℝ) : (fun y : ℝ => y / Λ) ⁻¹' Iio x = Iio (Λ * x) := by
  ext y; simp only [mem_preimage, mem_Iio]; rw [div_lt_iff₀ hΛ, mul_comm]
theorem pre_single (hΛ : 0 < Λ) (x : ℝ) : (fun y : ℝ => y / Λ) ⁻¹' {x} = {Λ * x} := by
  ext y; simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp
theorem buyerQuantile_scale (hΛ : 0 < Λ) (ρ : ℝ) :
    buyerQuantile (F.map fun x => x / Λ) ρ = Λ⁻¹ * buyerQuantile F ρ := by
  unfold buyerQuantile
  have : {x : ℝ | ρ ≤ (F.map fun x => x / Λ).real (Ici x)} =
      Λ⁻¹ • {y : ℝ | ρ ≤ F.real (Ici y)} := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hΛ.ne'), inv_inv, smul_eq_mul]
    simp only [mem_ofPred_eq, real_map F Λ measurableSet_Ici, pre_Ici hΛ]
  rw [this, Real.sSup_smul_of_nonneg (inv_nonneg.2 hΛ.le), smul_eq_mul]
theorem sellerQuantile_scale (hΛ : 0 < Λ) (σ : ℝ) :
    sellerQuantile (F.map fun x => x / Λ) σ = Λ⁻¹ * sellerQuantile F σ := by
  unfold sellerQuantile
  have : {x : ℝ | σ ≤ (F.map fun x => x / Λ).real (Iic x)} =
      Λ⁻¹ • {y : ℝ | σ ≤ F.real (Iic y)} := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hΛ.ne'), inv_inv, smul_eq_mul]
    simp only [mem_ofPred_eq, real_map F Λ measurableSet_Iic, pre_Iic hΛ]
  rw [this, Real.sInf_smul_of_nonneg (inv_nonneg.2 hΛ.le), smul_eq_mul]
theorem revCurve_scale (hΛ : 0 < Λ) (x : ℝ) :
    revCurve (F.map fun x => x / Λ) x = Λ⁻¹ * revCurve F x := by
  unfold revCurve
  have hfun : (fun ρ : ℝ => ρ * buyerQuantile (F.map fun x => x / Λ) ρ) =
      fun ρ => Homeomorph.mulLeft₀ (Λ⁻¹) (inv_ne_zero hΛ.ne') (ρ * buyerQuantile F ρ) := by
    funext ρ; rw [buyerQuantile_scale hΛ]; simp only [Homeomorph.coe_mulLeft₀]; ring
  split_ifs
  · simp
  · rw [hfun, leftLim_homeo]; rfl
  · rw [buyerQuantile_scale hΛ]; ring
theorem costCurve_scale (hΛ : 0 < Λ) (x : ℝ) :
    costCurve (F.map fun x => x / Λ) x = ((Λ⁻¹ : ℝ) : EReal) * costCurve F x := by
  unfold costCurve
  have hfun : (fun σ : ℝ => ((σ * sellerQuantile (F.map fun x => x / Λ) σ : ℝ) : EReal)) =
      fun σ => (emul Λ⁻¹ (inv_pos.2 hΛ)).toHomeomorph ((σ * sellerQuantile F σ : ℝ) : EReal) := by
    funext σ
    rw [sellerQuantile_scale hΛ]
    show _ = emul Λ⁻¹ (inv_pos.2 hΛ) _
    rw [emul_apply, ← EReal.coe_mul]; congr 1; ring
  split_ifs
  · simp
  · rw [hfun, leftLim_homeo]; rfl
  · rw [sellerQuantile_scale hΛ, ← EReal.coe_mul]; congr 1; ring
theorem revHull_scale (hΛ : 0 < Λ) (x : ℝ) :
    revHull (F.map fun x => x / Λ) x = Λ⁻¹ * revHull F x := by
  unfold revHull
  have : {y : ℝ | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) g ∧
      (∀ z ∈ Icc (0 : ℝ) 1, revCurve (F.map fun x => x / Λ) z ≤ g z) ∧ y = g x} =
      Λ⁻¹ • {y : ℝ | ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) g ∧
      (∀ z ∈ Icc (0 : ℝ) 1, revCurve F z ≤ g z) ∧ y = g x} := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hΛ.ne'), inv_inv, smul_eq_mul]
    simp only [mem_ofPred_eq, revCurve_scale hΛ]
    constructor
    · rintro ⟨g, hg, hle, rfl⟩
      refine ⟨fun z => Λ * g z, ?_, ?_, rfl⟩
      · exact hg.smul hΛ.le
      · intro z hz
        have := mul_le_mul_of_nonneg_left (hle z hz) hΛ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul] at this
    · rintro ⟨g, hg, hle, hy⟩
      refine ⟨fun z => Λ⁻¹ * g z, hg.smul (inv_nonneg.2 hΛ.le), ?_, ?_⟩
      · intro z hz; exact mul_le_mul_of_nonneg_left (hle z hz) (inv_nonneg.2 hΛ.le)
      · simp only; rw [← hy, ← mul_assoc, inv_mul_cancel₀ hΛ.ne', one_mul]
  rw [this, Real.sInf_smul_of_nonneg (inv_nonneg.2 hΛ.le), smul_eq_mul]
theorem costHull_scale (hΛ : 0 < Λ) (x : ℝ) :
    costHull (F.map fun x => x / Λ) x = Λ⁻¹ * costHull F x := by
  unfold costHull
  have key : ∀ (r : ℝ) (k : EReal), ((r : ℝ) : EReal) ≤ ((Λ⁻¹ : ℝ) : EReal) * k ↔
      ((Λ * r : ℝ) : EReal) ≤ k := by
    intro r k
    have h1 := (emul Λ⁻¹ (inv_pos.2 hΛ)).le_iff_le (x := ((Λ * r : ℝ) : EReal)) (y := k)
    rw [emul_apply, emul_apply, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hΛ.ne', one_mul] at h1
    exact h1
  have : {y : ℝ | ∃ g : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) g ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ((g z : ℝ) : EReal) ≤ costCurve (F.map fun x => x / Λ) z) ∧ y = g x} =
      Λ⁻¹ • {y : ℝ | ∃ g : ℝ → ℝ, ConvexOn ℝ (Icc 0 1) g ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ((g z : ℝ) : EReal) ≤ costCurve F z) ∧ y = g x} := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hΛ.ne'), inv_inv, smul_eq_mul]
    simp only [mem_ofPred_eq, costCurve_scale hΛ, key]
    constructor
    · rintro ⟨g, hg, hle, rfl⟩
      exact ⟨fun z => Λ * g z, hg.smul hΛ.le, hle, rfl⟩
    · rintro ⟨g, hg, hle, hy⟩
      refine ⟨fun z => Λ⁻¹ * g z, hg.smul (inv_nonneg.2 hΛ.le), ?_, ?_⟩
      · intro z hz; simp only; rw [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul]; exact hle z hz
      · simp only; rw [← hy, ← mul_assoc, inv_mul_cancel₀ hΛ.ne', one_mul]
  rw [this, Real.sSup_smul_of_nonneg (inv_nonneg.2 hΛ.le), smul_eq_mul]
theorem ironedSlopeBuyer_scale (hΛ : 0 < Λ) (ρ : ℝ) :
    ironedSlopeBuyer (F.map fun x => x / Λ) ρ = Λ⁻¹ * ironedSlopeBuyer F ρ := by
  unfold ironedSlopeBuyer
  have : revHull (F.map fun x => x / Λ) = fun x => Λ⁻¹ * revHull F x := funext (revHull_scale hΛ)
  rw [this, derivWithin_const_mul_field]
theorem ironedSlopeSeller_scale (hΛ : 0 < Λ) (σ : ℝ) :
    ironedSlopeSeller (F.map fun x => x / Λ) σ = Λ⁻¹ * ironedSlopeSeller F σ := by
  unfold ironedSlopeSeller
  have : costHull (F.map fun x => x / Λ) = fun x => Λ⁻¹ * costHull F x := funext (costHull_scale hΛ)
  rw [this, derivWithin_const_mul_field]
theorem sSup_emul (a : ℝ) (ha : 0 < a) (s : Set EReal) :
    sSup ((fun x => (a : EReal) * x) '' s) = (a : EReal) * sSup s := by
  have := (emul a ha).map_sSup s
  rw [emul_apply] at this
  rw [this, sSup_image]; rfl
theorem sInf_emul (a : ℝ) (ha : 0 < a) (s : Set EReal) :
    sInf ((fun x => (a : EReal) * x) '' s) = (a : EReal) * sInf s := by
  have := (emul a ha).map_sInf s
  rw [emul_apply] at this
  rw [this, sInf_image]; rfl
theorem atom_unique_buyer (hF : IsProbabilityMeasure F) {a b x : ℝ}
    (ha : x ∈ Ioo (F.real (Ioi a)) (F.real (Ici a))) (hb : x ∈ Ioo (F.real (Ioi b)) (F.real (Ici b))) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : F.real (Ici b) ≤ F.real (Ioi a) := measureReal_mono (fun y hy => lt_of_lt_of_le h hy)
    linarith [ha.1, hb.2]
  · have : F.real (Ici a) ≤ F.real (Ioi b) := measureReal_mono (fun y hy => lt_of_lt_of_le h hy)
    linarith [hb.1, ha.2]
theorem atom_unique_seller (hF : IsProbabilityMeasure F) {a b x : ℝ}
    (ha : x ∈ Ioo (F.real (Iio a)) (F.real (Iic a))) (hb : x ∈ Ioo (F.real (Iio b)) (F.real (Iic b))) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : F.real (Iic a) ≤ F.real (Iio b) := measureReal_mono (fun y hy => lt_of_le_of_lt hy h)
    linarith [ha.2, hb.1]
  · have : F.real (Iic b) ≤ F.real (Iio a) := measureReal_mono (fun y hy => lt_of_le_of_lt hy h)
    linarith [hb.2, ha.1]
theorem revCurveLin_scale (hF : IsProbabilityMeasure F) (hΛ : 0 < Λ) (x : ℝ) :
    revCurveLin (F.map fun x => x / Λ) x = Λ⁻¹ * revCurveLin F x := by
  have hP : IsProbabilityMeasure (F.map fun x => x / Λ) :=
    Measure.isProbabilityMeasure_map (meas_div Λ).aemeasurable
  have e1 : ∀ b, (F.map fun x => x / Λ).real {b} = F.real {Λ * b} := fun b => by
    rw [real_map F Λ (measurableSet_singleton b), pre_single hΛ]
  have e2 : ∀ b, (F.map fun x => x / Λ).real (Ioi b) = F.real (Ioi (Λ * b)) := fun b => by
    rw [real_map F Λ measurableSet_Ioi, pre_Ioi hΛ]
  have e3 : ∀ b, (F.map fun x => x / Λ).real (Ici b) = F.real (Ici (Λ * b)) := fun b => by
    rw [real_map F Λ measurableSet_Ici, pre_Ici hΛ]
  unfold revCurveLin
  by_cases h' : ∃ b : ℝ, 0 < (F.map fun x => x / Λ).real {b} ∧
      x ∈ Ioo ((F.map fun x => x / Λ).real (Ioi b)) ((F.map fun x => x / Λ).real (Ici b))
  · have h : ∃ a : ℝ, 0 < F.real {a} ∧ x ∈ Ioo (F.real (Ioi a)) (F.real (Ici a)) := by
      obtain ⟨b, hb1, hb2⟩ := h'
      exact ⟨Λ * b, by rwa [e1] at hb1, by rwa [e2, e3] at hb2⟩
    rw [dif_pos h', dif_pos h]
    have hs := h'.choose_spec
    have ht := h.choose_spec
    dsimp only
    generalize h'.choose = b at hs ⊢
    generalize h.choose = a at ht ⊢
    rw [e1, e2, e3] at hs
    have hab : Λ * b = a := atom_unique_buyer hF hs.2 ht.2
    subst hab
    simp only [e2, e3, revCurve_scale hΛ]
    ring
  · have h : ¬ ∃ a : ℝ, 0 < F.real {a} ∧ x ∈ Ioo (F.real (Ioi a)) (F.real (Ici a)) := by
      rintro ⟨a, ha1, ha2⟩
      apply h'
      refine ⟨a / Λ, ?_, ?_⟩
      · rw [e1, mul_div_cancel₀ _ hΛ.ne']; exact ha1
      · rw [e2, e3, mul_div_cancel₀ _ hΛ.ne']; exact ha2
    rw [dif_neg h', dif_neg h, revCurve_scale hΛ]
theorem costCurveLin_scale (hF : IsProbabilityMeasure F) (hΛ : 0 < Λ) (x : ℝ) :
    costCurveLin (F.map fun x => x / Λ) x = Λ⁻¹ * costCurveLin F x := by
  have e1 : ∀ b, (F.map fun x => x / Λ).real {b} = F.real {Λ * b} := fun b => by
    rw [real_map F Λ (measurableSet_singleton b), pre_single hΛ]
  have e2 : ∀ b, (F.map fun x => x / Λ).real (Iio b) = F.real (Iio (Λ * b)) := fun b => by
    rw [real_map F Λ measurableSet_Iio, pre_Iio hΛ]
  have e3 : ∀ b, (F.map fun x => x / Λ).real (Iic b) = F.real (Iic (Λ * b)) := fun b => by
    rw [real_map F Λ measurableSet_Iic, pre_Iic hΛ]
  have ec : ∀ y, (costCurve (F.map fun x => x / Λ) y).toReal = Λ⁻¹ * (costCurve F y).toReal :=
    fun y => by rw [costCurve_scale hΛ, EReal.toReal_mul, EReal.toReal_coe]
  unfold costCurveLin
  by_cases h' : ∃ b : ℝ, 0 < (F.map fun x => x / Λ).real {b} ∧
      x ∈ Ioo ((F.map fun x => x / Λ).real (Iio b)) ((F.map fun x => x / Λ).real (Iic b))
  · have h : ∃ a : ℝ, 0 < F.real {a} ∧ x ∈ Ioo (F.real (Iio a)) (F.real (Iic a)) := by
      obtain ⟨b, hb1, hb2⟩ := h'
      exact ⟨Λ * b, by rwa [e1] at hb1, by rwa [e2, e3] at hb2⟩
    rw [dif_pos h', dif_pos h]
    have hs := h'.choose_spec
    have ht := h.choose_spec
    dsimp only
    generalize h'.choose = b at hs ⊢
    generalize h.choose = a at ht ⊢
    rw [e1, e2, e3] at hs
    have hab : Λ * b = a := atom_unique_seller hF hs.2 ht.2
    subst hab
    simp only [e2, e3, ec]
    ring
  · have h : ¬ ∃ a : ℝ, 0 < F.real {a} ∧ x ∈ Ioo (F.real (Iio a)) (F.real (Iic a)) := by
      rintro ⟨a, ha1, ha2⟩
      apply h'
      refine ⟨a / Λ, ?_, ?_⟩
      · rw [e1, mul_div_cancel₀ _ hΛ.ne']; exact ha1
      · rw [e2, e3, mul_div_cancel₀ _ hΛ.ne']; exact ha2
    rw [dif_neg h', dif_neg h, ec]
end AuxS
open AuxS
variable {F G : Measure ℝ}
theorem isTypeLaw_scale (hF : IsTypeLaw F) (Λ : ℝ) (hΛ : 0 < Λ) :
    IsTypeLaw (F.map fun x => x / Λ) := by
  haveI := hF.1
  refine ⟨Measure.isProbabilityMeasure_map (meas_div Λ).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply (meas_div Λ) measurableSet_Iio, pre_Iio hΛ, mul_zero]; exact hF.2.1
  · rw [integrable_map_measure (by fun_prop) (meas_div Λ).aemeasurable]
    exact hF.2.2.div_const Λ
theorem virtualValue_scale (hF : IsTypeLaw F) (Λ : ℝ) (hΛ : 0 < Λ) (v : ℝ) :
    virtualValue (F.map fun x => x / Λ) v = ((Λ⁻¹ : ℝ) : EReal) * virtualValue F (Λ * v) := by
  unfold virtualValue
  have hset : {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ buyerQuantile (F.map fun x => x / Λ) ρ ≤ v} =
      {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ buyerQuantile F ρ ≤ Λ * v} := by
    ext ρ; simp only [mem_ofPred_eq, buyerQuantile_scale hΛ]
    rw [← div_eq_inv_mul, div_le_iff₀ hΛ, mul_comm v]
  rw [hset, ← sSup_emul _ (inv_pos.2 hΛ), image_image]
  congr 1
  apply image_congr
  intro ρ _
  rw [ironedSlopeBuyer_scale hΛ, EReal.coe_mul]
theorem virtualCost_scale (hG : IsTypeLaw G) (Λ : ℝ) (hΛ : 0 < Λ) (c : ℝ) :
    virtualCost (G.map fun x => x / Λ) c = ((Λ⁻¹ : ℝ) : EReal) * virtualCost G (Λ * c) := by
  unfold virtualCost
  have hset : {σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ c ≤ sellerQuantile (G.map fun x => x / Λ) σ} =
      {σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ Λ * c ≤ sellerQuantile G σ} := by
    ext σ; simp only [mem_ofPred_eq, sellerQuantile_scale hΛ]
    rw [← div_eq_inv_mul, le_div_iff₀ hΛ, mul_comm c]
  rw [hset, ← sInf_emul _ (inv_pos.2 hΛ), image_image]
  congr 1
  apply image_congr
  intro σ _
  rw [ironedSlopeSeller_scale hΛ, EReal.coe_mul]
theorem regularBuyer_scale (hF : IsTypeLaw F) (Λ : ℝ) (hΛ : 0 < Λ) (h : IsRegularBuyerLaw F) :
    IsRegularBuyerLaw (F.map fun x => x / Λ) := by
  unfold IsRegularBuyerLaw at *
  refine (h.smul (inv_nonneg.2 hΛ.le)).congr ?_
  intro x _
  rw [revCurveLin_scale hF.1 hΛ]; rfl
theorem regularSeller_scale (hG : IsTypeLaw G) (Λ : ℝ) (hΛ : 0 < Λ) (h : IsRegularSellerLaw G) :
    IsRegularSellerLaw (G.map fun x => x / Λ) := by
  unfold IsRegularSellerLaw at *
  refine (h.smul (inv_nonneg.2 hΛ.le)).congr ?_
  intro x _
  rw [costCurveLin_scale hG.1 hΛ]; rfl
theorem supported_scale (hF : IsTypeLaw F) (L Λ : ℝ) (hΛ : 0 < Λ) (hL : L ≤ Λ) (h : F (Icc 0 L) = 1) :
    IsSupportedOnUnit (F.map fun x => x / Λ) := by
  haveI := hF.1
  unfold IsSupportedOnUnit
  rw [Measure.map_apply (meas_div Λ) measurableSet_Icc]
  apply le_antisymm prob_le_one
  rw [← h]
  apply measure_mono
  intro y hy
  simp only [mem_preimage, mem_Icc] at hy ⊢
  refine ⟨div_nonneg hy.1 hΛ.le, ?_⟩
  rw [div_le_one hΛ]; exact hy.2.trans hL
end MatchingGFT.TightE.Scale

end

section

open MeasureTheory Set Filter Topology
namespace MatchingGFT.TightE.Dirac
namespace AuxD
theorem dirac_real_Ici (a x : ℝ) : (Measure.dirac a).real (Ici x) = if x ≤ a then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : x ≤ a
  · simp [h, Set.indicator_of_mem (show a ∈ Ici x from h)]
  · simp [h, Set.indicator_of_notMem (show a ∉ Ici x from h)]
theorem dirac_real_Iic (a x : ℝ) : (Measure.dirac a).real (Iic x) = if a ≤ x then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : a ≤ x
  · simp [h, Set.indicator_of_mem (show a ∈ Iic x from h)]
  · simp [h, Set.indicator_of_notMem (show a ∉ Iic x from h)]
theorem buyerQuantile_dirac (a ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    buyerQuantile (Measure.dirac a) ρ = a := by
  unfold buyerQuantile
  have : {x : ℝ | ρ ≤ (Measure.dirac a).real (Ici x)} = Iic a := by
    ext x; simp only [mem_ofPred_eq, dirac_real_Ici, mem_Iic]
    split_ifs with h
    · simp [h, hρ.2.le]
    · simp [h, not_le.mpr hρ.1]
  rw [this, csSup_Iic]
theorem sellerQuantile_dirac (a σ : ℝ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    sellerQuantile (Measure.dirac a) σ = a := by
  unfold sellerQuantile
  have : {x : ℝ | σ ≤ (Measure.dirac a).real (Iic x)} = Ici a := by
    ext x; simp only [mem_ofPred_eq, dirac_real_Iic, mem_Ici]
    split_ifs with h
    · simp [h, hσ.2.le]
    · simp [h, not_le.mpr hσ.1]
  rw [this, csInf_Ici]
theorem nhdsLT_one_neBot : (𝓝[<] (1 : ℝ)).NeBot := inferInstance
theorem revCurve_dirac (a x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : revCurve (Measure.dirac a) x = a * x := by
  unfold revCurve
  by_cases h0 : x = 0
  · simp [h0]
  by_cases h1 : x = 1
  · subst h1
    simp only [one_ne_zero, if_false, if_true, mul_one]
    apply leftLim_eq_of_tendsto
    have : (fun ρ : ℝ => ρ * buyerQuantile (Measure.dirac a) ρ) =ᶠ[𝓝[<] 1] fun ρ => a * ρ := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
      rw [buyerQuantile_dirac a ρ hρ, mul_comm]
    refine Tendsto.congr' this.symm ?_
    have : Tendsto (fun ρ : ℝ => a * ρ) (𝓝 1) (𝓝 (a * 1)) := (continuous_const.mul continuous_id).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  · simp only [h0, h1, if_false]
    rw [buyerQuantile_dirac a x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩, mul_comm]
theorem revHull_dirac (a x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : revHull (Measure.dirac a) x = a * x := by
  unfold revHull
  apply le_antisymm
  · apply csInf_le
    · refine ⟨a * x, ?_⟩
      rintro y ⟨g, _, hg, rfl⟩
      rw [← revCurve_dirac a x hx]; exact hg x hx
    · refine ⟨fun z => a * z, ?_, ?_, rfl⟩
      · exact (LinearMap.mulLeft ℝ a).concaveOn (convex_Icc 0 1)
      · intro z hz; rw [revCurve_dirac a z hz]
  · apply le_csInf
    · exact ⟨a * x, fun z => a * z, (LinearMap.mulLeft ℝ a).concaveOn (convex_Icc 0 1),
        fun z hz => (revCurve_dirac a z hz).le, rfl⟩
    · rintro y ⟨g, _, hg, rfl⟩
      rw [← revCurve_dirac a x hx]; exact hg x hx
theorem ironedSlopeBuyer_dirac (a ρ : ℝ) (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ironedSlopeBuyer (Measure.dirac a) ρ = a := by
  unfold ironedSlopeBuyer
  have heq : revHull (Measure.dirac a) =ᶠ[𝓝[Iio ρ] ρ] fun y => a * y := by
    filter_upwards [Ioo_mem_nhdsLT hρ.1] with y hy
    exact revHull_dirac a y ⟨hy.1.le, (hy.2.trans hρ.2).le⟩
  rw [heq.derivWithin_eq (revHull_dirac a ρ ⟨hρ.1.le, hρ.2.le⟩)]
  have hd : HasDerivWithinAt (fun y : ℝ => a * y) a (Iio ρ) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul a).hasDerivWithinAt
  exact hd.derivWithin (uniqueDiffWithinAt_Iio ρ)
theorem costCurve_dirac_zero (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    costCurve (Measure.dirac 0) x = 0 := by
  unfold costCurve
  by_cases h0 : x = 0
  · simp [h0]
  by_cases h1 : x = 1
  · subst h1
    simp only [one_ne_zero, if_false, if_true]
    apply leftLim_eq_of_tendsto
    have : (fun σ : ℝ => ((σ * sellerQuantile (Measure.dirac 0) σ : ℝ) : EReal)) =ᶠ[𝓝[<] 1]
        fun _ => (0 : EReal) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
      rw [sellerQuantile_dirac 0 σ hσ]; simp
    exact tendsto_const_nhds.congr' this.symm
  · simp only [h0, h1, if_false]
    rw [sellerQuantile_dirac 0 x ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩]
    simp
theorem costHull_dirac_zero (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : costHull (Measure.dirac 0) x = 0 := by
  unfold costHull
  apply le_antisymm
  · apply csSup_le
    · exact ⟨0, fun _ => 0, convexOn_const 0 (convex_Icc 0 1),
        fun z hz => by rw [costCurve_dirac_zero z hz]; simp, rfl⟩
    · rintro y ⟨g, _, hg, rfl⟩
      have := hg x hx
      rw [costCurve_dirac_zero x hx] at this
      exact_mod_cast this
  · apply le_csSup
    · refine ⟨0, ?_⟩
      rintro y ⟨g, _, hg, rfl⟩
      have := hg x hx
      rw [costCurve_dirac_zero x hx] at this
      exact_mod_cast this
    · exact ⟨fun _ => 0, convexOn_const 0 (convex_Icc 0 1),
        fun z hz => by rw [costCurve_dirac_zero z hz]; simp, rfl⟩
theorem ironedSlopeSeller_dirac_zero (σ : ℝ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ironedSlopeSeller (Measure.dirac 0) σ = 0 := by
  unfold ironedSlopeSeller
  have heq : costHull (Measure.dirac 0) =ᶠ[𝓝[Iio σ] σ] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hσ.1] with y hy
    exact costHull_dirac_zero y ⟨hy.1.le, (hy.2.trans hσ.2).le⟩
  rw [heq.derivWithin_eq (costHull_dirac_zero σ ⟨hσ.1.le, hσ.2.le⟩)]
  exact congrFun (derivWithin_const (𝕜 := ℝ) (F := ℝ) (Iio σ) 0) σ
end AuxD
open AuxD
theorem isTypeLaw_dirac (a : ℝ) (ha : 0 ≤ a) : IsTypeLaw (Measure.dirac a) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp [Set.indicator_of_notMem (show a ∉ Iio 0 from not_lt.mpr ha)]
  · exact integrable_dirac (by simp)
theorem virtualValue_dirac (a : ℝ) (ha : 0 ≤ a) (v : ℝ) :
    virtualValue (Measure.dirac a) v = if a ≤ v then ((a : ℝ) : EReal) else ⊥ := by
  unfold virtualValue
  have hset : {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ buyerQuantile (Measure.dirac a) ρ ≤ v} =
      if a ≤ v then Ioo 0 1 else ∅ := by
    ext ρ
    split_ifs with h
    · simp only [mem_ofPred_eq]
      constructor
      · exact fun h' => h'.1
      · intro hρ; exact ⟨hρ, by rw [buyerQuantile_dirac a ρ hρ]; exact h⟩
    · simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hρ; rw [buyerQuantile_dirac a ρ hρ]; exact h
  rw [hset]
  split_ifs with h
  · have : (fun ρ : ℝ => ((ironedSlopeBuyer (Measure.dirac a) ρ : ℝ) : EReal)) '' Ioo 0 1 =
        {((a : ℝ) : EReal)} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨ρ, hρ, rfl⟩; rw [ironedSlopeBuyer_dirac a ρ hρ]
      · rintro rfl; exact ⟨1/2, ⟨by norm_num, by norm_num⟩, by
          rw [ironedSlopeBuyer_dirac a _ ⟨by norm_num, by norm_num⟩]⟩
    rw [this, sSup_singleton]
  · simp
theorem virtualCost_dirac_zero (c : ℝ) :
    virtualCost (Measure.dirac 0) c = if c ≤ 0 then 0 else ⊤ := by
  unfold virtualCost
  have hset : {σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ c ≤ sellerQuantile (Measure.dirac 0) σ} =
      if c ≤ 0 then Ioo 0 1 else ∅ := by
    ext σ
    split_ifs with h
    · simp only [mem_ofPred_eq]
      constructor
      · exact fun h' => h'.1
      · intro hσ; exact ⟨hσ, by rw [sellerQuantile_dirac 0 σ hσ]; exact h⟩
    · simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hσ; rw [sellerQuantile_dirac 0 σ hσ]; exact h
  rw [hset]
  split_ifs with h
  · have : (fun σ : ℝ => ((ironedSlopeSeller (Measure.dirac 0) σ : ℝ) : EReal)) '' Ioo 0 1 =
        {(0 : EReal)} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨σ, hσ, rfl⟩; rw [ironedSlopeSeller_dirac_zero σ hσ]; simp
      · rintro rfl; exact ⟨1/2, ⟨by norm_num, by norm_num⟩, by
          rw [ironedSlopeSeller_dirac_zero _ ⟨by norm_num, by norm_num⟩]; simp⟩
    rw [this, sInf_singleton]
  · simp
theorem regularBuyer_dirac (a : ℝ) (ha : 0 ≤ a) : IsRegularBuyerLaw (Measure.dirac a) := by
  unfold IsRegularBuyerLaw
  refine ((LinearMap.mulLeft ℝ a).concaveOn (convex_Icc 0 1)).congr ?_
  intro x hx
  simp only [LinearMap.mulLeft_apply]
  unfold revCurveLin
  split_ifs with h
  · have hb : h.choose = a := by
      have h1 := h.choose_spec.1
      by_contra hne
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (show a ∉ ({h.choose} : Set ℝ) from fun h' => hne h'.symm)] at h1
      simp at h1
    simp only [hb]
    have h0 : (Measure.dirac a).real (Ioi a) = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
      simp [Set.indicator_of_notMem (show a ∉ Ioi a from lt_irrefl a)]
    have h1 : (Measure.dirac a).real (Ici a) = 1 := by rw [dirac_real_Ici]; simp
    rw [h0, h1, revCurve_dirac a 0 ⟨le_refl _, by norm_num⟩, revCurve_dirac a 1 ⟨by norm_num, le_refl _⟩]
    ring
  · rw [revCurve_dirac a x hx]
theorem regularSeller_dirac_zero : IsRegularSellerLaw (Measure.dirac 0) := by
  unfold IsRegularSellerLaw
  refine (convexOn_const (0 : ℝ) (convex_Ico 0 1)).congr ?_
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  unfold costCurveLin
  split_ifs with h
  · have hb : h.choose = 0 := by
      have h1 := h.choose_spec.1
      by_contra hne
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (show (0:ℝ) ∉ ({h.choose} : Set ℝ) from fun h' => hne h'.symm)] at h1
      simp at h1
    simp only [hb]
    have h0 : (Measure.dirac (0:ℝ)).real (Iio 0) = 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
      simp
    have h1 : (Measure.dirac (0:ℝ)).real (Iic 0) = 1 := by rw [dirac_real_Iic]; simp
    rw [h0, h1, costCurve_dirac_zero 0 ⟨le_refl _, by norm_num⟩,
      costCurve_dirac_zero 1 ⟨by norm_num, le_refl _⟩]
    simp
  · rw [costCurve_dirac_zero x hx']; simp
theorem supported_dirac (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : IsSupportedOnUnit (Measure.dirac a) := by
  unfold IsSupportedOnUnit
  rw [Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_mem (show a ∈ Icc (0 : ℝ) 1 from ⟨ha0, ha1⟩)]
  simp
end MatchingGFT.TightE.Dirac

end

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Tight
noncomputable def tLam (L : ℝ) (N : ℕ) : ℝ := max L ((N : ℝ) * cappedD L)
noncomputable def tightMarket (L : ℝ) (N : ℕ) : Market (Fin (N + 1)) (Fin (N + 1)) where
  edges := Finset.univ.image fun k => (k, k)
  family :=
    ((Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).image fun k => (k, k)).powerset ∪ {{(0, 0)}}
  buyerLaw := fun k => if k = 0 then Measure.dirac ((N : ℝ) * cappedD L / tLam L N)
    else (cappedBuyerLaw L).map fun x => x / tLam L N
  sellerLaw := fun k => if k = 0 then Measure.dirac 0
    else (cappedSellerLaw L).map fun x => x / tLam L N
noncomputable def chebP (L : ℝ) (N : ℕ) : ℝ := L ^ 2 / ((N : ℝ) * (cappedD L - cappedPS L) ^ 2)
end MatchingGFT.TightE.Tight

end

section

open MeasureTheory Set ProbabilityTheory
namespace MatchingGFT.TightE.Tight
theorem cappedPS_pos (L : ℝ) (hL : 2 ≤ L) : 0 < cappedPS L := by
  rw [(lemma_4_2 L hL).2.2.2.2.2.2.2.2.1]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have : 0 ≤ (L - 2) / Real.exp 1 := div_nonneg (by linarith) he.le
  positivity
theorem cappedD_pos (L : ℝ) (hL : 2 ≤ L) : 0 < cappedD L := by
  unfold cappedD
  have := cappedPS_pos L hL
  have : 0 < 1 / L := by positivity
  positivity
theorem tLam_pos (L : ℝ) (hL : 2 ≤ L) (N : ℕ) : 0 < tLam L N :=
  lt_of_lt_of_le (by linarith) (le_max_left _ _)
namespace AuxTV
theorem exp_Iio : expMeasure 1 (Iio 0) = 0 := by
  unfold expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)
    (fun x hx => gammaPDF_of_neg hx)]
  simp
theorem exp_prob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
theorem exp_Ici : expMeasure 1 (Ici 0) = 1 := by
  have := exp_prob
  rw [← prob_compl_eq_zero_iff measurableSet_Ici, compl_Ici]
  exact exp_Iio
theorem exp_ae_nonneg : ∀ᵐ x ∂(expMeasure 1), 0 ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact exp_Iio
end AuxTV
open AuxTV in
theorem cappedBuyerLaw_typeLaw (L : ℝ) (hL : 2 ≤ L) : IsTypeLaw (cappedBuyerLaw L) := by
  have := exp_prob
  have hm : Measurable fun x : ℝ => min x L := measurable_id.min measurable_const
  refine ⟨?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hm.aemeasurable
  · unfold cappedBuyerLaw
    rw [Measure.map_apply hm measurableSet_Iio]
    refine measure_mono_null (fun x hx => ?_) exp_Iio
    simp only [mem_preimage, mem_Iio, min_lt_iff] at hx ⊢
    rcases hx with h | h
    · exact h
    · linarith
  · unfold cappedBuyerLaw
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    refine Integrable.of_bound (C := L) (by fun_prop) ?_
    filter_upwards [exp_ae_nonneg] with x hx
    simp only [Function.comp, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ min x L := le_min hx (by linarith)
      linarith
    · exact min_le_right _ _
open AuxTV in
theorem cappedSellerLaw_typeLaw (L : ℝ) (hL : 2 ≤ L) : IsTypeLaw (cappedSellerLaw L) := by
  have := exp_prob
  have hm : Measurable fun y : ℝ => L - min y L := measurable_const.sub (measurable_id.min measurable_const)
  refine ⟨?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hm.aemeasurable
  · unfold cappedSellerLaw
    rw [Measure.map_apply hm measurableSet_Iio]
    convert measure_empty (μ := expMeasure 1)
    ext y
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt, sub_nonneg]
    exact min_le_right _ _
  · unfold cappedSellerLaw
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    refine Integrable.of_bound (C := L) (by fun_prop) ?_
    filter_upwards [exp_ae_nonneg] with x hx
    simp only [Function.comp, Real.norm_eq_abs]
    rw [abs_le]
    have h1 : min x L ≤ L := min_le_right _ _
    have h2 : (0 : ℝ) ≤ min x L := le_min hx (by linarith)
    constructor <;> linarith
open AuxTV in
theorem cappedBuyerLaw_support (L : ℝ) (hL : 2 ≤ L) : cappedBuyerLaw L (Icc 0 L) = 1 := by
  have hm : Measurable fun x : ℝ => min x L := measurable_id.min measurable_const
  unfold cappedBuyerLaw
  rw [Measure.map_apply hm measurableSet_Icc]
  convert exp_Ici using 2
  ext x
  simp only [mem_preimage, mem_Icc, mem_Ici, le_min_iff, min_le_iff, le_refl, or_true, and_true]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by linarith⟩
open AuxTV in
theorem cappedSellerLaw_support (L : ℝ) (hL : 2 ≤ L) : cappedSellerLaw L (Icc 0 L) = 1 := by
  have hm : Measurable fun y : ℝ => L - min y L :=
    measurable_const.sub (measurable_id.min measurable_const)
  unfold cappedSellerLaw
  rw [Measure.map_apply hm measurableSet_Icc]
  convert exp_Ici using 2
  ext x
  simp only [mem_preimage, mem_Icc, mem_Ici, sub_nonneg, min_le_iff, le_refl, or_true, true_and,
    tsub_le_iff_right, le_add_iff_nonneg_right, le_min_iff]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h; exact ⟨h, by linarith⟩
namespace AuxTV
theorem mem_family (L : ℝ) (N : ℕ) (M : Finset (Fin (N + 1) × Fin (N + 1))) :
    M ∈ (tightMarket L N).family ↔
      (M ⊆ (Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).image fun k => (k, k)) ∨
        M = {(0, 0)} := by
  simp [tightMarket, or_comm]
theorem mem_edges (L : ℝ) (N : ℕ) (e : Fin (N + 1) × Fin (N + 1)) :
    e ∈ (tightMarket L N).edges ↔ e.1 = e.2 := by
  simp only [tightMarket, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · intro h; exact ⟨e.1, by ext <;> simp [h]⟩
theorem family_diag (L : ℝ) (N : ℕ) (M : Finset (Fin (N + 1) × Fin (N + 1)))
    (hM : M ∈ (tightMarket L N).family) : ∀ e ∈ M, e.1 = e.2 := by
  rw [mem_family] at hM
  intro e he
  rcases hM with h | h
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (h he); rfl
  · rw [h, Finset.mem_singleton] at he; rw [he]
theorem isMatching_of_diag (L : ℝ) (N : ℕ) (M : Finset (Fin (N + 1) × Fin (N + 1)))
    (h : ∀ e ∈ M, e.1 = e.2) : IsMatching (tightMarket L N).edges M := by
  refine ⟨fun e he => (mem_edges L N e).2 (h e he), ?_⟩
  intro e he e' he' hee
  have h1 := h e he; have h2 := h e' he'
  rcases hee with hh | hh
  · exact Prod.ext hh (by rw [← h1, ← h2, hh])
  · exact Prod.ext (by rw [h1, h2, hh]) hh
theorem card_R (N : ℕ) :
    ((Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).image fun k => (k, k)).card = N := by
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
  rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
end AuxTV
open AuxTV in
theorem tight_valid (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N) :
    (tightMarket L N).IsValid ∧
    (∀ i, IsRegularBuyerLaw ((tightMarket L N).buyerLaw i) ∧
      IsSupportedOnUnit ((tightMarket L N).buyerLaw i)) ∧
    (∀ j, IsRegularSellerLaw ((tightMarket L N).sellerLaw j) ∧
      IsSupportedOnUnit ((tightMarket L N).sellerLaw j)) ∧
    HasDisjointEdges (tightMarket L N) ∧ IsKnapsackFeasibility (tightMarket L N) := by
  have hΛ := tLam_pos L hL N
  have hd := cappedD_pos L hL
  have ha0 : 0 ≤ (N : ℝ) * cappedD L / tLam L N := by positivity
  have ha1 : (N : ℝ) * cappedD L / tLam L N ≤ 1 := by
    rw [div_le_one hΛ]; exact le_max_right _ _
  have hLΛ : L ≤ tLam L N := le_max_left _ _
  have hreg := lemma_4_2 L hL
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro M hM; exact isMatching_of_diag L N M (family_diag L N M hM)
  · exact ⟨∅, (mem_family L N ∅).2 (Or.inl (Finset.empty_subset _))⟩
  · intro M hM M' hM'
    rw [mem_family] at hM ⊢
    rcases hM with h | h
    · exact Or.inl (hM'.trans h)
    · rw [h, Finset.subset_singleton_iff] at hM'
      rcases hM' with h' | h'
      · exact Or.inl (h' ▸ Finset.empty_subset _)
      · exact Or.inr h'
  · intro i
    by_cases hi : i = 0
    · simp only [tightMarket, hi, if_true]; exact Dirac.isTypeLaw_dirac _ ha0
    · simp only [tightMarket, hi, if_false]
      exact Scale.isTypeLaw_scale (cappedBuyerLaw_typeLaw L hL) _ hΛ
  · intro j
    by_cases hj : j = 0
    · simp only [tightMarket, hj, if_true]; exact Dirac.isTypeLaw_dirac 0 le_rfl
    · simp only [tightMarket, hj, if_false]
      exact Scale.isTypeLaw_scale (cappedSellerLaw_typeLaw L hL) _ hΛ
  · intro i
    by_cases hi : i = 0
    · simp only [tightMarket, hi, if_true]
      exact ⟨Dirac.regularBuyer_dirac _ ha0, Dirac.supported_dirac _ ha0 ha1⟩
    · simp only [tightMarket, hi, if_false]
      exact ⟨Scale.regularBuyer_scale (cappedBuyerLaw_typeLaw L hL) _ hΛ hreg.1,
        Scale.supported_scale (cappedBuyerLaw_typeLaw L hL) L _ hΛ hLΛ (cappedBuyerLaw_support L hL)⟩
  · intro j
    by_cases hj : j = 0
    · simp only [tightMarket, hj, if_true]
      exact ⟨Dirac.regularSeller_dirac_zero, Dirac.supported_dirac 0 le_rfl zero_le_one⟩
    · simp only [tightMarket, hj, if_false]
      exact ⟨Scale.regularSeller_scale (cappedSellerLaw_typeLaw L hL) _ hΛ hreg.2.1,
        Scale.supported_scale (cappedSellerLaw_typeLaw L hL) L _ hΛ hLΛ
          (cappedSellerLaw_support L hL)⟩
  · intro e he e' he' hne
    rw [mem_edges] at he he'
    refine ⟨fun h => hne ?_, fun h => hne ?_⟩
    · exact Prod.ext h (by rw [← he, ← he', h])
    · exact Prod.ext (by rw [he, he', h]) h
  · classical
    refine ⟨fun e => if e = (0, 0) then (N : ℝ) else 1, N, fun e => by dsimp only; split_ifs <;> positivity,
      by positivity, ?_⟩
    intro M
    set R := (Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).image fun k => (k, k) with hR
    have h00 : ((0 : Fin (N + 1)), (0 : Fin (N + 1))) ∉ R := by
      simp [hR]
    rw [mem_family]
    constructor
    · rintro (h | h)
      · refine ⟨isMatching_of_diag L N M (fun e he => ?_), ?_⟩
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (h he); rfl
        · have hz : ∀ e ∈ M, (if e = (0, 0) then (N : ℝ) else 1) = 1 := by
            intro e he
            rw [if_neg]; rintro rfl; exact h00 (h he)
          rw [Finset.sum_congr rfl hz, Finset.sum_const, nsmul_eq_mul, mul_one]
          have := Finset.card_le_card h
          rw [card_R] at this
          exact_mod_cast this
      · subst h
        refine ⟨isMatching_of_diag L N _ (by simp), by simp⟩
    · rintro ⟨hmat, hsum⟩
      by_cases h0 : ((0 : Fin (N + 1)), (0 : Fin (N + 1))) ∈ M
      · right
        rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase _ _), if_pos rfl] at hsum
        have hz : ∀ e ∈ M.erase (0, 0), (if e = (0, 0) then (N : ℝ) else 1) = 1 := by
          intro e he
          rw [if_neg (Finset.ne_of_mem_erase he)]
        rw [Finset.sum_congr rfl hz, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
        have hc : (M.erase (0, 0)).card = 0 := by
          have : ((M.erase (0, 0)).card : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
        rw [Finset.card_eq_zero] at hc
        rw [← Finset.insert_erase h0, hc]; rfl
      · left
        intro e he
        have hd := (mem_edges L N e).1 (hmat.1 he)
        show e ∈ R
        rw [hR, Finset.mem_image]
        refine ⟨e.1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rintro h1
          apply h0
          have : e = (0, 0) := Prod.ext h1 (by rw [← hd, h1])
          rw [← this]; exact he
        · exact Prod.ext rfl hd
end MatchingGFT.TightE.Tight

end

section

open MeasureTheory Set ProbabilityTheory
namespace MatchingGFT.TightE.Tight
namespace AuxTP
theorem cheb_pi {ι : Type*} [Fintype ι] (μ : ι → Measure (ℝ × ℝ)) [∀ k, IsProbabilityMeasure (μ k)]
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (s : Finset ι) (a b : ℝ)
    (hb : ∀ k ∈ s, ∀ᵐ x ∂(μ k), f x ∈ Icc 0 b) (hmean : ∀ k ∈ s, ∫ x, f x ∂(μ k) = a)
    (thr : ℝ) (hthr : s.card * a < thr) :
    (Measure.pi μ).real {ω | thr ≤ ∑ k ∈ s, f (ω k)} ≤
      s.card * (b / 2) ^ 2 / (thr - s.card * a) ^ 2 := by
  set P := Measure.pi μ
  let Y : ι → (ι → ℝ × ℝ) → ℝ := fun k ω => f (ω k)
  have hYm : ∀ k, Measurable (Y k) := fun k => hf.comp (measurable_pi_apply k)
  have hYb : ∀ k ∈ s, ∀ᵐ ω ∂P, Y k ω ∈ Icc 0 b := fun k hk =>
    (measurePreserving_eval μ k).quasiMeasurePreserving.ae (hb k hk)
  have hYL : ∀ k ∈ s, MemLp (Y k) 2 P := by
    intro k hk
    refine MemLp.of_bound (hYm k).aestronglyMeasurable b ?_
    filter_upwards [hYb k hk] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hω.1, hω.2], hω.2⟩
  have hYE : ∀ k ∈ s, ∫ ω, Y k ω ∂P = a := by
    intro k hk
    rw [← hmean k hk, ← (measurePreserving_eval μ k).map_eq,
      integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable]
  let X : (ι → ℝ × ℝ) → ℝ := ∑ k ∈ s, Y k
  have hXapp : ∀ ω, X ω = ∑ k ∈ s, f (ω k) := fun ω => by simp [X, Y, Finset.sum_apply]
  have hXL : MemLp X 2 P := memLp_finsetSum' s hYL
  have hXE : ∫ ω, X ω ∂P = s.card * a := by
    have : X = fun ω => ∑ k ∈ s, Y k ω := funext hXapp
    rw [this, integral_finsetSum s (fun k hk => (hYL k hk).integrable one_le_two)]
    rw [Finset.sum_congr rfl hYE]; simp
  have hind : iIndepFun Y P := iIndepFun_pi (fun k => hf.aemeasurable)
  have hVar : variance X P = ∑ k ∈ s, variance (Y k) P :=
    IndepFun.variance_sum hYL (fun i _ j _ hij => hind.indepFun hij)
  have hVk : ∀ k ∈ s, variance (Y k) P ≤ (b / 2) ^ 2 := by
    intro k hk
    have := variance_le_sq_of_bounded (hYb k hk) (hYm k).aemeasurable
    simpa using this
  have hVle : variance X P ≤ s.card * (b / 2) ^ 2 := by
    rw [hVar]
    calc ∑ k ∈ s, variance (Y k) P ≤ ∑ k ∈ s, (b / 2) ^ 2 := Finset.sum_le_sum hVk
      _ = s.card * (b / 2) ^ 2 := by simp
  have hc : 0 < thr - s.card * a := by linarith
  have hcheb := meas_ge_le_variance_div_sq hXL hc
  have hsub : {ω | thr ≤ ∑ k ∈ s, f (ω k)} ⊆ {ω | thr - s.card * a ≤ |X ω - ∫ ω, X ω ∂P|} := by
    intro ω hω
    change thr ≤ ∑ k ∈ s, f (ω k) at hω
    change thr - s.card * a ≤ |X ω - ∫ ω, X ω ∂P|
    rw [hXE, hXapp]
    exact le_trans (by linarith) (le_abs_self _)
  have h1 : P {ω | thr ≤ ∑ k ∈ s, f (ω k)} ≤
      ENNReal.ofReal (variance X P / (thr - s.card * a) ^ 2) := (measure_mono hsub).trans hcheb
  have h2 : P.real {ω | thr ≤ ∑ k ∈ s, f (ω k)} ≤ variance X P / (thr - s.card * a) ^ 2 := by
    rw [measureReal_def]
    calc (P {ω | thr ≤ ∑ k ∈ s, f (ω k)}).toReal
        ≤ (ENNReal.ofReal (variance X P / (thr - s.card * a) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      _ = _ := ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  exact h2.trans (div_le_div_of_nonneg_right hVle (sq_nonneg _))
theorem coe_max' (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_max
theorem ereal_scale (r : ℝ) (hr : 0 < r) (x : EReal) (y : ℝ) :
    (max ((r : EReal) * x - ((r * y : ℝ) : EReal)) 0).toReal = r * (max (x - (y : EReal)) 0).toReal := by
  induction x using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hr]
  | top => simp [-EReal.coe_mul, EReal.coe_mul_top_of_pos hr]
  | coe z =>
    rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_zero, ← coe_max',
      ← coe_max', EReal.toReal_coe, EReal.toReal_coe, ← mul_sub, mul_max_of_nonneg _ _ hr.le,
      mul_zero]
theorem ereal_scale2 (r : ℝ) (hr : 0 < r) (x : EReal) (y : ℝ) :
    (max (((r * y : ℝ) : EReal) - (r : EReal) * x) 0).toReal = r * (max ((y : EReal) - x) 0).toReal := by
  induction x using EReal.rec with
  | bot => simp [-EReal.coe_mul, EReal.coe_mul_bot_of_pos hr]
  | top => simp [EReal.coe_mul_top_of_pos hr]
  | coe z =>
    rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_zero, ← coe_max',
      ← coe_max', EReal.toReal_coe, EReal.toReal_coe, ← mul_sub, mul_max_of_nonneg _ _ hr.le,
      mul_zero]
theorem bound_aux (x : EReal) (v c : ℝ) (hx : x ≤ (v : EReal)) (hc : 0 ≤ c) (hv : 0 ≤ v) :
    (max (x - (c : EReal)) 0).toReal ∈ Icc 0 v := by
  induction x using EReal.rec with
  | bot => simp [hv]
  | top => simp at hx
  | coe z =>
    have hz : z ≤ v := EReal.coe_le_coe_iff.1 hx
    rw [← EReal.coe_sub, ← EReal.coe_zero, ← coe_max', EReal.toReal_coe]
    exact ⟨le_max_right _ _, max_le (by linarith) hv⟩
theorem bound_aux2 (x : EReal) (v c : ℝ) (hx : (c : EReal) ≤ x) (hc : 0 ≤ c) (hv : 0 ≤ v) :
    (max ((v : EReal) - x) 0).toReal ∈ Icc 0 v := by
  induction x using EReal.rec with
  | bot => simp at hx
  | top => simp [hv]
  | coe z =>
    have hz : c ≤ z := EReal.coe_le_coe_iff.1 hx
    rw [← EReal.coe_sub, ← EReal.coe_zero, ← coe_max', EReal.toReal_coe]
    exact ⟨le_max_right _ _, max_le (by linarith) hv⟩
theorem meas_fS (F : Measure ℝ) :
    Measurable fun x : ℝ × ℝ => (max (virtualValue F x.1 - ((x.2 : ℝ) : EReal)) 0).toReal := by
  have h1 : Measurable fun x : ℝ × ℝ => virtualValue F x.1 :=
    (VV.measurable_virtualValue F).comp measurable_fst
  have h2 : Measurable fun x : ℝ × ℝ => ((x.2 : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp measurable_snd
  have h3 : Measurable fun x : ℝ × ℝ => virtualValue F x.1 - ((x.2 : ℝ) : EReal) := by
    simp_rw [sub_eq_add_neg]; exact h1.add h2.neg
  exact (h3.max measurable_const).ereal_toReal
theorem meas_fB (G : Measure ℝ) :
    Measurable fun x : ℝ × ℝ => (max (((x.1 : ℝ) : EReal) - virtualCost G x.2) 0).toReal := by
  have h1 : Measurable fun x : ℝ × ℝ => virtualCost G x.2 :=
    (VV.measurable_virtualCost G).comp measurable_snd
  have h2 : Measurable fun x : ℝ × ℝ => ((x.1 : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp measurable_fst
  have h3 : Measurable fun x : ℝ × ℝ => ((x.1 : ℝ) : EReal) - virtualCost G x.2 := by
    simp_rw [sub_eq_add_neg]; exact h2.add h1.neg
  exact (h3.max measurable_const).ereal_toReal
theorem card_s (N : ℕ) : (Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).card = N := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
theorem typeLaws (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N) :
    (∀ k, IsProbabilityMeasure ((tightMarket L N).buyerLaw k)) ∧
      ∀ k, IsProbabilityMeasure ((tightMarket L N).sellerLaw k) :=
  ⟨fun k => ((tight_valid L hL N hN).1.buyerLaw_valid k).1,
    fun k => ((tight_valid L hL N hN).1.sellerLaw_valid k).1⟩
theorem transport (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N)
    (s : Finset (Fin (N + 1))) (g : ℝ × ℝ → ℝ) (thr : ℝ) :
    haveI := (typeLaws L hL N hN).1
    haveI := (typeLaws L hL N hN).2
    (typeMeasure (tightMarket L N)).real {t | thr ≤ ∑ k ∈ s, g (t.1 k, t.2 k)} =
      (Measure.pi fun k => ((tightMarket L N).buyerLaw k).prod ((tightMarket L N).sellerLaw k)).real
        {ω | thr ≤ ∑ k ∈ s, g (ω k)} := by
  have := (typeLaws L hL N hN).1
  have := (typeLaws L hL N hN).2
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (N + 1))
    (tightMarket L N).buyerLaw (tightMarket L N).sellerLaw
  have heq : typeMeasure (tightMarket L N) =
      (Measure.pi fun k => ((tightMarket L N).buyerLaw k).prod ((tightMarket L N).sellerLaw k)).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (N + 1))) := hmp.map_eq.symm
  rw [heq, measureReal_def, measureReal_def, MeasurableEquiv.map_apply]
  rfl
theorem support_scaled (F : Measure ℝ) (L Λ : ℝ) (hΛ : 0 < Λ) (h : F (Icc 0 L) = 1) :
    (F.map fun x => x / Λ) (Icc 0 (L / Λ)) = 1 := by
  rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ => x / Λ) measurableSet_Icc]
  convert h using 2
  ext x
  simp only [mem_preimage, mem_Icc]
  rw [div_le_div_iff_of_pos_right hΛ, le_div_iff₀ hΛ, zero_mul]
theorem ae_box (L : ℝ) (hL : 2 ≤ L) (Λ : ℝ) (hΛ : 0 < Λ) :
    haveI := (cappedBuyerLaw_typeLaw L hL).1
    haveI := (cappedSellerLaw_typeLaw L hL).1
    ∀ᵐ x ∂(((cappedBuyerLaw L).map fun x => x / Λ).prod ((cappedSellerLaw L).map fun x => x / Λ)),
      x ∈ Icc 0 (L / Λ) ×ˢ Icc 0 (L / Λ) := by
  have := (cappedBuyerLaw_typeLaw L hL).1
  have := (cappedSellerLaw_typeLaw L hL).1
  haveI : IsProbabilityMeasure ((cappedBuyerLaw L).map fun x => x / Λ) :=
    Measure.isProbabilityMeasure_map (measurable_id.div_const Λ).aemeasurable
  haveI : IsProbabilityMeasure ((cappedSellerLaw L).map fun x => x / Λ) :=
    Measure.isProbabilityMeasure_map (measurable_id.div_const Λ).aemeasurable
  have h1 : (((cappedBuyerLaw L).map fun x => x / Λ).prod ((cappedSellerLaw L).map fun x => x / Λ))
      (Icc 0 (L / Λ) ×ˢ Icc 0 (L / Λ)) = 1 := by
    rw [Measure.prod_prod, support_scaled _ L Λ hΛ (cappedBuyerLaw_support L hL),
      support_scaled _ L Λ hΛ (cappedSellerLaw_support L hL), one_mul]
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (measurableSet_Icc.prod measurableSet_Icc)).2 h1
theorem pair_map (L : ℝ) (hL : 2 ≤ L) (Λ : ℝ) :
    ((cappedBuyerLaw L).map fun x => x / Λ).prod ((cappedSellerLaw L).map fun x => x / Λ) =
      (cappedPairLaw L).map (Prod.map (fun x => x / Λ) (fun x => x / Λ)) := by
  have := (cappedBuyerLaw_typeLaw L hL).1
  have := (cappedSellerLaw_typeLaw L hL).1
  exact Measure.map_prod_map _ _ (measurable_id.div_const Λ) (measurable_id.div_const Λ)
theorem mean_S (L : ℝ) (hL : 2 ≤ L) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∫ x, (max (virtualValue ((cappedBuyerLaw L).map fun x => x / Λ) x.1 - ((x.2 : ℝ) : EReal)) 0).toReal
      ∂(((cappedBuyerLaw L).map fun x => x / Λ).prod ((cappedSellerLaw L).map fun x => x / Λ)) =
      cappedPS L / Λ := by
  rw [pair_map L hL Λ, integral_map (by fun_prop) (meas_fS _).aestronglyMeasurable]
  have hpt : ∀ x : ℝ × ℝ,
      (max (virtualValue ((cappedBuyerLaw L).map fun x => x / Λ) (Prod.map (fun x => x / Λ)
        (fun x => x / Λ) x).1 - (((Prod.map (fun x => x / Λ) (fun x => x / Λ) x).2 : ℝ) : EReal)) 0).toReal
        = Λ⁻¹ * (max (virtualValue (cappedBuyerLaw L) x.1 - ((x.2 : ℝ) : EReal)) 0).toReal := by
    intro x
    simp only [Prod.map]
    rw [Scale.virtualValue_scale (cappedBuyerLaw_typeLaw L hL) Λ hΛ, mul_div_cancel₀ _ hΛ.ne',
      div_eq_inv_mul x.2]
    exact ereal_scale Λ⁻¹ (inv_pos.2 hΛ) _ _
  simp_rw [hpt]
  rw [integral_const_mul, cappedPS, cappedPairLaw, div_eq_inv_mul]
theorem mean_B (L : ℝ) (hL : 2 ≤ L) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∫ x, (max (((x.1 : ℝ) : EReal) - virtualCost ((cappedSellerLaw L).map fun x => x / Λ) x.2) 0).toReal
      ∂(((cappedBuyerLaw L).map fun x => x / Λ).prod ((cappedSellerLaw L).map fun x => x / Λ)) =
      cappedPS L / Λ := by
  rw [pair_map L hL Λ, integral_map (by fun_prop) (meas_fB _).aestronglyMeasurable]
  have hpt : ∀ x : ℝ × ℝ,
      (max ((((Prod.map (fun x => x / Λ) (fun x => x / Λ) x).1 : ℝ) : EReal) -
        virtualCost ((cappedSellerLaw L).map fun x => x / Λ)
          (Prod.map (fun x => x / Λ) (fun x => x / Λ) x).2) 0).toReal
        = Λ⁻¹ * (max (((x.1 : ℝ) : EReal) - virtualCost (cappedSellerLaw L) x.2) 0).toReal := by
    intro x
    simp only [Prod.map]
    rw [Scale.virtualCost_scale (cappedSellerLaw_typeLaw L hL) Λ hΛ, mul_div_cancel₀ _ hΛ.ne',
      div_eq_inv_mul x.1]
    exact ereal_scale2 Λ⁻¹ (inv_pos.2 hΛ) _ _
  simp_rw [hpt]
  rw [integral_const_mul, (section_4_2_display L hL).1, cappedPB, cappedPairLaw, div_eq_inv_mul]
theorem final_arith (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N) (Λ : ℝ) (hΛ : 0 < Λ) (p d : ℝ)
    (hpd : p < d) :
    (N : ℝ) * (L / Λ / 2) ^ 2 / ((N : ℝ) * d / Λ - (N : ℝ) * (p / Λ)) ^ 2 ≤
      L ^ 2 / ((N : ℝ) * (d - p) ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdp : 0 < d - p := by linarith
  have : (N : ℝ) * (L / Λ / 2) ^ 2 / ((N : ℝ) * d / Λ - (N : ℝ) * (p / Λ)) ^ 2 =
      L ^ 2 / (4 * ((N : ℝ) * (d - p) ^ 2)) := by
    field_simp
    ring
  rw [this]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  have : 0 < (N : ℝ) * (d - p) ^ 2 := by positivity
  linarith
end AuxTP
open AuxTP in
theorem tight_prob_S (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N) :
    (typeMeasure (tightMarket L N)).real {t | (N : ℝ) * cappedD L / tLam L N ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0),
        (max (virtualValue ((tightMarket L N).buyerLaw k) (t.1 k) - ((t.2 k : ℝ) : EReal)) 0).toReal}
      ≤ chebP L N := by
  have := (typeLaws L hL N hN).1
  have := (typeLaws L hL N hN).2
  have hΛ := tLam_pos L hL N
  set Λ := tLam L N with hΛdef
  set s := Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0) with hs
  set Fm := (cappedBuyerLaw L).map fun x => x / Λ
  set Gm := (cappedSellerLaw L).map fun x => x / Λ
  set f : ℝ × ℝ → ℝ := fun x => (max (virtualValue Fm x.1 - ((x.2 : ℝ) : EReal)) 0).toReal with hf
  have hB : ∀ k ∈ s, (tightMarket L N).buyerLaw k = Fm := fun k hk =>
    if_neg (Finset.mem_filter.1 hk).2
  have hS : ∀ k ∈ s, (tightMarket L N).sellerLaw k = Gm := fun k hk =>
    if_neg (Finset.mem_filter.1 hk).2
  have hset : {t : Profile (Fin (N + 1)) (Fin (N + 1)) | (N : ℝ) * cappedD L / Λ ≤
      ∑ k ∈ s, (max (virtualValue ((tightMarket L N).buyerLaw k) (t.1 k) - ((t.2 k : ℝ) : EReal)) 0).toReal}
      = {t | (N : ℝ) * cappedD L / Λ ≤ ∑ k ∈ s, f (t.1 k, t.2 k)} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    rw [Finset.sum_congr rfl (fun k hk => by rw [hB k hk])]
  rw [hset, transport L hL N hN s f]
  have hpd := (section_4_2_display L hL)
  have hpd' : cappedPS L < cappedD L := hpd.1 ▸ hpd.2.1
  have hcard := card_s N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine (cheb_pi _ f (meas_fS Fm) s (cappedPS L / Λ) (L / Λ) ?_ ?_ _ ?_).trans ?_
  · intro k hk
    rw [hB k hk, hS k hk]
    filter_upwards [ae_box L hL Λ hΛ] with x hx
    have hv := VV.virtualValue_le (Scale.isTypeLaw_scale (cappedBuyerLaw_typeLaw L hL) Λ hΛ) x.1
    exact bound_aux _ x.1 x.2 hv hx.2.1 hx.1.1 |> fun h => ⟨h.1, h.2.trans hx.1.2⟩
  · intro k hk
    rw [hB k hk, hS k hk]
    exact mean_S L hL Λ hΛ
  · rw [hcard]
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hpd' hΛ) hN'
  · rw [hcard, chebP]
    convert final_arith L hL N hN Λ hΛ (cappedPS L) (cappedD L) hpd' using 2
open AuxTP in
theorem tight_prob_B (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N) :
    (typeMeasure (tightMarket L N)).real {t | (N : ℝ) * cappedD L / tLam L N ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0),
        (max (((t.1 k : ℝ) : EReal) - virtualCost ((tightMarket L N).sellerLaw k) (t.2 k)) 0).toReal}
      ≤ chebP L N := by
  have := (typeLaws L hL N hN).1
  have := (typeLaws L hL N hN).2
  have hΛ := tLam_pos L hL N
  set Λ := tLam L N with hΛdef
  set s := Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0) with hs
  set Fm := (cappedBuyerLaw L).map fun x => x / Λ
  set Gm := (cappedSellerLaw L).map fun x => x / Λ
  set f : ℝ × ℝ → ℝ := fun x => (max (((x.1 : ℝ) : EReal) - virtualCost Gm x.2) 0).toReal with hf
  have hB : ∀ k ∈ s, (tightMarket L N).buyerLaw k = Fm := fun k hk =>
    if_neg (Finset.mem_filter.1 hk).2
  have hS : ∀ k ∈ s, (tightMarket L N).sellerLaw k = Gm := fun k hk =>
    if_neg (Finset.mem_filter.1 hk).2
  have hset : {t : Profile (Fin (N + 1)) (Fin (N + 1)) | (N : ℝ) * cappedD L / Λ ≤
      ∑ k ∈ s, (max (((t.1 k : ℝ) : EReal) - virtualCost ((tightMarket L N).sellerLaw k) (t.2 k)) 0).toReal}
      = {t | (N : ℝ) * cappedD L / Λ ≤ ∑ k ∈ s, f (t.1 k, t.2 k)} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    rw [Finset.sum_congr rfl (fun k hk => by rw [hS k hk])]
  rw [hset, transport L hL N hN s f]
  have hpd := (section_4_2_display L hL)
  have hpd' : cappedPS L < cappedD L := hpd.1 ▸ hpd.2.1
  have hcard := card_s N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine (cheb_pi _ f (meas_fB Gm) s (cappedPS L / Λ) (L / Λ) ?_ ?_ _ ?_).trans ?_
  · intro k hk
    rw [hB k hk, hS k hk]
    filter_upwards [ae_box L hL Λ hΛ] with x hx
    have hc := VV.le_virtualCost (Scale.isTypeLaw_scale (cappedSellerLaw_typeLaw L hL) Λ hΛ) x.2
    exact bound_aux2 _ x.1 x.2 hc hx.2.1 hx.1.1 |> fun h => ⟨h.1, h.2.trans hx.1.2⟩
  · intro k hk
    rw [hB k hk, hS k hk]
    exact mean_B L hL Λ hΛ
  · rw [hcard]
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hpd' hΛ) hN'
  · rw [hcard, chebP]
    convert final_arith L hL N hN Λ hΛ (cappedPS L) (cappedD L) hpd' using 2
end MatchingGFT.TightE.Tight

end

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Tight.AuxTB
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ((f i : ℝ) : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]
theorem max_ne_top_of_le {w : EReal} {x : ℝ} (h : w ≤ (x : EReal)) : max w 0 ≠ ⊤ := by
  have : max w 0 ≤ ((max x 0 : ℝ) : EReal) :=
    max_le (h.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)))
      (by rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.2 (le_max_right _ _))
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) this
theorem max_ne_bot (w : EReal) : max w 0 ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_max_right _ _)
theorem le_coe_toReal_max (w : EReal) {x : ℝ} (h : w ≤ (x : EReal)) :
    w ≤ (((max w 0).toReal : ℝ) : EReal) := by
  rw [EReal.coe_toReal (max_ne_top_of_le h) (max_ne_bot w)]
  exact le_max_left _ _
noncomputable def Rimg (N : ℕ) : Finset (Fin (N + 1) × Fin (N + 1)) :=
  (Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).image fun k => (k, k)
theorem family_eq (L : ℝ) (N : ℕ) : (tightMarket L N).family = (Rimg N).powerset ∪ {{(0, 0)}} := rfl
theorem mem_family {L : ℝ} {N : ℕ} {A : Finset (Fin (N + 1) × Fin (N + 1))}
    (hA : A ∈ (tightMarket L N).family) : A = {(0, 0)} ∨ A ⊆ Rimg N := by
  rw [family_eq] at hA
  rcases Finset.mem_union.1 hA with h | h
  · exact Or.inr (Finset.mem_powerset.1 h)
  · exact Or.inl (Finset.mem_singleton.1 h)
theorem single_mem (L : ℝ) (N : ℕ) : ({(0, 0)} : Finset (Fin (N + 1) × Fin (N + 1))) ∈ (tightMarket L N).family := by
  rw [family_eq]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
theorem mem_Rimg {N : ℕ} {e : Fin (N + 1) × Fin (N + 1)} (he : e ∈ Rimg N) : e.2 = e.1 ∧ e.1 ≠ 0 := by
  simp only [Rimg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨k, hk, rfl⟩ := he
  exact ⟨rfl, hk⟩
theorem card_R (N : ℕ) : (Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).card = N := by
  rw [Finset.filter_ne' Finset.univ (0 : Fin (N+1)), Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
theorem card_Rimg_le (N : ℕ) : (Rimg N).card ≤ N := (Finset.card_image_le).trans (card_R N).le
theorem sum_Rimg {N : ℕ} (f : Fin (N + 1) × Fin (N + 1) → ℝ) :
    ∑ e ∈ Rimg N, f e = ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0), f (k, k) := by
  unfold Rimg
  rw [Finset.sum_image]
  intro a _ b _ h; simpa using congrArg Prod.fst h
theorem buyerLaw_zero (L : ℝ) (N : ℕ) :
    (tightMarket L N).buyerLaw 0 = Measure.dirac ((N : ℝ) * cappedD L / tLam L N) := by
  simp [tightMarket]
theorem sellerLaw_zero (L : ℝ) (N : ℕ) : (tightMarket L N).sellerLaw 0 = Measure.dirac 0 := by
  simp [tightMarket]
theorem buyerLaw_ne {L : ℝ} {N : ℕ} {k : Fin (N + 1)} (hk : k ≠ 0) :
    (tightMarket L N).buyerLaw k = (cappedBuyerLaw L).map fun x => x / tLam L N := by
  simp [tightMarket, hk]
theorem sellerLaw_ne {L : ℝ} {N : ℕ} {k : Fin (N + 1)} (hk : k ≠ 0) :
    (tightMarket L N).sellerLaw k = (cappedSellerLaw L).map fun x => x / tLam L N := by
  simp [tightMarket, hk]
theorem D0_nonneg {L : ℝ} (hL : 2 ≤ L) (N : ℕ) : 0 ≤ (N : ℝ) * cappedD L / tLam L N :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (cappedD_pos L hL).le) (tLam_pos L hL N).le
def Good (L : ℝ) (N : ℕ) (t : Profile (Fin (N + 1)) (Fin (N + 1))) : Prop :=
  t.1 0 = (N : ℝ) * cappedD L / tLam L N ∧ t.2 0 = 0 ∧
  ∀ k : Fin (N + 1), k ≠ 0 →
    (0 ≤ t.1 k ∧ t.1 k ≤ L / tLam L N) ∧ (0 ≤ t.2 k ∧ t.2 k ≤ L / tLam L N)
theorem law_support {L Λ : ℝ} (hΛ : 0 < Λ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : μ (Icc 0 L) = 1) : ∀ᵐ x ∂(μ.map fun x => x / Λ), x ∈ Icc 0 (L / Λ) := by
  refine (ae_map_iff (by fun_prop) (p := fun x => x ∈ Icc 0 (L / Λ)) measurableSet_Icc).2 ?_
  have hm : Icc 0 L ∈ ae μ := by
    rw [mem_ae_iff, prob_compl_eq_zero_iff measurableSet_Icc]; exact h
  filter_upwards [hm] with y hy
  exact ⟨div_nonneg hy.1 hΛ.le, div_le_div_of_nonneg_right hy.2 hΛ.le⟩
theorem good_ae {L : ℝ} (hL : 2 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ t ∂(typeMeasure (tightMarket L N)), Good L N t := by
  have hv := (tight_valid L hL N hN).1
  have : ∀ i, IsProbabilityMeasure ((tightMarket L N).buyerLaw i) := fun i => (hv.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure ((tightMarket L N).sellerLaw j) := fun j => (hv.sellerLaw_valid j).1
  have : IsProbabilityMeasure (cappedBuyerLaw L) := (cappedBuyerLaw_typeLaw L hL).1
  have : IsProbabilityMeasure (cappedSellerLaw L) := (cappedSellerLaw_typeLaw L hL).1
  have hΛ := tLam_pos L hL N
  have hb : ∀ᵐ v ∂(Measure.pi (tightMarket L N).buyerLaw), v 0 = (N : ℝ) * cappedD L / tLam L N ∧
      ∀ k : Fin (N + 1), k ≠ 0 → v k ∈ Icc 0 (L / tLam L N) := by
    have h0 : ∀ᵐ v ∂(Measure.pi (tightMarket L N).buyerLaw), v 0 = (N : ℝ) * cappedD L / tLam L N := by
      refine (measurePreserving_eval ((tightMarket L N).buyerLaw) 0).quasiMeasurePreserving.ae
        (p := fun x => x = (N : ℝ) * cappedD L / tLam L N) ?_
      rw [buyerLaw_zero]
      exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
    have hk : ∀ k : Fin (N + 1), ∀ᵐ v ∂(Measure.pi (tightMarket L N).buyerLaw),
        k ≠ 0 → v k ∈ Icc 0 (L / tLam L N) := by
      intro k
      by_cases hk : k = 0
      · exact Filter.Eventually.of_forall (fun _ h => absurd hk h)
      · have hl : ∀ᵐ x ∂((tightMarket L N).buyerLaw k), x ∈ Icc 0 (L / tLam L N) := by
          rw [buyerLaw_ne hk]; exact law_support hΛ _ (cappedBuyerLaw_support L hL)
        filter_upwards [(measurePreserving_eval ((tightMarket L N).buyerLaw) k).quasiMeasurePreserving.ae
          (p := fun x => x ∈ Icc 0 (L / tLam L N)) hl] with v hv _ using hv
    filter_upwards [h0, ae_all_iff.2 hk] with v h1 h2 using ⟨h1, h2⟩
  have hs : ∀ᵐ c ∂(Measure.pi (tightMarket L N).sellerLaw), c 0 = 0 ∧
      ∀ k : Fin (N + 1), k ≠ 0 → c k ∈ Icc 0 (L / tLam L N) := by
    have h0 : ∀ᵐ c ∂(Measure.pi (tightMarket L N).sellerLaw), c 0 = 0 := by
      refine (measurePreserving_eval ((tightMarket L N).sellerLaw) 0).quasiMeasurePreserving.ae
        (p := fun x => x = 0) ?_
      rw [sellerLaw_zero]
      exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
    have hk : ∀ k : Fin (N + 1), ∀ᵐ c ∂(Measure.pi (tightMarket L N).sellerLaw),
        k ≠ 0 → c k ∈ Icc 0 (L / tLam L N) := by
      intro k
      by_cases hk : k = 0
      · exact Filter.Eventually.of_forall (fun _ h => absurd hk h)
      · have hl : ∀ᵐ x ∂((tightMarket L N).sellerLaw k), x ∈ Icc 0 (L / tLam L N) := by
          rw [sellerLaw_ne hk]; exact law_support hΛ _ (cappedSellerLaw_support L hL)
        filter_upwards [(measurePreserving_eval ((tightMarket L N).sellerLaw) k).quasiMeasurePreserving.ae
          (p := fun x => x ∈ Icc 0 (L / tLam L N)) hl] with c hc _ using hc
    filter_upwards [h0, ae_all_iff.2 hk] with c h1 h2 using ⟨h1, h2⟩
  unfold typeMeasure buyerMeasure sellerMeasure
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb, Measure.quasiMeasurePreserving_snd.ae hs]
    with t h1 h2
  exact ⟨h1.1, h2.1, fun k hk => ⟨h1.2 k hk, h2.2 k hk⟩⟩
theorem good_nonneg {L : ℝ} (hL : 2 ≤ L) {N : ℕ} {t : Profile (Fin (N + 1)) (Fin (N + 1))}
    (ht : Good L N t) : IsNonnegProfile t := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · by_cases hi : i = 0
    · subst hi; rw [ht.1]; exact D0_nonneg hL N
    · exact (ht.2.2 i hi).1.1
  · by_cases hj : j = 0
    · subst hj; rw [ht.2.1]
    · exact (ht.2.2 j hj).2.1
theorem pair_integral {L : ℝ} (hL : 2 ≤ L) {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) (hk : k ≠ 0) :
    ∫ t, max (t.1 k - t.2 k) 0 ∂(typeMeasure (tightMarket L N)) = cappedG L / tLam L N := by
  have hv := (tight_valid L hL N hN).1
  have : ∀ i, IsProbabilityMeasure ((tightMarket L N).buyerLaw i) := fun i => (hv.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure ((tightMarket L N).sellerLaw j) := fun j => (hv.sellerLaw_valid j).1
  have : IsProbabilityMeasure (cappedBuyerLaw L) := (cappedBuyerLaw_typeLaw L hL).1
  have : IsProbabilityMeasure (cappedSellerLaw L) := (cappedSellerLaw_typeLaw L hL).1
  have hΛ := tLam_pos L hL N
  have hmap : (typeMeasure (tightMarket L N)).map (Prod.map (fun v => v k) (fun c => c k)) =
      ((tightMarket L N).buyerLaw k).prod ((tightMarket L N).sellerLaw k) := by
    unfold typeMeasure buyerMeasure sellerMeasure
    rw [← (measurePreserving_eval ((tightMarket L N).buyerLaw) k).map_eq,
      ← (measurePreserving_eval ((tightMarket L N).sellerLaw) k).map_eq,
      Measure.map_prod_map _ _ (measurable_pi_apply k) (measurable_pi_apply k)]
  have h1 : ∫ t, max (t.1 k - t.2 k) 0 ∂(typeMeasure (tightMarket L N)) =
      ∫ p, max (p.1 - p.2) 0 ∂((typeMeasure (tightMarket L N)).map
        (Prod.map (fun v => v k) (fun c => c k))) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h1, hmap, buyerLaw_ne hk, sellerLaw_ne hk,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have : ∀ p : ℝ × ℝ, max ((Prod.map (fun x => x / tLam L N) (fun x => x / tLam L N) p).1 -
      (Prod.map (fun x => x / tLam L N) (fun x => x / tLam L N) p).2) 0 =
      max (p.1 - p.2) 0 / tLam L N := by
    intro p
    simp only [Prod.map_fst, Prod.map_snd]
    rw [div_sub_div_same, ← max_div_div_right hΛ.le, zero_div]
  simp_rw [this]
  rw [integral_div]
  rfl
variable {L : ℝ} {N : ℕ}
theorem gsom_lower (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t) :
    (N : ℝ) * cappedD L / tLam L N ≤ gft ((gsom (tightMarket L N) rank).alloc t) t := by
  have hv := (tight_valid L hL N hN).1
  have h := Comb.gsom_gft_ge _ rank hv hrank t (single_mem L N)
  rw [Finset.sum_singleton] at h
  refine le_trans (le_of_eq ?_) h
  dsimp only
  rw [ht.1, ht.2.1, buyerLaw_zero, Dirac.virtualValue_dirac _ (D0_nonneg hL N), if_pos le_rfl,
    EReal.coe_zero, sub_zero, max_eq_left (EReal.coe_nonneg.2 (D0_nonneg hL N)), EReal.toReal_coe]
theorem gbom_lower (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t) :
    (N : ℝ) * cappedD L / tLam L N ≤ gft ((gbom (tightMarket L N) rank).alloc t) t := by
  have hv := (tight_valid L hL N hN).1
  have h := Comb.gbom_gft_ge _ rank hv hrank t (single_mem L N)
  rw [Finset.sum_singleton] at h
  refine le_trans (le_of_eq ?_) h
  dsimp only
  rw [ht.1, ht.2.1, sellerLaw_zero, Dirac.virtualCost_dirac_zero, if_pos le_rfl,
    sub_zero, max_eq_left (EReal.coe_nonneg.2 (D0_nonneg hL N)), EReal.toReal_coe]
theorem gsom_mem_E (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t)
    (hA : (gsom (tightMarket L N) rank).alloc t ≠ {(0, 0)}) :
    (N : ℝ) * cappedD L / tLam L N ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0),
        (max (virtualValue ((tightMarket L N).buyerLaw k) (t.1 k) - ((t.2 k : ℝ) : EReal)) 0).toReal := by
  have hv := (tight_valid L hL N hN).1
  obtain ⟨hfam, hmax, -⟩ := Comb.tbm_spec _ rank hv hrank (sellerVirtualSurplus (tightMarket L N) t)
  have hsub : (gsom (tightMarket L N) rank).alloc t ⊆ Rimg N := (mem_family hfam).resolve_left hA
  have h1 := hmax _ (single_mem L N)
  unfold sellerVirtualSurplus at h1
  rw [Finset.sum_singleton] at h1
  dsimp only at h1
  rw [ht.1, ht.2.1, buyerLaw_zero, Dirac.virtualValue_dirac _ (D0_nonneg hL N), if_pos le_rfl,
    EReal.coe_zero, sub_zero] at h1
  set r : Fin (N + 1) × Fin (N + 1) → ℝ := fun e =>
    (max (virtualValue ((tightMarket L N).buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal)) 0).toReal
    with hr
  have h2 : (∑ e ∈ (gsom (tightMarket L N) rank).alloc t,
      (virtualValue ((tightMarket L N).buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal))) ≤
      ((∑ e ∈ (gsom (tightMarket L N) rank).alloc t, r e : ℝ) : EReal) := by
    rw [← coe_sum]
    exact Finset.sum_le_sum fun e _ => le_coe_toReal_max _
      ((EReal.sub_le_sub (VV.virtualValue_le (hv.buyerLaw_valid _) _) le_rfl).trans_eq
        (EReal.coe_sub _ _).symm)
  have h3 : ∑ e ∈ (gsom (tightMarket L N) rank).alloc t, r e ≤ ∑ e ∈ Rimg N, r e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ => EReal.toReal_nonneg (le_max_right _ _))
  rw [sum_Rimg] at h3
  exact le_trans (EReal.coe_le_coe_iff.1 (h1.trans h2)) h3
theorem gbom_mem_E (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t)
    (hA : (gbom (tightMarket L N) rank).alloc t ≠ {(0, 0)}) :
    (N : ℝ) * cappedD L / tLam L N ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0),
        (max (((t.1 k : ℝ) : EReal) - virtualCost ((tightMarket L N).sellerLaw k) (t.2 k)) 0).toReal := by
  have hv := (tight_valid L hL N hN).1
  obtain ⟨hfam, hmax, -⟩ := Comb.tbm_spec _ rank hv hrank (buyerVirtualSurplus (tightMarket L N) t)
  have hsub : (gbom (tightMarket L N) rank).alloc t ⊆ Rimg N := (mem_family hfam).resolve_left hA
  have h1 := hmax _ (single_mem L N)
  unfold buyerVirtualSurplus at h1
  rw [Finset.sum_singleton] at h1
  dsimp only at h1
  rw [ht.1, ht.2.1, sellerLaw_zero, Dirac.virtualCost_dirac_zero, if_pos le_rfl, sub_zero] at h1
  set r : Fin (N + 1) × Fin (N + 1) → ℝ := fun e =>
    (max (((t.1 e.1 : ℝ) : EReal) - virtualCost ((tightMarket L N).sellerLaw e.2) (t.2 e.2)) 0).toReal
    with hr
  have h2 : (∑ e ∈ (gbom (tightMarket L N) rank).alloc t,
      (((t.1 e.1 : ℝ) : EReal) - virtualCost ((tightMarket L N).sellerLaw e.2) (t.2 e.2))) ≤
      ((∑ e ∈ (gbom (tightMarket L N) rank).alloc t, r e : ℝ) : EReal) := by
    rw [← coe_sum]
    exact Finset.sum_le_sum fun e _ => le_coe_toReal_max _
      ((EReal.sub_le_sub le_rfl (VV.le_virtualCost (hv.sellerLaw_valid _) _)).trans_eq
        (EReal.coe_sub _ _).symm)
  have h3 : ∑ e ∈ (gbom (tightMarket L N) rank).alloc t, r e ≤ ∑ e ∈ Rimg N, r e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ => EReal.toReal_nonneg (le_max_right _ _))
  rw [sum_Rimg] at h3
  exact le_trans (EReal.coe_le_coe_iff.1 (h1.trans h2)) h3
theorem gft_upper_pt (hL : 2 ≤ L) (A : Finset (Fin (N + 1) × Fin (N + 1)))
    (hfam : A ∈ (tightMarket L N).family) (T : Set (Profile (Fin (N + 1)) (Fin (N + 1))))
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t) (hT : A ≠ {(0, 0)} → t ∈ T) :
    gft A t ≤ (N : ℝ) * cappedD L / tLam L N + (N : ℝ) * L / tLam L N * T.indicator 1 t := by
  have hΛ := tLam_pos L hL N
  have hc : 0 ≤ (N : ℝ) * L / tLam L N := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hΛ.le
  by_cases h0 : A = {(0, 0)}
  · subst h0
    have : gft {((0 : Fin (N + 1)), (0 : Fin (N + 1)))} t = (N : ℝ) * cappedD L / tLam L N := by
      simp [gft, ht.1, ht.2.1]
    rw [this]
    have : 0 ≤ T.indicator (1 : Profile (Fin (N + 1)) (Fin (N + 1)) → ℝ) t :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    nlinarith
  · have hsub : A ⊆ Rimg N := (mem_family hfam).resolve_left h0
    rw [Set.indicator_of_mem (hT h0), Pi.one_apply, mul_one]
    have hle : gft A t ≤ ∑ _e ∈ A, L / tLam L N := by
      unfold gft
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨h2, h1⟩ := mem_Rimg (hsub he)
      have := ht.2.2 e.1 h1
      rw [h2]; linarith [this.1.2, this.2.1]
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard : (A.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_Rimg_le N)
    have hLΛ : 0 ≤ L / tLam L N := div_nonneg (by linarith) hΛ.le
    have : (A.card : ℝ) * (L / tLam L N) ≤ (N : ℝ) * L / tLam L N := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hcard hLΛ
    linarith [D0_nonneg hL N]
theorem integral_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (E : Set Ω) (a b p : ℝ) (hb : 0 ≤ b) (hp : μ.real E ≤ p)
    (h : ∀ᵐ t ∂μ, f t ≤ a + b * (toMeasurable μ E).indicator 1 t) :
    ∫ t, f t ∂μ ≤ a + b * p := by
  have hT := measurableSet_toMeasurable μ E
  have hRint : Integrable (fun t => a + b * (toMeasurable μ E).indicator 1 t) μ :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hT).const_mul _)
  refine (integral_mono_ae hf hRint h).trans ?_
  have hI1 : Integrable (fun t => (toMeasurable μ E).indicator (1 : Ω → ℝ) t) μ :=
    (integrable_const (1 : ℝ)).indicator hT
  have hcalc : ∫ t, (a + b * (toMeasurable μ E).indicator 1 t) ∂μ = a + b * μ.real E := by
    rw [integral_add (integrable_const a) (hI1.const_mul b), integral_const_mul,
      integral_indicator_one hT]
    have : μ.real (toMeasurable μ E) = μ.real E := by
      simp only [Measure.real, measure_toMeasurable]
    rw [this]
    simp
  rw [hcalc]
  nlinarith
end MatchingGFT.TightE.Tight.AuxTB
namespace MatchingGFT.TightE.Tight
theorem tight_fb (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank) :
    (N : ℝ) * cappedG L / tLam L N ≤ firstBestValue (tightMarket L N) rank := by
  have hv := (tight_valid L hL N hN).1
  have := Meas.typeMeasure_isProb (tightMarket L N) hv
  have hint : ∀ k, Integrable (fun t : Profile (Fin (N + 1)) (Fin (N + 1)) => max (t.1 k - t.2 k) 0)
      (typeMeasure (tightMarket L N)) :=
    fun k => ((Meas.integrable_buyer _ hv k).sub (Meas.integrable_seller _ hv k)).pos_part
  have hpt : ∀ t : Profile (Fin (N + 1)) (Fin (N + 1)),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0), max (t.1 k - t.2 k) 0 ≤
        gft (firstBest (tightMarket L N) rank t) t := by
    intro t
    have hM : ((Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0)).filter fun k => t.2 k < t.1 k).image
        (fun k => (k, k)) ∈ (tightMarket L N).family := by
      rw [AuxTB.family_eq]; refine Finset.mem_union_left _ (Finset.mem_powerset.2 ?_)
      unfold AuxTB.Rimg; exact Finset.image_subset_image (Finset.filter_subset _ _)
    refine le_trans (le_of_eq ?_) (Comb.gft_le_firstBest _ rank hv hrank t hM)
    unfold gft
    rw [Finset.sum_image (by intro a _ b _ h; simpa using congrArg Prod.fst h),
      Finset.sum_filter (fun k => t.2 k < t.1 k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith [not_lt.1 h])
  calc (N : ℝ) * cappedG L / tLam L N =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0),
          ∫ t, max (t.1 k - t.2 k) 0 ∂typeMeasure (tightMarket L N) := by
        rw [Finset.sum_congr rfl fun k hk => AuxTB.pair_integral hL hN k (Finset.mem_filter.1 hk).2,
          Finset.sum_const, AuxTB.card_R, nsmul_eq_mul]; ring
    _ = ∫ t, ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0), max (t.1 k - t.2 k) 0
          ∂typeMeasure (tightMarket L N) :=
        (integral_finsetSum _ fun k _ => hint k).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun k _ => hint k)
        (Meas.integrable_gft_firstBest _ rank hv hrank) hpt
theorem tight_gsom_gft (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank) :
    (N : ℝ) * cappedD L / tLam L N ≤ expectedGFT (tightMarket L N) (gsom (tightMarket L N) rank) ∧
    expectedGFT (tightMarket L N) (gsom (tightMarket L N) rank) ≤
      (N : ℝ) * (cappedD L + L * chebP L N) / tLam L N := by
  have hv := (tight_valid L hL N hN).1
  have := Meas.typeMeasure_isProb (tightMarket L N) hv
  have hgood := AuxTB.good_ae hL hN
  have hΛ := tLam_pos L hL N
  refine ⟨?_, ?_⟩
  · have h := integral_mono_ae (integrable_const ((N : ℝ) * cappedD L / tLam L N))
      (Meas.integrable_gft_gsom _ rank hv hrank)
      (hgood.mono fun t ht => AuxTB.gsom_lower hL hN rank hrank t ht)
    simpa [expectedGFT] using h
  · have h := AuxTB.integral_bound _ _ (Meas.integrable_gft_gsom _ rank hv hrank) _ _
      ((N : ℝ) * L / tLam L N) _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hΛ.le)
      (tight_prob_S L hL N hN)
      (hgood.mono fun t ht => AuxTB.gft_upper_pt hL _ (Comb.tbm_spec _ rank hv hrank _).1 _ t ht
        (fun hA => subset_toMeasurable _ _ (AuxTB.gsom_mem_E hL hN rank hrank t ht hA)))
    refine h.trans_eq ?_
    ring
theorem tight_gbom_gft (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank) :
    (N : ℝ) * cappedD L / tLam L N ≤ expectedGFT (tightMarket L N) (gbom (tightMarket L N) rank) ∧
    expectedGFT (tightMarket L N) (gbom (tightMarket L N) rank) ≤
      (N : ℝ) * (cappedD L + L * chebP L N) / tLam L N := by
  have hv := (tight_valid L hL N hN).1
  have := Meas.typeMeasure_isProb (tightMarket L N) hv
  have hgood := AuxTB.good_ae hL hN
  have hΛ := tLam_pos L hL N
  refine ⟨?_, ?_⟩
  · have h := integral_mono_ae (integrable_const ((N : ℝ) * cappedD L / tLam L N))
      (Meas.integrable_gft_gbom _ rank hv hrank)
      (hgood.mono fun t ht => AuxTB.gbom_lower hL hN rank hrank t ht)
    simpa [expectedGFT] using h
  · have h := AuxTB.integral_bound _ _ (Meas.integrable_gft_gbom _ rank hv hrank) _ _
      ((N : ℝ) * L / tLam L N) _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hΛ.le)
      (tight_prob_B L hL N hN)
      (hgood.mono fun t ht => AuxTB.gft_upper_pt hL _ (Comb.tbm_spec _ rank hv hrank _).1 _ t ht
        (fun hA => subset_toMeasurable _ _ (AuxTB.gbom_mem_E hL hN rank hrank t ht hA)))
    refine h.trans_eq ?_
    ring
end MatchingGFT.TightE.Tight

end

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Tight.AuxTP
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ((f i : ℝ) : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]
theorem max_ne_top_of_le {w : EReal} {x : ℝ} (h : w ≤ (x : EReal)) : max w 0 ≠ ⊤ := by
  have : max w 0 ≤ ((max x 0 : ℝ) : EReal) :=
    max_le (h.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)))
      (by rw [← EReal.coe_zero]; exact EReal.coe_le_coe_iff.2 (le_max_right _ _))
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) this
theorem max_ne_bot (w : EReal) : max w 0 ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (le_max_right _ _)
theorem le_coe_toReal_max (w : EReal) {x : ℝ} (h : w ≤ (x : EReal)) :
    w ≤ (((max w 0).toReal : ℝ) : EReal) := by
  rw [EReal.coe_toReal (max_ne_top_of_le h) (max_ne_bot w)]
  exact le_max_left _ _
noncomputable def Rimg (N : ℕ) : Finset (Fin (N + 1) × Fin (N + 1)) :=
  (Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).image fun k => (k, k)
theorem family_eq (L : ℝ) (N : ℕ) : (tightMarket L N).family = (Rimg N).powerset ∪ {{(0, 0)}} := rfl
theorem mem_family {L : ℝ} {N : ℕ} {A : Finset (Fin (N + 1) × Fin (N + 1))}
    (hA : A ∈ (tightMarket L N).family) : A = {(0, 0)} ∨ A ⊆ Rimg N := by
  rw [family_eq] at hA
  rcases Finset.mem_union.1 hA with h | h
  · exact Or.inr (Finset.mem_powerset.1 h)
  · exact Or.inl (Finset.mem_singleton.1 h)
theorem single_mem (L : ℝ) (N : ℕ) : ({(0, 0)} : Finset (Fin (N + 1) × Fin (N + 1))) ∈ (tightMarket L N).family := by
  rw [family_eq]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
theorem mem_Rimg {N : ℕ} {e : Fin (N + 1) × Fin (N + 1)} (he : e ∈ Rimg N) : e.2 = e.1 ∧ e.1 ≠ 0 := by
  simp only [Rimg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨k, hk, rfl⟩ := he
  exact ⟨rfl, hk⟩
theorem card_R (N : ℕ) : (Finset.univ.filter fun k : Fin (N + 1) => k ≠ 0).card = N := by
  rw [Finset.filter_ne' Finset.univ (0 : Fin (N+1)), Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
theorem card_Rimg_le (N : ℕ) : (Rimg N).card ≤ N := (Finset.card_image_le).trans (card_R N).le
theorem sum_Rimg {N : ℕ} (f : Fin (N + 1) × Fin (N + 1) → ℝ) :
    ∑ e ∈ Rimg N, f e = ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0), f (k, k) := by
  unfold Rimg
  rw [Finset.sum_image]
  intro a _ b _ h; simpa using congrArg Prod.fst h
theorem buyerLaw_zero (L : ℝ) (N : ℕ) :
    (tightMarket L N).buyerLaw 0 = Measure.dirac ((N : ℝ) * cappedD L / tLam L N) := by
  simp [tightMarket]
theorem sellerLaw_zero (L : ℝ) (N : ℕ) : (tightMarket L N).sellerLaw 0 = Measure.dirac 0 := by
  simp [tightMarket]
theorem buyerLaw_ne {L : ℝ} {N : ℕ} {k : Fin (N + 1)} (hk : k ≠ 0) :
    (tightMarket L N).buyerLaw k = (cappedBuyerLaw L).map fun x => x / tLam L N := by
  simp [tightMarket, hk]
theorem sellerLaw_ne {L : ℝ} {N : ℕ} {k : Fin (N + 1)} (hk : k ≠ 0) :
    (tightMarket L N).sellerLaw k = (cappedSellerLaw L).map fun x => x / tLam L N := by
  simp [tightMarket, hk]
theorem D0_nonneg {L : ℝ} (hL : 2 ≤ L) (N : ℕ) : 0 ≤ (N : ℝ) * cappedD L / tLam L N :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (cappedD_pos L hL).le) (tLam_pos L hL N).le
def Good (L : ℝ) (N : ℕ) (t : Profile (Fin (N + 1)) (Fin (N + 1))) : Prop :=
  t.1 0 = (N : ℝ) * cappedD L / tLam L N ∧ t.2 0 = 0 ∧
  ∀ k : Fin (N + 1), k ≠ 0 →
    (0 ≤ t.1 k ∧ t.1 k ≤ L / tLam L N) ∧ (0 ≤ t.2 k ∧ t.2 k ≤ L / tLam L N)
theorem law_support {L Λ : ℝ} (hΛ : 0 < Λ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : μ (Icc 0 L) = 1) : ∀ᵐ x ∂(μ.map fun x => x / Λ), x ∈ Icc 0 (L / Λ) := by
  refine (ae_map_iff (by fun_prop) (p := fun x => x ∈ Icc 0 (L / Λ)) measurableSet_Icc).2 ?_
  have hm : Icc 0 L ∈ ae μ := by
    rw [mem_ae_iff, prob_compl_eq_zero_iff measurableSet_Icc]; exact h
  filter_upwards [hm] with y hy
  exact ⟨div_nonneg hy.1 hΛ.le, div_le_div_of_nonneg_right hy.2 hΛ.le⟩
theorem good_ae {L : ℝ} (hL : 2 ≤ L) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ t ∂(typeMeasure (tightMarket L N)), Good L N t := by
  have hv := (tight_valid L hL N hN).1
  have : ∀ i, IsProbabilityMeasure ((tightMarket L N).buyerLaw i) := fun i => (hv.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure ((tightMarket L N).sellerLaw j) := fun j => (hv.sellerLaw_valid j).1
  have : IsProbabilityMeasure (cappedBuyerLaw L) := (cappedBuyerLaw_typeLaw L hL).1
  have : IsProbabilityMeasure (cappedSellerLaw L) := (cappedSellerLaw_typeLaw L hL).1
  have hΛ := tLam_pos L hL N
  have hb : ∀ᵐ v ∂(Measure.pi (tightMarket L N).buyerLaw), v 0 = (N : ℝ) * cappedD L / tLam L N ∧
      ∀ k : Fin (N + 1), k ≠ 0 → v k ∈ Icc 0 (L / tLam L N) := by
    have h0 : ∀ᵐ v ∂(Measure.pi (tightMarket L N).buyerLaw), v 0 = (N : ℝ) * cappedD L / tLam L N := by
      refine (measurePreserving_eval ((tightMarket L N).buyerLaw) 0).quasiMeasurePreserving.ae
        (p := fun x => x = (N : ℝ) * cappedD L / tLam L N) ?_
      rw [buyerLaw_zero]
      exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
    have hk : ∀ k : Fin (N + 1), ∀ᵐ v ∂(Measure.pi (tightMarket L N).buyerLaw),
        k ≠ 0 → v k ∈ Icc 0 (L / tLam L N) := by
      intro k
      by_cases hk : k = 0
      · exact Filter.Eventually.of_forall (fun _ h => absurd hk h)
      · have hl : ∀ᵐ x ∂((tightMarket L N).buyerLaw k), x ∈ Icc 0 (L / tLam L N) := by
          rw [buyerLaw_ne hk]; exact law_support hΛ _ (cappedBuyerLaw_support L hL)
        filter_upwards [(measurePreserving_eval ((tightMarket L N).buyerLaw) k).quasiMeasurePreserving.ae
          (p := fun x => x ∈ Icc 0 (L / tLam L N)) hl] with v hv _ using hv
    filter_upwards [h0, ae_all_iff.2 hk] with v h1 h2 using ⟨h1, h2⟩
  have hs : ∀ᵐ c ∂(Measure.pi (tightMarket L N).sellerLaw), c 0 = 0 ∧
      ∀ k : Fin (N + 1), k ≠ 0 → c k ∈ Icc 0 (L / tLam L N) := by
    have h0 : ∀ᵐ c ∂(Measure.pi (tightMarket L N).sellerLaw), c 0 = 0 := by
      refine (measurePreserving_eval ((tightMarket L N).sellerLaw) 0).quasiMeasurePreserving.ae
        (p := fun x => x = 0) ?_
      rw [sellerLaw_zero]
      exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
    have hk : ∀ k : Fin (N + 1), ∀ᵐ c ∂(Measure.pi (tightMarket L N).sellerLaw),
        k ≠ 0 → c k ∈ Icc 0 (L / tLam L N) := by
      intro k
      by_cases hk : k = 0
      · exact Filter.Eventually.of_forall (fun _ h => absurd hk h)
      · have hl : ∀ᵐ x ∂((tightMarket L N).sellerLaw k), x ∈ Icc 0 (L / tLam L N) := by
          rw [sellerLaw_ne hk]; exact law_support hΛ _ (cappedSellerLaw_support L hL)
        filter_upwards [(measurePreserving_eval ((tightMarket L N).sellerLaw) k).quasiMeasurePreserving.ae
          (p := fun x => x ∈ Icc 0 (L / tLam L N)) hl] with c hc _ using hc
    filter_upwards [h0, ae_all_iff.2 hk] with c h1 h2 using ⟨h1, h2⟩
  unfold typeMeasure buyerMeasure sellerMeasure
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb, Measure.quasiMeasurePreserving_snd.ae hs]
    with t h1 h2
  exact ⟨h1.1, h2.1, fun k hk => ⟨h1.2 k hk, h2.2 k hk⟩⟩
theorem good_nonneg {L : ℝ} (hL : 2 ≤ L) {N : ℕ} {t : Profile (Fin (N + 1)) (Fin (N + 1))}
    (ht : Good L N t) : IsNonnegProfile t := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · by_cases hi : i = 0
    · subst hi; rw [ht.1]; exact D0_nonneg hL N
    · exact (ht.2.2 i hi).1.1
  · by_cases hj : j = 0
    · subst hj; rw [ht.2.1]
    · exact (ht.2.2 j hj).2.1
variable {L : ℝ} {N : ℕ}
theorem gsom_mem_E (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t)
    (hA : (gsom (tightMarket L N) rank).alloc t ≠ {(0, 0)}) :
    (N : ℝ) * cappedD L / tLam L N ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0),
        (max (virtualValue ((tightMarket L N).buyerLaw k) (t.1 k) - ((t.2 k : ℝ) : EReal)) 0).toReal := by
  have hv := (tight_valid L hL N hN).1
  obtain ⟨hfam, hmax, -⟩ := Comb.tbm_spec _ rank hv hrank (sellerVirtualSurplus (tightMarket L N) t)
  have hsub : (gsom (tightMarket L N) rank).alloc t ⊆ Rimg N := (mem_family hfam).resolve_left hA
  have h1 := hmax _ (single_mem L N)
  unfold sellerVirtualSurplus at h1
  rw [Finset.sum_singleton] at h1
  dsimp only at h1
  rw [ht.1, ht.2.1, buyerLaw_zero, Dirac.virtualValue_dirac _ (D0_nonneg hL N), if_pos le_rfl,
    EReal.coe_zero, sub_zero] at h1
  set r : Fin (N + 1) × Fin (N + 1) → ℝ := fun e =>
    (max (virtualValue ((tightMarket L N).buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal)) 0).toReal
    with hr
  have h2 : (∑ e ∈ (gsom (tightMarket L N) rank).alloc t,
      (virtualValue ((tightMarket L N).buyerLaw e.1) (t.1 e.1) - ((t.2 e.2 : ℝ) : EReal))) ≤
      ((∑ e ∈ (gsom (tightMarket L N) rank).alloc t, r e : ℝ) : EReal) := by
    rw [← coe_sum]
    exact Finset.sum_le_sum fun e _ => le_coe_toReal_max _
      ((EReal.sub_le_sub (VV.virtualValue_le (hv.buyerLaw_valid _) _) le_rfl).trans_eq
        (EReal.coe_sub _ _).symm)
  have h3 : ∑ e ∈ (gsom (tightMarket L N) rank).alloc t, r e ≤ ∑ e ∈ Rimg N, r e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ => EReal.toReal_nonneg (le_max_right _ _))
  rw [sum_Rimg] at h3
  exact le_trans (EReal.coe_le_coe_iff.1 (h1.trans h2)) h3
theorem gbom_mem_E (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t)
    (hA : (gbom (tightMarket L N) rank).alloc t ≠ {(0, 0)}) :
    (N : ℝ) * cappedD L / tLam L N ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k ≠ 0),
        (max (((t.1 k : ℝ) : EReal) - virtualCost ((tightMarket L N).sellerLaw k) (t.2 k)) 0).toReal := by
  have hv := (tight_valid L hL N hN).1
  obtain ⟨hfam, hmax, -⟩ := Comb.tbm_spec _ rank hv hrank (buyerVirtualSurplus (tightMarket L N) t)
  have hsub : (gbom (tightMarket L N) rank).alloc t ⊆ Rimg N := (mem_family hfam).resolve_left hA
  have h1 := hmax _ (single_mem L N)
  unfold buyerVirtualSurplus at h1
  rw [Finset.sum_singleton] at h1
  dsimp only at h1
  rw [ht.1, ht.2.1, sellerLaw_zero, Dirac.virtualCost_dirac_zero, if_pos le_rfl, sub_zero] at h1
  set r : Fin (N + 1) × Fin (N + 1) → ℝ := fun e =>
    (max (((t.1 e.1 : ℝ) : EReal) - virtualCost ((tightMarket L N).sellerLaw e.2) (t.2 e.2)) 0).toReal
    with hr
  have h2 : (∑ e ∈ (gbom (tightMarket L N) rank).alloc t,
      (((t.1 e.1 : ℝ) : EReal) - virtualCost ((tightMarket L N).sellerLaw e.2) (t.2 e.2))) ≤
      ((∑ e ∈ (gbom (tightMarket L N) rank).alloc t, r e : ℝ) : EReal) := by
    rw [← coe_sum]
    exact Finset.sum_le_sum fun e _ => le_coe_toReal_max _
      ((EReal.sub_le_sub le_rfl (VV.le_virtualCost (hv.sellerLaw_valid _) _)).trans_eq
        (EReal.coe_sub _ _).symm)
  have h3 : ∑ e ∈ (gbom (tightMarket L N) rank).alloc t, r e ≤ ∑ e ∈ Rimg N, r e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ => EReal.toReal_nonneg (le_max_right _ _))
  rw [sum_Rimg] at h3
  exact le_trans (EReal.coe_le_coe_iff.1 (h1.trans h2)) h3
theorem integral_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (E : Set Ω) (a b p : ℝ) (hb : 0 ≤ b) (hp : μ.real E ≤ p)
    (h : ∀ᵐ t ∂μ, f t ≤ a + b * (toMeasurable μ E).indicator 1 t) :
    ∫ t, f t ∂μ ≤ a + b * p := by
  have hT := measurableSet_toMeasurable μ E
  have hRint : Integrable (fun t => a + b * (toMeasurable μ E).indicator 1 t) μ :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hT).const_mul _)
  refine (integral_mono_ae hf hRint h).trans ?_
  have hI1 : Integrable (fun t => (toMeasurable μ E).indicator (1 : Ω → ℝ) t) μ :=
    (integrable_const (1 : ℝ)).indicator hT
  have hcalc : ∫ t, (a + b * (toMeasurable μ E).indicator 1 t) ∂μ = a + b * μ.real E := by
    rw [integral_add (integrable_const a) (hI1.const_mul b), integral_const_mul,
      integral_indicator_one hT]
    have : μ.real (toMeasurable μ E) = μ.real E := by
      simp only [Measure.real, measure_toMeasurable]
    rw [this]
    simp
  rw [hcalc]
  nlinarith
theorem buyerPay_eq {B S : Type*} [DecidableEq B] [DecidableEq S] (alloc : Profile B S → Finset (B × S))
    (t : Profile B S) (i : B) (h : buyerMatched (alloc t) i) :
    (thresholdMechanism alloc).buyerPay t i =
      sInf {x : ℝ | 0 ≤ x ∧ buyerMatched (alloc (updateBuyer t i x)) i} := by
  simp [thresholdMechanism, h]
theorem sellerPay_eq {B S : Type*} [DecidableEq B] [DecidableEq S] (alloc : Profile B S → Finset (B × S))
    (t : Profile B S) (j : S) (h : sellerMatched (alloc t) j) :
    (thresholdMechanism alloc).sellerPay t j =
      sSup {x : ℝ | 0 ≤ x ∧ sellerMatched (alloc (updateSeller t j x)) j} := by
  simp [thresholdMechanism, h]
theorem sum_buyerPay {B S : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    (alloc : Profile B S → Finset (B × S)) (t : Profile B S)
    (huniq : ∀ e ∈ alloc t, ∀ e' ∈ alloc t, e.1 = e'.1 → e = e') :
    ∑ i, (thresholdMechanism alloc).buyerPay t i =
      ∑ e ∈ alloc t, (thresholdMechanism alloc).buyerPay t e.1 := by
  rw [← Finset.sum_image (fun e he e' he' h => huniq e he e' he' h)]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  have : ¬ buyerMatched (alloc t) i := by
    rintro ⟨e, he, rfl⟩; exact hi (Finset.mem_image_of_mem _ he)
  simp [thresholdMechanism, this]
theorem sum_sellerPay {B S : Type*} [Fintype S] [DecidableEq B] [DecidableEq S]
    (alloc : Profile B S → Finset (B × S)) (t : Profile B S)
    (huniq : ∀ e ∈ alloc t, ∀ e' ∈ alloc t, e.2 = e'.2 → e = e') :
    ∑ j, (thresholdMechanism alloc).sellerPay t j =
      ∑ e ∈ alloc t, (thresholdMechanism alloc).sellerPay t e.2 := by
  rw [← Finset.sum_image (fun e he e' he' h => huniq e he e' he' h)]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro j _ hj
  have : ¬ sellerMatched (alloc t) j := by
    rintro ⟨e, he, rfl⟩; exact hj (Finset.mem_image_of_mem _ he)
  simp [thresholdMechanism, this]
theorem integrable_sum_alloc {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : m.IsValid) (alloc : Profile B S → Finset (B × S))
    (halloc : ∀ M, MeasurableSet {t | alloc t = M}) (hfam : ∀ t, alloc t ∈ m.family)
    (g : B × S → Profile B S → ℝ) (hg : ∀ e, Integrable (g e) (typeMeasure m))
    (hgm : ∀ e, Measurable (g e)) :
    Integrable (fun t => ∑ e ∈ alloc t, g e t) (typeMeasure m) := by
  refine Integrable.mono' (integrable_finsetSum m.edges (fun e _ => (hg e).abs))
    (Meas.measurable_of_alloc alloc halloc (fun M t => ∑ e ∈ M, g e t)
      (fun M => Finset.measurable_sum _ (fun e _ => hgm e))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Comb.family_subset_edges m hm (hfam t))
    (fun _ _ _ => abs_nonneg _)
theorem integral_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ) (E : Set Ω) (a p : ℝ) (ha : 0 ≤ a) (hp : μ.real E ≤ p)
    (h : ∀ᵐ t ∂μ, a - a * (toMeasurable μ E).indicator 1 t ≤ f t) :
    a * (1 - p) ≤ ∫ t, f t ∂μ := by
  have hT := measurableSet_toMeasurable μ E
  have hI1 : Integrable (fun t => (toMeasurable μ E).indicator (1 : Ω → ℝ) t) μ :=
    (integrable_const (1 : ℝ)).indicator hT
  have hRint : Integrable (fun t => a - a * (toMeasurable μ E).indicator 1 t) μ :=
    (integrable_const _).sub (hI1.const_mul a)
  refine le_trans ?_ (integral_mono_ae hRint hf h)
  have hcalc : ∫ t, (a - a * (toMeasurable μ E).indicator 1 t) ∂μ = a - a * μ.real E := by
    rw [integral_sub (integrable_const a) (hI1.const_mul a), integral_const_mul,
      integral_indicator_one hT]
    have : μ.real (toMeasurable μ E) = μ.real E := by
      simp only [Measure.real, measure_toMeasurable]
    rw [this]
    simp
  rw [hcalc]
  nlinarith
theorem diag {M : Finset (Fin (N + 1) × Fin (N + 1))} (hM : M ∈ (tightMarket L N).family)
    {e : Fin (N + 1) × Fin (N + 1)} (he : e ∈ M) : e.2 = e.1 := by
  rcases mem_family hM with h | h
  · subst h; rw [Finset.mem_singleton.1 he]
  · exact (mem_Rimg (h he)).1
theorem eq_of_fst {M : Finset (Fin (N + 1) × Fin (N + 1))} (hM : M ∈ (tightMarket L N).family)
    {e : Fin (N + 1) × Fin (N + 1)} (he : e ∈ M) (k : Fin (N + 1)) (hk : e.1 = k) : e = (k, k) := by
  have := diag hM he
  exact Prod.ext hk (this.trans hk)
theorem eq_of_snd {M : Finset (Fin (N + 1) × Fin (N + 1))} (hM : M ∈ (tightMarket L N).family)
    {e : Fin (N + 1) × Fin (N + 1)} (he : e ∈ M) (k : Fin (N + 1)) (hk : e.2 = k) : e = (k, k) := by
  have := diag hM he
  exact Prod.ext (this.symm.trans hk) hk
theorem update_self_b {B S : Type*} [DecidableEq B] (t : Profile B S) (i : B) :
    updateBuyer t i (t.1 i) = t := by simp [updateBuyer]
theorem update_self_s {B S : Type*} [DecidableEq S] (t : Profile B S) (j : S) :
    updateSeller t j (t.2 j) = t := by simp [updateSeller]
theorem gsom_pay_ge (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (hnn : IsNonnegProfile t)
    {e : Fin (N + 1) × Fin (N + 1)} (he : e ∈ (gsom (tightMarket L N) rank).alloc t) :
    t.2 e.2 ≤ (gsom (tightMarket L N) rank).buyerPay t e.1 := by
  have hv := (tight_valid L hL N hN).1
  have hfam := (Comb.tbm_spec _ rank hv hrank (sellerVirtualSurplus (tightMarket L N) t)).1
  have hd := diag hfam he
  have hm : buyerMatched ((gsom (tightMarket L N) rank).alloc t) e.1 := ⟨e, he, rfl⟩
  rw [show (gsom (tightMarket L N) rank).buyerPay t e.1 =
    (thresholdMechanism (gsom (tightMarket L N) rank).alloc).buyerPay t e.1 from rfl,
    buyerPay_eq _ t e.1 hm]
  refine le_csInf ⟨t.1 e.1, hnn.1 _, by rw [update_self_b]; exact hm⟩ ?_
  rintro x ⟨hx0, e', he', he'1⟩
  have hfam' := (Comb.tbm_spec _ rank hv hrank
    (sellerVirtualSurplus (tightMarket L N) (updateBuyer t e.1 x))).1
  have he'eq := eq_of_fst hfam' he' e.1 he'1
  have h := (Comb.gsom_edge _ rank hv hrank (updateBuyer t e.1 x) he').2
  rw [he'eq] at h
  simp only [updateBuyer, Function.update_self] at h
  have h2 := h.trans (VV.virtualValue_le (hv.buyerLaw_valid _) x)
  rw [hd]
  exact EReal.coe_le_coe_iff.1 h2
theorem gsom_pay0 (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t)
    (hA : (gsom (tightMarket L N) rank).alloc t = {(0, 0)}) :
    (N : ℝ) * cappedD L / tLam L N ≤ (gsom (tightMarket L N) rank).buyerPay t 0 := by
  have hv := (tight_valid L hL N hN).1
  have hm : buyerMatched ((gsom (tightMarket L N) rank).alloc t) 0 :=
    ⟨(0, 0), by rw [hA]; exact Finset.mem_singleton_self _, rfl⟩
  rw [show (gsom (tightMarket L N) rank).buyerPay t 0 =
    (thresholdMechanism (gsom (tightMarket L N) rank).alloc).buyerPay t 0 from rfl,
    buyerPay_eq _ t 0 hm]
  refine le_csInf ⟨t.1 0, by rw [ht.1]; exact D0_nonneg hL N, by rw [update_self_b]; exact hm⟩ ?_
  rintro x ⟨hx0, e', he', he'1⟩
  have hfam' := (Comb.tbm_spec _ rank hv hrank
    (sellerVirtualSurplus (tightMarket L N) (updateBuyer t 0 x))).1
  have he'eq := eq_of_fst hfam' he' 0 he'1
  have h := (Comb.gsom_edge _ rank hv hrank (updateBuyer t 0 x) he').1
  rw [he'eq] at h
  simp only [updateBuyer, Function.update_self] at h
  rw [buyerLaw_zero, Dirac.virtualValue_dirac _ (D0_nonneg hL N)] at h
  by_contra hlt
  exact h (if_neg hlt)
theorem gbom_q_bounds (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (hnn : IsNonnegProfile t)
    {e : Fin (N + 1) × Fin (N + 1)} (he : e ∈ (gbom (tightMarket L N) rank).alloc t) :
    t.2 e.2 ≤ (gbom (tightMarket L N) rank).sellerPay t e.2 ∧
      (gbom (tightMarket L N) rank).sellerPay t e.2 ≤ t.1 e.1 := by
  have hv := (tight_valid L hL N hN).1
  have hfam := (Comb.tbm_spec _ rank hv hrank (buyerVirtualSurplus (tightMarket L N) t)).1
  have hd := diag hfam he
  have hm : sellerMatched ((gbom (tightMarket L N) rank).alloc t) e.2 := ⟨e, he, rfl⟩
  rw [show (gbom (tightMarket L N) rank).sellerPay t e.2 =
    (thresholdMechanism (gbom (tightMarket L N) rank).alloc).sellerPay t e.2 from rfl,
    sellerPay_eq _ t e.2 hm]
  have hmem : t.2 e.2 ∈ {x : ℝ | 0 ≤ x ∧
      sellerMatched ((gbom (tightMarket L N) rank).alloc (updateSeller t e.2 x)) e.2} :=
    ⟨hnn.2 _, by rw [update_self_s]; exact hm⟩
  have hub : ∀ x ∈ {x : ℝ | 0 ≤ x ∧
      sellerMatched ((gbom (tightMarket L N) rank).alloc (updateSeller t e.2 x)) e.2}, x ≤ t.1 e.1 := by
    rintro x ⟨hx0, e', he', he'2⟩
    have hfam' := (Comb.tbm_spec _ rank hv hrank
      (buyerVirtualSurplus (tightMarket L N) (updateSeller t e.2 x))).1
    have he'eq := eq_of_snd hfam' he' e.2 he'2
    have h := (Comb.gbom_edge _ rank hv hrank (updateSeller t e.2 x) he').2
    rw [he'eq] at h
    simp only [updateSeller, Function.update_self] at h
    have h2 := (VV.le_virtualCost (hv.sellerLaw_valid _) x).trans h
    rw [← hd]
    exact EReal.coe_le_coe_iff.1 h2
  exact ⟨le_csSup ⟨t.1 e.1, hub⟩ hmem, csSup_le ⟨_, hmem⟩ hub⟩
theorem gbom_q0 (hL : 2 ≤ L) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank)
    (t : Profile (Fin (N + 1)) (Fin (N + 1))) (ht : Good L N t)
    (hA : (gbom (tightMarket L N) rank).alloc t = {(0, 0)}) :
    (gbom (tightMarket L N) rank).sellerPay t 0 ≤ 0 := by
  have hv := (tight_valid L hL N hN).1
  have hm : sellerMatched ((gbom (tightMarket L N) rank).alloc t) 0 :=
    ⟨(0, 0), by rw [hA]; exact Finset.mem_singleton_self _, rfl⟩
  rw [show (gbom (tightMarket L N) rank).sellerPay t 0 =
    (thresholdMechanism (gbom (tightMarket L N) rank).alloc).sellerPay t 0 from rfl,
    sellerPay_eq _ t 0 hm]
  refine csSup_le ⟨t.2 0, by rw [ht.2.1], by rw [update_self_s]; exact hm⟩ ?_
  rintro x ⟨hx0, e', he', he'2⟩
  have hfam' := (Comb.tbm_spec _ rank hv hrank
    (buyerVirtualSurplus (tightMarket L N) (updateSeller t 0 x))).1
  have he'eq := eq_of_snd hfam' he' 0 he'2
  have h := (Comb.gbom_edge _ rank hv hrank (updateSeller t 0 x) he').1
  rw [he'eq] at h
  simp only [updateSeller, Function.update_self] at h
  rw [sellerLaw_zero, Dirac.virtualCost_dirac_zero] at h
  by_contra hlt
  exact h (if_neg hlt)
end MatchingGFT.TightE.Tight.AuxTP
namespace MatchingGFT.TightE.Tight
theorem tight_profitS (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank) :
    profitS (tightMarket L N) (gsom (tightMarket L N) rank) ≤
      expectedGFT (tightMarket L N) (gsom (tightMarket L N) rank) ∧
    (N : ℝ) * cappedD L * (1 - chebP L N) / tLam L N ≤
      profitS (tightMarket L N) (gsom (tightMarket L N) rank) := by
  have hv := (tight_valid L hL N hN).1
  have := Meas.typeMeasure_isProb (tightMarket L N) hv
  have hgood := AuxTP.good_ae hL hN
  set m := tightMarket L N with hmdef
  have hfam : ∀ t, (gsom m rank).alloc t ∈ m.family := fun t =>
    (Comb.tbm_spec _ rank hv hrank (sellerVirtualSurplus m t)).1
  have hint : Integrable (fun t => ∑ i, (gsom m rank).buyerPay t i -
      ∑ e ∈ (gsom m rank).alloc t, t.2 e.2) (typeMeasure m) :=
    (integrable_finsetSum _ fun i _ => Meas.integrable_gsom_buyerPay m rank hv hrank i).sub
      (AuxTP.integrable_sum_alloc m hv _ (Meas.measurableSet_gsom m rank hv hrank) hfam
        (fun e t => t.2 e.2) (fun e => Meas.integrable_seller m hv e.2) (fun e => by fun_prop))
  have hsum : ∀ t, ∑ i, (gsom m rank).buyerPay t i - ∑ e ∈ (gsom m rank).alloc t, t.2 e.2 =
      ∑ e ∈ (gsom m rank).alloc t, ((gsom m rank).buyerPay t e.1 - t.2 e.2) := by
    intro t
    rw [Finset.sum_sub_distrib]
    congr 1
    exact AuxTP.sum_buyerPay (gsom m rank).alloc t (Comb.family_unique m hv (hfam t)).1
  refine ⟨?_, ?_⟩
  · refine integral_mono_ae hint (Meas.integrable_gft_gsom m rank hv hrank) ?_
    filter_upwards [hgood] with t ht
    have hnn := AuxTP.good_nonneg hL ht
    rw [hsum t]
    unfold gft
    exact Finset.sum_le_sum fun e he => by
      linarith [(Meas.gsom_buyerPay_bounds m rank hv hrank t hnn e.1).2]
  · have hD0 := AuxTP.D0_nonneg hL N
    have h := AuxTP.integral_lower _ _ hint _ _ _ hD0 (tight_prob_S L hL N hN) (by
      filter_upwards [hgood] with t ht
      have hnn := AuxTP.good_nonneg hL ht
      rw [hsum t]
      by_cases hA : (gsom m rank).alloc t = {(0, 0)}
      · rw [hA, Finset.sum_singleton]
        have h1 := AuxTP.gsom_pay0 hL hN rank hrank t ht hA
        have h2 : ∀ s : Set (Profile (Fin (N + 1)) (Fin (N + 1))),
            0 ≤ s.indicator (1 : Profile (Fin (N + 1)) (Fin (N + 1)) → ℝ) t :=
          fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) _
        refine le_trans (sub_le_self _ (mul_nonneg hD0 (h2 _))) ?_
        rw [ht.2.1]
        linarith
      · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun e he => by
          linarith [AuxTP.gsom_pay_ge hL hN rank hrank t hnn he])
        rw [Set.indicator_of_mem, Pi.one_apply, mul_one, sub_self]
        exact subset_toMeasurable _ _ (AuxTP.gsom_mem_E hL hN rank hrank t ht hA))
    refine le_trans (le_of_eq ?_) h
    ring
theorem tight_profitB (L : ℝ) (hL : 2 ≤ L) (N : ℕ) (hN : 1 ≤ N)
    (rank : Finset (Fin (N + 1) × Fin (N + 1)) → ℕ) (hrank : IsTieOrder (tightMarket L N) rank) :
    profitB (tightMarket L N) (gbom (tightMarket L N) rank) ≤
      expectedGFT (tightMarket L N) (gbom (tightMarket L N) rank) ∧
    (N : ℝ) * cappedD L * (1 - chebP L N) / tLam L N ≤
      profitB (tightMarket L N) (gbom (tightMarket L N) rank) := by
  have hv := (tight_valid L hL N hN).1
  have := Meas.typeMeasure_isProb (tightMarket L N) hv
  have hgood := AuxTP.good_ae hL hN
  set m := tightMarket L N with hmdef
  have hfam : ∀ t, (gbom m rank).alloc t ∈ m.family := fun t =>
    (Comb.tbm_spec _ rank hv hrank (buyerVirtualSurplus m t)).1
  have hint : Integrable (fun t => ∑ e ∈ (gbom m rank).alloc t, t.1 e.1 -
      ∑ j, (gbom m rank).sellerPay t j) (typeMeasure m) :=
    (AuxTP.integrable_sum_alloc m hv _ (Meas.measurableSet_gbom m rank hv hrank) hfam
        (fun e t => t.1 e.1) (fun e => Meas.integrable_buyer m hv e.1) (fun e => by fun_prop)).sub
      (integrable_finsetSum _ fun j _ => Meas.integrable_gbom_sellerPay m rank hv hrank j)
  have hsum : ∀ t, ∑ e ∈ (gbom m rank).alloc t, t.1 e.1 - ∑ j, (gbom m rank).sellerPay t j =
      ∑ e ∈ (gbom m rank).alloc t, (t.1 e.1 - (gbom m rank).sellerPay t e.2) := by
    intro t
    rw [Finset.sum_sub_distrib]
    congr 1
    exact AuxTP.sum_sellerPay (gbom m rank).alloc t (Comb.family_unique m hv (hfam t)).2
  refine ⟨?_, ?_⟩
  · refine integral_mono_ae hint (Meas.integrable_gft_gbom m rank hv hrank) ?_
    filter_upwards [hgood] with t ht
    have hnn := AuxTP.good_nonneg hL ht
    rw [hsum t]
    unfold gft
    exact Finset.sum_le_sum fun e he => by
      linarith [(AuxTP.gbom_q_bounds hL hN rank hrank t hnn he).1]
  · have hD0 := AuxTP.D0_nonneg hL N
    have h := AuxTP.integral_lower _ _ hint _ _ _ hD0 (tight_prob_B L hL N hN) (by
      filter_upwards [hgood] with t ht
      have hnn := AuxTP.good_nonneg hL ht
      rw [hsum t]
      by_cases hA : (gbom m rank).alloc t = {(0, 0)}
      · rw [hA, Finset.sum_singleton]
        have h1 := AuxTP.gbom_q0 hL hN rank hrank t ht hA
        have h2 : ∀ s : Set (Profile (Fin (N + 1)) (Fin (N + 1))),
            0 ≤ s.indicator (1 : Profile (Fin (N + 1)) (Fin (N + 1)) → ℝ) t :=
          fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) _
        refine le_trans (sub_le_self _ (mul_nonneg hD0 (h2 _))) ?_
        rw [ht.1]
        linarith
      · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun e he => by
          linarith [(AuxTP.gbom_q_bounds hL hN rank hrank t hnn he).2])
        rw [Set.indicator_of_mem, Pi.one_apply, mul_one, sub_self]
        exact subset_toMeasurable _ _ (AuxTP.gbom_mem_E hL hN rank hrank t ht hA))
    refine le_trans (le_of_eq ?_) h
    ring
end MatchingGFT.TightE.Tight

end

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Glue41
open Tight
theorem gd_bound (ε : ℝ) (hε : 0 < ε) (hεe : ε < Real.exp 1) (L : ℝ) (hL : 2 ≤ L)
    (hLε : 18 / ε ≤ L) : (Real.exp 1 - ε / 2) * cappedD L ≤ cappedG L := by
  obtain ⟨-, -, -, -, -, -, -, hg, hps, -⟩ := lemma_4_2 L hL
  have hd : cappedD L = (1 + 1 / L) * (Real.exp (-L) * (1 + (L - 2) / Real.exp 1)) := by
    rw [cappedD, hps]
  rw [hd, hg]
  have hE1 := Real.exp_one_gt_d9
  have hE2 := Real.exp_one_lt_d9
  set E := Real.exp 1 with hE
  have hx : 0 < Real.exp (-L) := Real.exp_pos _
  have hL0 : 0 < L := by linarith
  have hEp : 0 < E := by linarith
  have hLε' : 18 ≤ ε * L := by
    have h := mul_le_mul_of_nonneg_right hLε hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at h; linarith
  have hsq : 9 * L ≤ ε / 2 * L ^ 2 := by nlinarith
  have hpos : 0 ≤ ε / 2 * ((E - 1) * L + (E - 2)) := by
    have : 0 ≤ (E - 1) * L + (E - 2) := by nlinarith
    positivity
  have hE3 : E * (E - 1) ≤ 4.7 := by nlinarith
  have hE4 : E * (E - 2) ≤ 2 := by nlinarith
  have hexp : E * L ^ 2 - (E - ε / 2) * ((L + 1) * (E + L - 2)) =
      ε / 2 * L ^ 2 + ε / 2 * ((E - 1) * L + (E - 2)) - E * (E - 1) * L - E * (E - 2) := by ring
  have key : (E - ε / 2) * ((L + 1) * (E + L - 2)) ≤ E * L ^ 2 := by
    have : E * (E - 1) * L ≤ 4.7 * L := mul_le_mul_of_nonneg_right hE3 hL0.le
    nlinarith
  have h1 : (E - ε / 2) * ((1 + 1 / L) * (Real.exp (-L) * (1 + (L - 2) / E))) =
      Real.exp (-L) * ((E - ε / 2) * ((L + 1) * (E + L - 2))) / (E * L) := by
    field_simp
    ring
  rw [h1, div_le_iff₀ (by positivity)]
  have : Real.exp (-L) * ((E - ε / 2) * ((L + 1) * (E + L - 2))) ≤ Real.exp (-L) * (E * L ^ 2) :=
    mul_le_mul_of_nonneg_left key hx.le
  nlinarith
theorem arith (e ε ε' d g x : ℝ) (he : 0 < e) (hd : 0 < d) (hx : 0 ≤ x) (hc : 0 < e - ε)
    (hgd : (e - ε' / 2) * d ≤ g) (hεε : ε' ≤ ε) (hP2 : x ≤ ε' * d / (2 * e)) (hε'0 : 0 < ε') :
    (e - ε) * (d + x) ≤ g := by
  have h3 : e * x ≤ ε' * d / 2 := by
    have := mul_le_mul_of_nonneg_left hP2 he.le
    have h4 : e * (ε' * d / (2 * e)) = ε' * d / 2 := by field_simp
    linarith
  have hε0 : 0 ≤ ε := by linarith
  have h5 : (e - ε) * x ≤ e * x := by nlinarith [mul_nonneg hε0 hx]
  nlinarith
theorem theorem_4_1' :
    ∀ ε : ℝ, 0 < ε → ∃ (n k : ℕ) (m : Market (Fin n) (Fin k)), m.IsValid ∧
      (∀ i, IsRegularBuyerLaw (m.buyerLaw i) ∧ IsSupportedOnUnit (m.buyerLaw i)) ∧
      (∀ j, IsRegularSellerLaw (m.sellerLaw j) ∧ IsSupportedOnUnit (m.sellerLaw j)) ∧
      HasDisjointEdges m ∧ IsKnapsackFeasibility m ∧
      ∀ rank : Finset (Fin n × Fin k) → ℕ, IsTieOrder m rank →
        0 < groExpectedGFT m rank ∧
        (Real.exp 1 - ε) * groExpectedGFT m rank ≤ firstBestValue m rank ∧
        0 < (1 / 2) * (profitS m (gsom m rank) + profitB m (gbom m rank)) ∧
        (Real.exp 1 - ε) * ((1 / 2) * (profitS m (gsom m rank) + profitB m (gbom m rank))) ≤
          firstBestValue m rank := by
  intro ε hε
  set ε' := min ε (Real.exp 1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  have hε'e : ε' < Real.exp 1 := by
    have := min_le_right ε (Real.exp 1 / 2); have := Real.exp_pos 1; linarith
  set L : ℝ := max 2 (18 / ε') with hLdef
  have hL : 2 ≤ L := le_max_left _ _
  have hLε : 18 / ε' ≤ L := le_max_right _ _
  have hgd := gd_bound ε' hε'0 hε'e L hL hLε
  have hd0 : 0 < cappedD L := cappedD_pos L hL
  obtain ⟨hPSeq, hPBd, -⟩ := section_4_2_display L hL
  set δ := cappedD L - cappedPS L with hδ
  have hδ0 : 0 < δ := by rw [hδ, hPSeq]; linarith
  have hL0 : 0 < L := by linarith
  set T : ℝ := L ^ 2 / δ ^ 2 * (2 + 2 * Real.exp 1 * L / (ε' * cappedD L)) with hT
  obtain ⟨N, hN⟩ := exists_nat_gt T
  have hT0 : 0 ≤ T := by positivity
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt hT0 hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set A : ℝ := L ^ 2 / δ ^ 2 with hA
  set K : ℝ := 2 * Real.exp 1 * L / (ε' * cappedD L) with hK
  have hA0 : 0 < A := by positivity
  have hK0 : 0 < K := by positivity
  have hcP : chebP L N = A / N := by
    rw [chebP, ← hδ, hA]; field_simp
  have hNT : A * (2 + K) < N := by simpa [hT, hA, hK] using hN
  have hP1 : chebP L N ≤ 1 / 2 := by
    rw [hcP, div_le_iff₀ hNpos]; nlinarith
  have hP2 : L * chebP L N ≤ ε' * cappedD L / (2 * Real.exp 1) := by
    rw [hcP]
    have hc : ε' * cappedD L / (2 * Real.exp 1) = L / K := by
      rw [hK]; field_simp
    rw [hc, mul_div_assoc']
    rw [div_le_div_iff₀ hNpos hK0]
    nlinarith
  obtain ⟨hvalid, hbuy, hsel, hdisj, hknap⟩ := tight_valid L hL N hN1
  refine ⟨N + 1, N + 1, tightMarket L N, hvalid, hbuy, hsel, hdisj, hknap, ?_⟩
  intro rank hrank
  have hfb := tight_fb L hL N hN1 rank hrank
  obtain ⟨hS1, hS2⟩ := tight_gsom_gft L hL N hN1 rank hrank
  obtain ⟨hB1, hB2⟩ := tight_gbom_gft L hL N hN1 rank hrank
  obtain ⟨hpS1, hpS2⟩ := tight_profitS L hL N hN1 rank hrank
  obtain ⟨hpB1, hpB2⟩ := tight_profitB L hL N hN1 rank hrank
  have hΛ := tLam_pos L hL N
  set Λ := tLam L N
  set ES := expectedGFT (tightMarket L N) (gsom (tightMarket L N) rank)
  set EB := expectedGFT (tightMarket L N) (gbom (tightMarket L N) rank)
  set PS := profitS (tightMarket L N) (gsom (tightMarket L N) rank)
  set PB := profitB (tightMarket L N) (gbom (tightMarket L N) rank)
  set FB := firstBestValue (tightMarket L N) rank
  have hgro : groExpectedGFT (tightMarket L N) rank = (1 / 2) * ES + (1 / 2) * EB := by
    simp [groExpectedGFT, coinAverage, gro, ES, EB]
  rw [hgro]
  set P := chebP L N
  have hd := hd0
  have hg0 : 0 ≤ cappedG L := by
    have : 0 ≤ (Real.exp 1 - ε' / 2) * cappedD L := mul_nonneg (by linarith) hd0.le
    linarith
  have hlow : 0 < (N : ℝ) * cappedD L / Λ := by positivity
  have hES0 : 0 < ES := lt_of_lt_of_le hlow hS1
  have hEB0 : 0 < EB := lt_of_lt_of_le hlow hB1
  have hplow : 0 < (N : ℝ) * cappedD L * (1 - P) / Λ := by
    have : 0 < 1 - P := by linarith
    positivity
  have hFB0 : 0 ≤ FB := le_trans (by positivity) hfb
  have hupper : (1 / 2) * ES + (1 / 2) * EB ≤ (N : ℝ) * (cappedD L + L * P) / Λ := by linarith
  have hkey : (Real.exp 1 - ε) * ((N : ℝ) * (cappedD L + L * P) / Λ) ≤ (N : ℝ) * cappedG L / Λ := by
    by_cases hc : Real.exp 1 - ε ≤ 0
    · have : 0 ≤ (N : ℝ) * (cappedD L + L * P) / Λ := by
        have : 0 ≤ P := by rw [hcP]; positivity
        positivity
      have : (Real.exp 1 - ε) * ((N : ℝ) * (cappedD L + L * P) / Λ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc this
      have : 0 ≤ (N : ℝ) * cappedG L / Λ := by positivity
      linarith
    · push Not at hc
      have hεε : ε' ≤ ε := min_le_left _ _
      have hLP : 0 ≤ L * P := by
        have : 0 ≤ P := by rw [hcP]; positivity
        positivity
      have h1 := arith (Real.exp 1) ε ε' (cappedD L) (cappedG L) (L * P) (Real.exp_pos 1) hd0 hLP hc
        hgd hεε hP2 hε'0
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hΛ]
      nlinarith [h1, hNpos]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · by_cases hc : Real.exp 1 - ε ≤ 0
    · have : (Real.exp 1 - ε) * ((1 / 2) * ES + (1 / 2) * EB) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
      linarith
    · push Not at hc
      calc (Real.exp 1 - ε) * ((1 / 2) * ES + (1 / 2) * EB)
          ≤ (Real.exp 1 - ε) * ((N : ℝ) * (cappedD L + L * P) / Λ) :=
            mul_le_mul_of_nonneg_left hupper hc.le
        _ ≤ (N : ℝ) * cappedG L / Λ := hkey
        _ ≤ FB := hfb
  · have : 0 < (1 / 2) * (PS + PB) := by
      have := lt_of_lt_of_le hplow hpS2; have := lt_of_lt_of_le hplow hpB2; positivity
    exact this
  · by_cases hc : Real.exp 1 - ε ≤ 0
    · have h0 : 0 < (1 / 2) * (PS + PB) := by
        have := lt_of_lt_of_le hplow hpS2; have := lt_of_lt_of_le hplow hpB2; positivity
      have : (Real.exp 1 - ε) * ((1 / 2) * (PS + PB)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc h0.le
      linarith
    · push Not at hc
      calc (Real.exp 1 - ε) * ((1 / 2) * (PS + PB))
          ≤ (Real.exp 1 - ε) * ((N : ℝ) * (cappedD L + L * P) / Λ) := by
            apply mul_le_mul_of_nonneg_left _ hc.le; linarith
        _ ≤ (N : ℝ) * cappedG L / Λ := hkey
        _ ≤ FB := hfb
end MatchingGFT.TightE.Glue41

end

open MeasureTheory
open MatchingGFT.TightE
theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ (n k : ℕ) (m : Market (Fin n) (Fin k)), m.IsValid ∧
      (∀ i, IsRegularBuyerLaw (m.buyerLaw i) ∧ IsSupportedOnUnit (m.buyerLaw i)) ∧
      (∀ j, IsRegularSellerLaw (m.sellerLaw j) ∧ IsSupportedOnUnit (m.sellerLaw j)) ∧
      HasDisjointEdges m ∧ IsKnapsackFeasibility m ∧
      ∀ rank : Finset (Fin n × Fin k) → ℕ, IsTieOrder m rank →
        0 < groExpectedGFT m rank ∧
        (Real.exp 1 - ε) * groExpectedGFT m rank ≤ firstBestValue m rank ∧
        0 < (1 / 2) * (profitS m (gsom m rank) + profitB m (gbom m rank)) ∧
        (Real.exp 1 - ε) * ((1 / 2) * (profitS m (gsom m rank) + profitB m (gbom m rank))) ≤
          firstBestValue m rank :=
  MatchingGFT.TightE.Glue41.theorem_4_1'

