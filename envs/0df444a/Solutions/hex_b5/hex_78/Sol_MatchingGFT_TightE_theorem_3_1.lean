-- Prove2me | solution 1 for MatchingGFT.TightE.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:25:58.818048+00:00
-- url     : https://prove2.me/submissions/a8fb68f4-eb2d-4195-8aad-5e04f8fdbb4a

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_c3.hex_7b.Def_MatchingGFT_TightE_Quantile
import Definitions.hex_39.hex_93.Def_MatchingGFT_TightE_Mechanism
import Definitions.hex_69.hex_54.Def_MatchingGFT_TightE_Regions
import Theorems.hex_8e.hex_1f.Thm_MatchingGFT_TightE_lemma_3_9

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
namespace MatchingGFT.TightE.Incent
variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace AuxI
theorem uB (t : Profile B S) (i : B) (a b : ℝ) :
    updateBuyer (updateBuyer t i a) i b = updateBuyer t i b := by
  simp [updateBuyer]
theorem uS (t : Profile B S) (j : S) (a b : ℝ) :
    updateSeller (updateSeller t j a) j b = updateSeller t j b := by
  simp [updateSeller]
open Classical in
theorem buyerU (alloc : Profile B S → Finset (B × S)) (t : Profile B S) (i : B) (x x0 : ℝ) :
    buyerUtility (thresholdMechanism alloc) (updateBuyer t i x0) i x =
      if buyerMatched (alloc (updateBuyer t i x0)) i then
        x - sInf {y : ℝ | 0 ≤ y ∧ buyerMatched (alloc (updateBuyer t i y)) i} else 0 := by
  by_cases h : buyerMatched (alloc (updateBuyer t i x0)) i
  · simp only [buyerUtility, thresholdMechanism, uB, h, if_true]
  · simp only [buyerUtility, thresholdMechanism, uB, h, if_false, sub_zero]
open Classical in
theorem sellerU (alloc : Profile B S → Finset (B × S)) (t : Profile B S) (j : S) (x x0 : ℝ) :
    sellerUtility (thresholdMechanism alloc) (updateSeller t j x0) j x =
      if sellerMatched (alloc (updateSeller t j x0)) j then
        sSup {y : ℝ | 0 ≤ y ∧ sellerMatched (alloc (updateSeller t j y)) j} - x else 0 := by
  by_cases h : sellerMatched (alloc (updateSeller t j x0)) j
  · simp only [sellerUtility, thresholdMechanism, uS, h, if_true]
  · simp only [sellerUtility, thresholdMechanism, uS, h, if_false, sub_zero]
open Classical in
theorem buyer_core (P : ℝ → Prop) (hup : ∀ y z, 0 ≤ y → y ≤ z → P y → P z) (x x0 : ℝ)
    (hx : 0 ≤ x) (hx0 : 0 ≤ x0) :
    ((if P x0 then x - sInf {y : ℝ | 0 ≤ y ∧ P y} else 0) ≤
      (if P x then x - sInf {y : ℝ | 0 ≤ y ∧ P y} else 0)) ∧
      0 ≤ (if P x then x - sInf {y : ℝ | 0 ≤ y ∧ P y} else 0) := by
  set T := {y : ℝ | 0 ≤ y ∧ P y}
  have hbdd : BddBelow T := ⟨0, fun y hy => hy.1⟩
  by_cases hxT : P x
  · have hp : sInf T ≤ x := csInf_le hbdd ⟨hx, hxT⟩
    simp only [hxT, if_true]
    refine ⟨?_, by linarith⟩
    split_ifs <;> linarith
  · simp only [hxT, if_false, le_refl, and_true]
    split_ifs with h0
    · have hne : T.Nonempty := ⟨x0, hx0, h0⟩
      have : x ≤ sInf T := by
        by_contra hlt
        push Not at hlt
        obtain ⟨y, hyT, hyx⟩ := exists_lt_of_csInf_lt hne hlt
        exact hxT (hup y x hyT.1 hyx.le hyT.2)
      linarith
    · exact le_rfl
open Classical in
theorem seller_core (P : ℝ → Prop) (hbdd : BddAbove {y : ℝ | 0 ≤ y ∧ P y})
    (hdown : ∀ y z, 0 ≤ z → z ≤ y → P y → P z) (x x0 : ℝ) (hx : 0 ≤ x) (hx0 : 0 ≤ x0) :
    ((if P x0 then sSup {y : ℝ | 0 ≤ y ∧ P y} - x else 0) ≤
      (if P x then sSup {y : ℝ | 0 ≤ y ∧ P y} - x else 0)) ∧
      0 ≤ (if P x then sSup {y : ℝ | 0 ≤ y ∧ P y} - x else 0) := by
  set U := {y : ℝ | 0 ≤ y ∧ P y}
  by_cases hxU : P x
  · have hq : x ≤ sSup U := le_csSup hbdd ⟨hx, hxU⟩
    simp only [hxU, if_true]
    refine ⟨?_, by linarith⟩
    split_ifs <;> linarith
  · simp only [hxU, if_false, le_refl, and_true]
    split_ifs with h0
    · have hne : U.Nonempty := ⟨x0, hx0, h0⟩
      have : sSup U ≤ x := by
        by_contra hlt
        push Not at hlt
        obtain ⟨y, hyU, hyx⟩ := exists_lt_of_lt_csSup hne hlt
        exact hxU (hdown y x hx hyx.le hyU.2)
      linarith
    · exact le_rfl
theorem coinAverage_const (u : ℝ) : coinAverage (fun _ : Bool => u) = u := by
  unfold coinAverage; ring
end AuxI
theorem threshold_dsic_ir (alloc : Profile B S → Finset (B × S))
    (hb : ∀ t : Profile B S, IsNonnegProfile t → ∀ (i : B) (x y : ℝ), 0 ≤ x → x ≤ y →
      buyerMatched (alloc (updateBuyer t i x)) i → buyerMatched (alloc (updateBuyer t i y)) i)
    (hs : ∀ t : Profile B S, IsNonnegProfile t → ∀ (j : S) (x y : ℝ), 0 ≤ y → y ≤ x →
      sellerMatched (alloc (updateSeller t j x)) j → sellerMatched (alloc (updateSeller t j y)) j)
    (hbdd : ∀ t : Profile B S, IsNonnegProfile t → ∀ j : S,
      BddAbove {x : ℝ | 0 ≤ x ∧ sellerMatched (alloc (updateSeller t j x)) j}) :
    IsDSIC (fun _ : Bool => thresholdMechanism alloc) ∧
      IsExPostIR (fun _ : Bool => thresholdMechanism alloc) := by
  refine ⟨⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩
  · intro t ht i x x' hx hx'
    simp only [AuxI.coinAverage_const, AuxI.buyerU]
    exact (AuxI.buyer_core (fun y => buyerMatched (alloc (updateBuyer t i y)) i)
      (fun y z hy hyz h => hb t ht i y z hy hyz h) x x' hx hx').1
  · intro t ht j x x' hx hx'
    simp only [AuxI.coinAverage_const, AuxI.sellerU]
    exact (AuxI.seller_core (fun y => sellerMatched (alloc (updateSeller t j y)) j) (hbdd t ht j)
      (fun y z hz hzy h => hs t ht j y z hz hzy h) x x' hx hx').1
  · intro t ht i x hx
    simp only [AuxI.buyerU]
    exact (AuxI.buyer_core (fun y => buyerMatched (alloc (updateBuyer t i y)) i)
      (fun y z hy hyz h => hb t ht i y z hy hyz h) x x hx hx).2
  · intro t ht j x hx
    simp only [AuxI.sellerU]
    exact (AuxI.seller_core (fun y => sellerMatched (alloc (updateSeller t j y)) j) (hbdd t ht j)
      (fun y z hz hzy h => hs t ht j y z hz hzy h) x x hx hx).2
theorem gsom_dsic_ir (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) :
    IsDSIC (fun _ : Bool => gsom m rank) ∧ IsExPostIR (fun _ : Bool => gsom m rank) := by
  refine threshold_dsic_ir (fun t => tieBrokenMax m rank (sellerVirtualSurplus m t)) ?_ ?_ ?_
  · intro t ht i x y hx hxy hmat
    have h := Comb.gsom_buyer_mono m rank hm hrank (updateBuyer t i x) i y hmat
      (by simp only [updateBuyer, Function.update_self]; exact VV.virtualValue_mono _ hxy)
    rw [AuxI.uB] at h
    show buyerMatched ((gsom m rank).alloc (updateBuyer t i y)) i
    rw [h]; exact hmat
  · intro t ht j x y hy hyx hmat
    have h := Comb.gsom_seller_mono m rank hm hrank (updateSeller t j x) j y hmat
      (by simp only [updateSeller, Function.update_self]; exact hyx)
    rw [AuxI.uS] at h
    show sellerMatched ((gsom m rank).alloc (updateSeller t j y)) j
    rw [h]; exact hmat
  · intro t ht j
    refine ⟨∑ i, t.1 i, ?_⟩
    rintro y ⟨hy0, e, he, hej⟩
    have h := (Comb.gsom_edge m rank hm hrank (updateSeller t j y) he).2
    have h2 := VV.virtualValue_le (hm.buyerLaw_valid e.1) (t.1 e.1)
    simp only [updateSeller, Function.update_apply, hej, if_true] at h
    have h3 : y ≤ t.1 e.1 := by exact_mod_cast h.trans h2
    exact h3.trans (Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ e.1))
theorem gbom_dsic_ir (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) :
    IsDSIC (fun _ : Bool => gbom m rank) ∧ IsExPostIR (fun _ : Bool => gbom m rank) := by
  refine threshold_dsic_ir (fun t => tieBrokenMax m rank (buyerVirtualSurplus m t)) ?_ ?_ ?_
  · intro t ht i x y hx hxy hmat
    have h := Comb.gbom_buyer_mono m rank hm hrank (updateBuyer t i x) i y hmat
      (by simp only [updateBuyer, Function.update_self]; exact hxy)
    rw [AuxI.uB] at h
    show buyerMatched ((gbom m rank).alloc (updateBuyer t i y)) i
    rw [h]; exact hmat
  · intro t ht j x y hy hyx hmat
    have h := Comb.gbom_seller_mono m rank hm hrank (updateSeller t j x) j y hmat
      (by simp only [updateSeller, Function.update_self]; exact VV.virtualCost_mono _ hyx)
    rw [AuxI.uS] at h
    show sellerMatched ((gbom m rank).alloc (updateSeller t j y)) j
    rw [h]; exact hmat
  · intro t ht j
    refine ⟨∑ i, t.1 i, ?_⟩
    rintro y ⟨hy0, e, he, hej⟩
    have h := (Comb.gbom_edge m rank hm hrank (updateSeller t j y) he).2
    have h2 := VV.le_virtualCost (hm.sellerLaw_valid e.2) ((updateSeller t j y).2 e.2)
    have h4 := h2.trans h
    simp only [updateSeller, Function.update_apply, hej, if_true] at h4
    have h3 : y ≤ t.1 e.1 := by exact_mod_cast h4
    exact h3.trans (Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ e.1))
theorem gro_dsic_ir (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) : IsDSIC (gro m rank) ∧ IsExPostIR (gro m rank) := by
  obtain ⟨hd1, hi1⟩ := gsom_dsic_ir m hm rank hrank
  obtain ⟨hd2, hi2⟩ := gbom_dsic_ir m hm rank hrank
  refine ⟨⟨?_, ?_⟩, fun b => ?_⟩
  · intro t ht i x x' hx hx'
    have h1 := hd1.1 t ht i x x' hx hx'
    have h2 := hd2.1 t ht i x x' hx hx'
    simp only [AuxI.coinAverage_const] at h1 h2
    unfold coinAverage gro
    simp only [if_true, Bool.false_eq_true, if_false]
    linarith
  · intro t ht j x x' hx hx'
    have h1 := hd1.2 t ht j x x' hx hx'
    have h2 := hd2.2 t ht j x x' hx hx'
    simp only [AuxI.coinAverage_const] at h1 h2
    unfold coinAverage gro
    simp only [if_true, Bool.false_eq_true, if_false]
    linarith
  · cases b
    · simpa [gro] using hi2 false
    · simpa [gro] using hi1 true
end MatchingGFT.TightE.Incent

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

open MeasureTheory Set
namespace MatchingGFT.TightE.WBB.AuxW
theorem mp_update {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hmeas : Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using measurable_snd
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext ⟨v, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have : (fun j => μ j (Function.update s i Set.univ j)) =
      Function.update (fun j => μ j (s j)) i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [this, Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ
    (fun j => μ j (s j)) (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, mul_comm, one_mul]
theorem integral_update {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) (f : (ι → ℝ) → ℝ)
    (hf : Integrable f (Measure.pi μ)) :
    ∫ v, f v ∂Measure.pi μ = ∫ v, ∫ x, f (Function.update v i x) ∂μ i ∂Measure.pi μ := by
  have hmp := mp_update μ i
  have hf' : Integrable (fun p : (ι → ℝ) × ℝ => f (Function.update p.1 i p.2))
      ((Measure.pi μ).prod (μ i)) := by
    have := hf
    rw [← hmp.map_eq] at this
    exact this.comp_measurable hmp.measurable
  rw [← integral_prod _ hf']
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable]
  rw [hmp.map_eq]; exact hf.aestronglyMeasurable
variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
theorem buyer_split (m : Market B S) (hm : m.IsValid) (i : B) (h : Profile B S → ℝ)
    (hh : Integrable h (typeMeasure m))
    (hin : ∀ t : Profile B S, 0 ≤ ∫ x, h (updateBuyer t i x) ∂m.buyerLaw i) :
    0 ≤ ∫ t, h t ∂typeMeasure m := by
  haveI : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  haveI : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  unfold typeMeasure buyerMeasure sellerMeasure at *
  rw [integral_prod_symm h hh]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hh.prod_left_ae] with c hc
  rw [integral_update m.buyerLaw i (fun v => h (v, c)) hc]
  exact integral_nonneg fun v => hin (v, c)
theorem seller_split (m : Market B S) (hm : m.IsValid) (j : S) (h : Profile B S → ℝ)
    (hh : Integrable h (typeMeasure m))
    (hin : ∀ t : Profile B S, 0 ≤ ∫ x, h (updateSeller t j x) ∂m.sellerLaw j) :
    0 ≤ ∫ t, h t ∂typeMeasure m := by
  haveI : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  haveI : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  unfold typeMeasure buyerMeasure sellerMeasure at *
  rw [integral_prod h hh]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hh.prod_right_ae] with v hv
  rw [integral_update m.sellerLaw j (fun c => h (v, c)) hv]
  exact integral_nonneg fun c => hin (v, c)
theorem toReal_between {a : EReal} {c v : ℝ} (h1 : (c : EReal) ≤ a) (h2 : a ≤ (v : EReal)) :
    c ≤ a.toReal ∧ a.toReal ≤ v := by
  induction a using EReal.rec with
  | bot => simp at h1
  | coe x => simp_all [EReal.coe_le_coe_iff]
  | top => simp at h2
theorem coinAverage_const (a : ℝ) : coinAverage (fun _ : Bool => a) = a := by
  unfold coinAverage; ring
theorem buyerPay_of (alloc : Profile B S → Finset (B × S)) (t : Profile B S) (i : B)
    (h : buyerMatched (alloc t) i) : (thresholdMechanism alloc).buyerPay t i =
      sInf {x : ℝ | 0 ≤ x ∧ buyerMatched (alloc (updateBuyer t i x)) i} := by
  simp [thresholdMechanism, h]
theorem buyerPay_not (alloc : Profile B S → Finset (B × S)) (t : Profile B S) (i : B)
    (h : ¬ buyerMatched (alloc t) i) : (thresholdMechanism alloc).buyerPay t i = 0 := by
  simp [thresholdMechanism, h]
theorem sellerPay_of (alloc : Profile B S → Finset (B × S)) (t : Profile B S) (j : S)
    (h : sellerMatched (alloc t) j) : (thresholdMechanism alloc).sellerPay t j =
      sSup {x : ℝ | 0 ≤ x ∧ sellerMatched (alloc (updateSeller t j x)) j} := by
  simp [thresholdMechanism, h]
theorem sellerPay_not (alloc : Profile B S → Finset (B × S)) (t : Profile B S) (j : S)
    (h : ¬ sellerMatched (alloc t) j) : (thresholdMechanism alloc).sellerPay t j = 0 := by
  simp [thresholdMechanism, h]
theorem updateBuyer_idem (t : Profile B S) (i : B) (x y : ℝ) :
    updateBuyer (updateBuyer t i x) i y = updateBuyer t i y := by
  simp [updateBuyer]
theorem updateSeller_idem (t : Profile B S) (j : S) (x y : ℝ) :
    updateSeller (updateSeller t j x) j y = updateSeller t j y := by
  simp [updateSeller]
theorem updateBuyer_self (t : Profile B S) (i : B) : updateBuyer t i (t.1 i) = t := by
  simp [updateBuyer]
theorem updateSeller_self (t : Profile B S) (j : S) : updateSeller t j (t.2 j) = t := by
  simp [updateSeller]
theorem sum_sellers (m : Market B S) (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family)
    (f : S → ℝ) (hf : ∀ j, ¬ sellerMatched M j → f j = 0) : ∑ j, f j = ∑ e ∈ M, f e.2 := by
  have hinj : Set.InjOn Prod.snd (M : Set (B × S)) := fun e he e' he' h =>
    (Comb.family_unique m hm hM).2 e he e' he' h
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j ?_
  rintro ⟨e, he, rfl⟩
  exact hj (Finset.mem_image_of_mem _ he)
theorem sum_buyers (m : Market B S) (hm : m.IsValid) {M : Finset (B × S)} (hM : M ∈ m.family)
    (f : B → ℝ) (hf : ∀ i, ¬ buyerMatched M i → f i = 0) : ∑ i, f i = ∑ e ∈ M, f e.1 := by
  have hinj : Set.InjOn Prod.fst (M : Set (B × S)) := fun e he e' he' h =>
    (Comb.family_unique m hm hM).1 e he e' he' h
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
  rintro ⟨e, he, rfl⟩
  exact hi (Finset.mem_image_of_mem _ he)
open Classical in
noncomputable def gV (m : Market B S) (rank : Finset (B × S) → ℕ) (i : B) (t : Profile B S) : ℝ :=
  if buyerMatched ((gsom m rank).alloc t) i then (virtualValue (m.buyerLaw i) (t.1 i)).toReal else 0
open Classical in
noncomputable def gC (m : Market B S) (rank : Finset (B × S) → ℕ) (j : S) (t : Profile B S) : ℝ :=
  if sellerMatched ((gbom m rank).alloc t) j then (virtualCost (m.sellerLaw j) (t.2 j)).toReal else 0
theorem integrable_gV (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (i : B) : Integrable (gV m rank i) (typeMeasure m) := by
  classical
  have hmeas : Measurable (gV m rank i) := by
    have := Meas.measurable_of_alloc (gsom m rank).alloc (Meas.measurableSet_gsom m rank hm hrank)
      (fun M t => if buyerMatched M i then (virtualValue (m.buyerLaw i) (t.1 i)).toReal else 0)
      (fun M => by
        by_cases h : buyerMatched M i
        · simp only [h, if_true]
          exact (VV.measurable_virtualValue _).ereal_toReal.comp
            ((measurable_pi_apply i).comp measurable_fst)
        · simp only [h, if_false]; exact measurable_const)
    convert this using 1
    funext t; unfold gV
    by_cases h : buyerMatched ((gsom m rank).alloc t) i <;> simp [h]
  refine Integrable.mono' (g := fun t => |t.1 i| + ∑ j, |t.2 j|)
    ((Meas.integrable_buyer m hm i).abs.add
      (integrable_finset_sum _ fun j _ => (Meas.integrable_seller m hm j).abs))
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  unfold gV
  split_ifs with h
  · obtain ⟨e, he, rfl⟩ := h
    have h1 := (Comb.gsom_edge m rank hm hrank t he).2
    have h2 := VV.virtualValue_le (hm.buyerLaw_valid e.1) (t.1 e.1)
    obtain ⟨l1, l2⟩ := toReal_between h1 h2
    have h3 : |t.2 e.2| ≤ ∑ j, |t.2 j| :=
      Finset.single_le_sum (f := fun j => |t.2 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (t.2 e.2), abs_nonneg (t.1 e.1)]
    · linarith [le_abs_self (t.1 e.1), abs_nonneg (t.2 e.2)]
  · simp only [norm_zero]; positivity
theorem integrable_gC (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (j : S) : Integrable (gC m rank j) (typeMeasure m) := by
  classical
  have hmeas : Measurable (gC m rank j) := by
    have := Meas.measurable_of_alloc (gbom m rank).alloc (Meas.measurableSet_gbom m rank hm hrank)
      (fun M t => if sellerMatched M j then (virtualCost (m.sellerLaw j) (t.2 j)).toReal else 0)
      (fun M => by
        by_cases h : sellerMatched M j
        · simp only [h, if_true]
          exact (VV.measurable_virtualCost _).ereal_toReal.comp
            ((measurable_pi_apply j).comp measurable_snd)
        · simp only [h, if_false]; exact measurable_const)
    convert this using 1
    funext t; unfold gC
    by_cases h : sellerMatched ((gbom m rank).alloc t) j <;> simp [h]
  refine Integrable.mono' (g := fun t => |t.2 j| + ∑ i, |t.1 i|)
    ((Meas.integrable_seller m hm j).abs.add
      (integrable_finset_sum _ fun i _ => (Meas.integrable_buyer m hm i).abs))
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  unfold gC
  split_ifs with h
  · obtain ⟨e, he, rfl⟩ := h
    have h1 := (Comb.gbom_edge m rank hm hrank t he).2
    have h2 := VV.le_virtualCost (hm.sellerLaw_valid e.2) (t.2 e.2)
    obtain ⟨l1, l2⟩ := toReal_between h2 h1
    have h3 : |t.1 e.1| ≤ ∑ i, |t.1 i| :=
      Finset.single_le_sum (f := fun i => |t.1 i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (t.2 e.2), abs_nonneg (t.1 e.1)]
    · linarith [le_abs_self (t.1 e.1), abs_nonneg (t.2 e.2)]
  · simp only [norm_zero]; positivity
theorem gsom_buyerPay_of (m : Market B S) (rank : Finset (B × S) → ℕ) (t : Profile B S) (i : B)
    (h : buyerMatched ((gsom m rank).alloc t) i) : (gsom m rank).buyerPay t i =
      sInf {x : ℝ | 0 ≤ x ∧ buyerMatched ((gsom m rank).alloc (updateBuyer t i x)) i} :=
  buyerPay_of (gsom m rank).alloc t i h
theorem gsom_buyerPay_not (m : Market B S) (rank : Finset (B × S) → ℕ) (t : Profile B S) (i : B)
    (h : ¬ buyerMatched ((gsom m rank).alloc t) i) : (gsom m rank).buyerPay t i = 0 :=
  buyerPay_not (gsom m rank).alloc t i h
theorem gsom_sellerPay_of (m : Market B S) (rank : Finset (B × S) → ℕ) (t : Profile B S) (j : S)
    (h : sellerMatched ((gsom m rank).alloc t) j) : (gsom m rank).sellerPay t j =
      sSup {x : ℝ | 0 ≤ x ∧ sellerMatched ((gsom m rank).alloc (updateSeller t j x)) j} :=
  sellerPay_of (gsom m rank).alloc t j h
theorem gsom_sellerPay_not (m : Market B S) (rank : Finset (B × S) → ℕ) (t : Profile B S) (j : S)
    (h : ¬ sellerMatched ((gsom m rank).alloc t) j) : (gsom m rank).sellerPay t j = 0 :=
  sellerPay_not (gsom m rank).alloc t j h
theorem gbom_buyerPay_of (m : Market B S) (rank : Finset (B × S) → ℕ) (t : Profile B S) (i : B)
    (h : buyerMatched ((gbom m rank).alloc t) i) : (gbom m rank).buyerPay t i =
      sInf {x : ℝ | 0 ≤ x ∧ buyerMatched ((gbom m rank).alloc (updateBuyer t i x)) i} :=
  buyerPay_of (gbom m rank).alloc t i h
theorem gbom_buyerPay_not (m : Market B S) (rank : Finset (B × S) → ℕ) (t : Profile B S) (i : B)
    (h : ¬ buyerMatched ((gbom m rank).alloc t) i) : (gbom m rank).buyerPay t i = 0 :=
  buyerPay_not (gbom m rank).alloc t i h
theorem gbom_sellerPay_of (m : Market B S) (rank : Finset (B × S) → ℕ) (t : Profile B S) (j : S)
    (h : sellerMatched ((gbom m rank).alloc t) j) : (gbom m rank).sellerPay t j =
      sSup {x : ℝ | 0 ≤ x ∧ sellerMatched ((gbom m rank).alloc (updateSeller t j x)) j} :=
  sellerPay_of (gbom m rank).alloc t j h
theorem gbom_sellerPay_not (m : Market B S) (rank : Finset (B × S) → ℕ) (t : Profile B S) (j : S)
    (h : ¬ sellerMatched ((gbom m rank).alloc t) j) : (gbom m rank).sellerPay t j = 0 :=
  sellerPay_not (gbom m rank).alloc t j h
theorem ae_nonneg_law {F : Measure ℝ} (hF : IsTypeLaw F) : ∀ᵐ x ∂F, 0 ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this]; exact hF.2.1
theorem gsom_inner (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (i : B) (t : Profile B S) :
    0 ≤ ∫ x, ((gsom m rank).buyerPay (updateBuyer t i x) i - gV m rank i (updateBuyer t i x))
      ∂m.buyerLaw i := by
  classical
  have hF := hm.buyerLaw_valid i
  haveI := hF.1
  set A : Set ℝ := {y | 0 ≤ y ∧ buyerMatched ((gsom m rank).alloc (updateBuyer t i y)) i} with hAdef
  have hup : ∀ x ∈ A, ∀ y, x ≤ y → y ∈ A := by
    rintro x ⟨hx0, hx⟩ y hxy
    refine ⟨hx0.trans hxy, ?_⟩
    have := Comb.gsom_buyer_mono m rank hm hrank (updateBuyer t i x) i y hx
      (by simpa [updateBuyer] using VV.virtualValue_mono (m.buyerLaw i) hxy)
    rw [updateBuyer_idem] at this
    rw [this]; exact hx
  have hinv : ∀ x y, 0 ≤ x → 0 ≤ y → virtualValue (m.buyerLaw i) x = virtualValue (m.buyerLaw i) y →
      (x ∈ A ↔ y ∈ A) := by
    intro x y hx hy hxy
    have := Comb.gsom_buyer_inv m rank (updateBuyer t i x) i y (by simpa [updateBuyer] using hxy)
    rw [updateBuyer_idem] at this
    simp only [hAdef, Set.mem_setOf_eq, this, hx, hy, true_and]
  have hbot : ∀ x ∈ A, virtualValue (m.buyerLaw i) x ≠ ⊥ := by
    rintro x ⟨_, e, he, rfl⟩
    simpa [updateBuyer] using (Comb.gsom_edge m rank hm hrank _ he).1
  obtain ⟨hint, hle⟩ := VV.payment_buyer hF A (fun x hx => hx.1) hup hinv hbot
  have hAm : MeasurableSet A := by
    refine Set.OrdConnected.measurableSet ⟨fun x hx z _ y hy => hup x hx y hy.1⟩
  have hae : (fun x => (gsom m rank).buyerPay (updateBuyer t i x) i - gV m rank i (updateBuyer t i x))
      =ᵐ[m.buyerLaw i] fun x => A.indicator (fun _ => sInf A) x -
        A.indicator (fun v => (virtualValue (m.buyerLaw i) v).toReal) x := by
    filter_upwards [ae_nonneg_law hF] with x hx
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA]
      have hmt : buyerMatched ((gsom m rank).alloc (updateBuyer t i x)) i := hxA.2
      rw [gsom_buyerPay_of _ _ _ _ hmt]
      simp only [updateBuyer_idem]
      unfold gV
      rw [if_pos hmt, show (updateBuyer t i x).1 i = x by simp [updateBuyer]]
    · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxA]
      have hmt : ¬ buyerMatched ((gsom m rank).alloc (updateBuyer t i x)) i := fun h => hxA ⟨hx, h⟩
      rw [gsom_buyerPay_not _ _ _ _ hmt]
      unfold gV
      rw [if_neg hmt]
  rw [integral_congr_ae hae, integral_sub ((integrable_const _).indicator hAm) hint,
    integral_indicator_const _ hAm, smul_eq_mul]
  linarith
theorem gbom_inner (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (j : S) (t : Profile B S) :
    0 ≤ ∫ x, (gC m rank j (updateSeller t j x) - (gbom m rank).sellerPay (updateSeller t j x) j)
      ∂m.sellerLaw j := by
  classical
  have hG := hm.sellerLaw_valid j
  haveI := hG.1
  set Bs : Set ℝ := {y | 0 ≤ y ∧ sellerMatched ((gbom m rank).alloc (updateSeller t j y)) j}
    with hBdef
  have hdown : ∀ x ∈ Bs, ∀ y, 0 ≤ y → y ≤ x → y ∈ Bs := by
    rintro x ⟨_, hx⟩ y hy0 hyx
    refine ⟨hy0, ?_⟩
    have := Comb.gbom_seller_mono m rank hm hrank (updateSeller t j x) j y hx
      (by simpa [updateSeller] using VV.virtualCost_mono (m.sellerLaw j) hyx)
    rw [updateSeller_idem] at this
    rw [this]; exact hx
  have hinv : ∀ x y, 0 ≤ x → 0 ≤ y → virtualCost (m.sellerLaw j) x = virtualCost (m.sellerLaw j) y →
      (x ∈ Bs ↔ y ∈ Bs) := by
    intro x y hx hy hxy
    have := Comb.gbom_seller_inv m rank (updateSeller t j x) j y (by simpa [updateSeller] using hxy.symm)
    rw [updateSeller_idem] at this
    simp only [hBdef, Set.mem_setOf_eq, this, hx, hy, true_and]
  have htop : ∀ x ∈ Bs, virtualCost (m.sellerLaw j) x ≠ ⊤ := by
    rintro x ⟨_, e, he, rfl⟩
    simpa [updateSeller] using (Comb.gbom_edge m rank hm hrank _ he).1
  have hbdd : BddAbove Bs := by
    refine ⟨∑ i, |t.1 i|, ?_⟩
    rintro x ⟨_, e, he, rfl⟩
    have h1 := (Comb.gbom_edge m rank hm hrank _ he).2
    have h2 := VV.le_virtualCost (hm.sellerLaw_valid e.2)
      ((updateSeller t e.2 x).2 e.2)
    have h3 : x ≤ (updateSeller t e.2 x).1 e.1 := by
      have := h2.trans h1
      simpa [updateSeller, EReal.coe_le_coe_iff] using this
    have h4 : |t.1 e.1| ≤ ∑ i, |t.1 i| :=
      Finset.single_le_sum (f := fun i => |t.1 i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
    simp only [updateSeller] at h3
    linarith [le_abs_self (t.1 e.1)]
  obtain ⟨hint, hle⟩ := VV.payment_seller hG Bs (fun x hx => hx.1) hdown hinv htop hbdd
  have hBm : MeasurableSet Bs := by
    refine Set.OrdConnected.measurableSet ⟨fun x hx z hz y hy => hdown z hz y (hx.1.trans hy.1) hy.2⟩
  have hae : (fun x => gC m rank j (updateSeller t j x) - (gbom m rank).sellerPay (updateSeller t j x) j)
      =ᵐ[m.sellerLaw j] fun x => Bs.indicator (fun c => (virtualCost (m.sellerLaw j) c).toReal) x -
        Bs.indicator (fun _ => sSup Bs) x := by
    filter_upwards [ae_nonneg_law hG] with x hx
    by_cases hxB : x ∈ Bs
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      have hmt : sellerMatched ((gbom m rank).alloc (updateSeller t j x)) j := hxB.2
      rw [gbom_sellerPay_of _ _ _ _ hmt]
      simp only [updateSeller_idem]
      unfold gC
      rw [if_pos hmt, show (updateSeller t j x).2 j = x by simp [updateSeller]]
    · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]
      have hmt : ¬ sellerMatched ((gbom m rank).alloc (updateSeller t j x)) j := fun h => hxB ⟨hx, h⟩
      rw [gbom_sellerPay_not _ _ _ _ hmt]
      unfold gC
      rw [if_neg hmt]
  rw [integral_congr_ae hae, integral_sub hint ((integrable_const _).indicator hBm),
    integral_indicator_const _ hBm, smul_eq_mul]
  linarith
theorem gsom_pointwise (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (ht : IsNonnegProfile t) :
    ∑ j, (gsom m rank).sellerPay t j ≤ ∑ i, gV m rank i t := by
  classical
  have hM : (gsom m rank).alloc t ∈ m.family := (Comb.tbm_spec m rank hm hrank _).1
  rw [sum_sellers m hm hM (fun j => (gsom m rank).sellerPay t j)
      (fun j hj => gsom_sellerPay_not m rank t j hj),
    sum_buyers m hm hM (fun i => gV m rank i t) (fun i hi => by unfold gV; rw [if_neg hi])]
  refine Finset.sum_le_sum fun e he => ?_
  have hmB : buyerMatched ((gsom m rank).alloc t) e.1 := ⟨e, he, rfl⟩
  have hmS : sellerMatched ((gsom m rank).alloc t) e.2 := ⟨e, he, rfl⟩
  unfold gV
  rw [if_pos hmB, gsom_sellerPay_of m rank t e.2 hmS]
  refine csSup_le ⟨t.2 e.2, ht.2 _, by rw [updateSeller_self]; exact hmS⟩ ?_
  rintro x ⟨hx0, hx⟩
  have heq : (gsom m rank).alloc (updateSeller t e.2 x) = (gsom m rank).alloc t := by
    rcases le_total x (t.2 e.2) with h | h
    · exact Comb.gsom_seller_mono m rank hm hrank t e.2 x hmS h
    · have := Comb.gsom_seller_mono m rank hm hrank (updateSeller t e.2 x) e.2 (t.2 e.2) hx
        (by simpa [updateSeller] using h)
      rw [updateSeller_idem, updateSeller_self] at this
      exact this.symm
  have he' : e ∈ (gsom m rank).alloc (updateSeller t e.2 x) := heq ▸ he
  have h1 := (Comb.gsom_edge m rank hm hrank _ he').2
  simp only [updateSeller, Function.update_self] at h1
  exact (toReal_between h1 (VV.virtualValue_le (hm.buyerLaw_valid e.1) (t.1 e.1))).1
theorem gbom_pointwise (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (ht : IsNonnegProfile t) :
    ∑ j, gC m rank j t ≤ ∑ i, (gbom m rank).buyerPay t i := by
  classical
  have hM : (gbom m rank).alloc t ∈ m.family := (Comb.tbm_spec m rank hm hrank _).1
  rw [sum_sellers m hm hM (fun j => gC m rank j t) (fun j hj => by unfold gC; rw [if_neg hj]),
    sum_buyers m hm hM (fun i => (gbom m rank).buyerPay t i)
      (fun i hi => gbom_buyerPay_not m rank t i hi)]
  refine Finset.sum_le_sum fun e he => ?_
  have hmB : buyerMatched ((gbom m rank).alloc t) e.1 := ⟨e, he, rfl⟩
  have hmS : sellerMatched ((gbom m rank).alloc t) e.2 := ⟨e, he, rfl⟩
  unfold gC
  rw [if_pos hmS, gbom_buyerPay_of m rank t e.1 hmB]
  refine le_csInf ⟨t.1 e.1, ht.1 _, by rw [updateBuyer_self]; exact hmB⟩ ?_
  rintro y ⟨hy0, hy⟩
  have heq : (gbom m rank).alloc (updateBuyer t e.1 y) = (gbom m rank).alloc t := by
    rcases le_total (t.1 e.1) y with h | h
    · exact Comb.gbom_buyer_mono m rank hm hrank t e.1 y hmB h
    · have := Comb.gbom_buyer_mono m rank hm hrank (updateBuyer t e.1 y) e.1 (t.1 e.1) hy
        (by simpa [updateBuyer] using h)
      rw [updateBuyer_idem, updateBuyer_self] at this
      exact this.symm
  have he' : e ∈ (gbom m rank).alloc (updateBuyer t e.1 y) := heq ▸ he
  have h1 := (Comb.gbom_edge m rank hm hrank _ he').2
  simp only [updateBuyer, Function.update_self] at h1
  exact (toReal_between (VV.le_virtualCost (hm.sellerLaw_valid e.2) (t.2 e.2)) h1).2
theorem gsom_ineq (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) :
    ∫ t, ∑ j, (gsom m rank).sellerPay t j ∂typeMeasure m ≤
      ∫ t, ∑ i, (gsom m rank).buyerPay t i ∂typeMeasure m := by
  have hS : Integrable (fun t => ∑ j, (gsom m rank).sellerPay t j) (typeMeasure m) :=
    integrable_finset_sum _ fun j _ => Meas.integrable_gsom_sellerPay m rank hm hrank j
  have hG : Integrable (fun t => ∑ i, gV m rank i t) (typeMeasure m) :=
    integrable_finset_sum _ fun i _ => integrable_gV m hm rank hrank i
  calc ∫ t, ∑ j, (gsom m rank).sellerPay t j ∂typeMeasure m
      ≤ ∫ t, ∑ i, gV m rank i t ∂typeMeasure m := by
        refine integral_mono_ae hS hG ?_
        filter_upwards [Meas.ae_nonneg m hm] with t ht using gsom_pointwise m hm rank hrank t ht
    _ = ∑ i, ∫ t, gV m rank i t ∂typeMeasure m :=
        integral_finset_sum _ fun i _ => integrable_gV m hm rank hrank i
    _ ≤ ∑ i, ∫ t, (gsom m rank).buyerPay t i ∂typeMeasure m := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hb := Meas.integrable_gsom_buyerPay m rank hm hrank i
        have hg := integrable_gV m hm rank hrank i
        have h := buyer_split m hm i (fun t => (gsom m rank).buyerPay t i - gV m rank i t)
          (hb.sub hg) (gsom_inner m hm rank hrank i)
        rw [integral_sub hb hg] at h
        linarith
    _ = ∫ t, ∑ i, (gsom m rank).buyerPay t i ∂typeMeasure m :=
        (integral_finset_sum _ fun i _ => Meas.integrable_gsom_buyerPay m rank hm hrank i).symm
theorem gbom_ineq (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) :
    ∫ t, ∑ j, (gbom m rank).sellerPay t j ∂typeMeasure m ≤
      ∫ t, ∑ i, (gbom m rank).buyerPay t i ∂typeMeasure m := by
  have hB : Integrable (fun t => ∑ i, (gbom m rank).buyerPay t i) (typeMeasure m) :=
    integrable_finset_sum _ fun i _ => Meas.integrable_gbom_buyerPay m rank hm hrank i
  have hG : Integrable (fun t => ∑ j, gC m rank j t) (typeMeasure m) :=
    integrable_finset_sum _ fun j _ => integrable_gC m hm rank hrank j
  calc ∫ t, ∑ j, (gbom m rank).sellerPay t j ∂typeMeasure m
      = ∑ j, ∫ t, (gbom m rank).sellerPay t j ∂typeMeasure m :=
        integral_finset_sum _ fun j _ => Meas.integrable_gbom_sellerPay m rank hm hrank j
    _ ≤ ∑ j, ∫ t, gC m rank j t ∂typeMeasure m := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hs := Meas.integrable_gbom_sellerPay m rank hm hrank j
        have hg := integrable_gC m hm rank hrank j
        have h := seller_split m hm j (fun t => gC m rank j t - (gbom m rank).sellerPay t j)
          (hg.sub hs) (gbom_inner m hm rank hrank j)
        rw [integral_sub hg hs] at h
        linarith
    _ = ∫ t, ∑ j, gC m rank j t ∂typeMeasure m :=
        (integral_finset_sum _ fun j _ => integrable_gC m hm rank hrank j).symm
    _ ≤ ∫ t, ∑ i, (gbom m rank).buyerPay t i ∂typeMeasure m := by
        refine integral_mono_ae hG hB ?_
        filter_upwards [Meas.ae_nonneg m hm] with t ht using gbom_pointwise m hm rank hrank t ht
end MatchingGFT.TightE.WBB.AuxW
namespace MatchingGFT.TightE.WBB
variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
theorem gsom_wbb (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) : IsExAnteWBB m (fun _ : Bool => gsom m rank) := by
  simp only [IsExAnteWBB, AuxW.coinAverage_const]
  exact ⟨integrable_finset_sum _ fun i _ => Meas.integrable_gsom_buyerPay m rank hm hrank i,
    integrable_finset_sum _ fun j _ => Meas.integrable_gsom_sellerPay m rank hm hrank j,
    AuxW.gsom_ineq m hm rank hrank⟩
theorem gbom_wbb (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) : IsExAnteWBB m (fun _ : Bool => gbom m rank) := by
  simp only [IsExAnteWBB, AuxW.coinAverage_const]
  exact ⟨integrable_finset_sum _ fun i _ => Meas.integrable_gbom_buyerPay m rank hm hrank i,
    integrable_finset_sum _ fun j _ => Meas.integrable_gbom_sellerPay m rank hm hrank j,
    AuxW.gbom_ineq m hm rank hrank⟩
theorem gro_wbb (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) : IsExAnteWBB m (gro m rank) := by
  have hb1 : Integrable (fun t => ∑ i, (gsom m rank).buyerPay t i) (typeMeasure m) :=
    integrable_finset_sum _ fun i _ => Meas.integrable_gsom_buyerPay m rank hm hrank i
  have hs1 : Integrable (fun t => ∑ j, (gsom m rank).sellerPay t j) (typeMeasure m) :=
    integrable_finset_sum _ fun j _ => Meas.integrable_gsom_sellerPay m rank hm hrank j
  have hb2 : Integrable (fun t => ∑ i, (gbom m rank).buyerPay t i) (typeMeasure m) :=
    integrable_finset_sum _ fun i _ => Meas.integrable_gbom_buyerPay m rank hm hrank i
  have hs2 : Integrable (fun t => ∑ j, (gbom m rank).sellerPay t j) (typeMeasure m) :=
    integrable_finset_sum _ fun j _ => Meas.integrable_gbom_sellerPay m rank hm hrank j
  have eB : (fun t => coinAverage fun b => ∑ i, (gro m rank b).buyerPay t i) =
      fun t => (1 / 2 : ℝ) * ∑ i, (gsom m rank).buyerPay t i +
        (1 / 2 : ℝ) * ∑ i, (gbom m rank).buyerPay t i := by
    funext t; simp [coinAverage, gro]
  have eS : (fun t => coinAverage fun b => ∑ j, (gro m rank b).sellerPay t j) =
      fun t => (1 / 2 : ℝ) * ∑ j, (gsom m rank).sellerPay t j +
        (1 / 2 : ℝ) * ∑ j, (gbom m rank).sellerPay t j := by
    funext t; simp [coinAverage, gro]
  unfold IsExAnteWBB
  rw [eB, eS]
  refine ⟨(hb1.const_mul _).add (hb2.const_mul _), (hs1.const_mul _).add (hs2.const_mul _), ?_⟩
  rw [integral_add (hs1.const_mul _) (hs2.const_mul _), integral_add (hb1.const_mul _)
    (hb2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have h1 := AuxW.gsom_ineq m hm rank hrank
  have h2 := AuxW.gbom_ineq m hm rank hrank
  linarith
end MatchingGFT.TightE.WBB

end

section

open MeasureTheory Set
set_option linter.unusedSectionVars false
namespace MatchingGFT.TightE.Decomp
namespace AuxD
instance unif_isProb : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩
theorem update_mp {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, by simpa using h i⟩
      by_cases hk : k = i
      · subst hk; simp
      · simpa [Function.update_of_ne hk] using h k
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simpa using h2
      · simpa [Function.update_of_ne hk] using h1 k
  rw [this, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k => μ k (s k)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
theorem swap4_mp {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun x : (α × β) × (γ × δ) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have f1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have f2 := (MeasurePreserving.id μa).prod
    ((measurePreserving_prodAssoc μb μc μd).symm MeasurableEquiv.prodAssoc)
  have f3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have f4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have f5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm MeasurableEquiv.prodAssoc
  have := f5.comp (f4.comp (f3.comp (f2.comp f1)))
  convert this using 1
  funext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rfl
variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
theorem T_mp (i : B) (j : S) :
    MeasurePreserving
      (fun x : Profile B S × (ℝ × ℝ) => (Function.update x.1.1 i x.2.1, Function.update x.1.2 j x.2.2))
      ((rankMeasure B S).prod ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))))
      (rankMeasure B S) :=
  ((update_mp (fun _ : B => volume.restrict (Ioo (0 : ℝ) 1)) i).prod
    (update_mp (fun _ : S => volume.restrict (Ioo (0 : ℝ) 1)) j)).comp (swap4_mp _ _ _ _)
theorem rankProfile_update (m : Market B S) (ω : Profile B S) (i : B) (j : S) (x y : ℝ) :
    rankProfile m (Function.update ω.1 i x, Function.update ω.2 j y) =
      updateSeller (updateBuyer (rankProfile m ω) i (buyerQuantile (m.buyerLaw i) x)) j
        (sellerQuantile (m.sellerLaw j) y) := by
  ext k
  · simp only [rankProfile, updateSeller, updateBuyer]
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  · simp only [rankProfile, updateSeller, updateBuyer]
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
theorem measurable_rankProfile (m : Market B S) : Measurable (rankProfile m) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_lambda _ fun k =>
      (Bridge.measurable_buyerQuantile _).comp ((measurable_pi_apply k).comp measurable_fst)
  · exact measurable_pi_lambda _ fun k =>
      (Bridge.measurable_sellerQuantile _).comp ((measurable_pi_apply k).comp measurable_snd)
theorem measurableSet_mem_firstBest (m : Market B S) (rank : Finset (B × S) → ℕ) (hm : m.IsValid)
    (hrank : IsTieOrder m rank) (e : B × S) :
    MeasurableSet {t : Profile B S | e ∈ firstBest m rank t} := by
  have : {t : Profile B S | e ∈ firstBest m rank t} =
      ⋃ M : Finset (B × S), ⋃ (_ : e ∈ M), {t | firstBest m rank t = M} := by
    ext t; simp
  rw [this]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun _ =>
    Meas.measurableSet_firstBest m rank hm hrank M
end AuxD
open AuxD
variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
variable (m : Market B S) (rank : Finset (B × S) → ℕ)
instance rankMeasure_isProb : IsProbabilityMeasure (rankMeasure B S) := by
  unfold rankMeasure; infer_instance
theorem typeMeasure_eq_map (hm : m.IsValid) :
    typeMeasure m = (rankMeasure B S).map (rankProfile m) := by
  have : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hm.buyerLaw_valid i).1
  have : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hm.sellerLaw_valid j).1
  have hB : (Measure.pi fun _ : B => volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun x k => buyerQuantile (m.buyerLaw k) (x k)) = Measure.pi m.buyerLaw := by
    have : ∀ k, SigmaFinite ((volume.restrict (Ioo (0 : ℝ) 1)).map
        (buyerQuantile (m.buyerLaw k))) :=
      fun k => by rw [Bridge.map_buyerQuantile]; infer_instance
    rw [Measure.pi_map_pi (f := fun k => buyerQuantile (m.buyerLaw k))
      (fun k => (Bridge.measurable_buyerQuantile _).aemeasurable)]
    congr 1; funext k; exact Bridge.map_buyerQuantile _
  have hS : (Measure.pi fun _ : S => volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun x k => sellerQuantile (m.sellerLaw k) (x k)) = Measure.pi m.sellerLaw := by
    have : ∀ k, SigmaFinite ((volume.restrict (Ioo (0 : ℝ) 1)).map
        (sellerQuantile (m.sellerLaw k))) :=
      fun k => by rw [Bridge.map_sellerQuantile]; infer_instance
    rw [Measure.pi_map_pi (f := fun k => sellerQuantile (m.sellerLaw k))
      (fun k => (Bridge.measurable_sellerQuantile _).aemeasurable)]
    congr 1; funext k; exact Bridge.map_sellerQuantile _
  unfold typeMeasure buyerMeasure sellerMeasure rankMeasure
  have hf : Measurable (fun x : B → ℝ => fun k => buyerQuantile (m.buyerLaw k) (x k)) :=
    measurable_pi_lambda _ fun k =>
      (Bridge.measurable_buyerQuantile _).comp (measurable_pi_apply k)
  have hg : Measurable (fun x : S → ℝ => fun k => sellerQuantile (m.sellerLaw k) (x k)) :=
    measurable_pi_lambda _ fun k =>
      (Bridge.measurable_sellerQuantile _).comp (measurable_pi_apply k)
  rw [← hB, ← hS, Measure.map_prod_map _ _ hf hg]
  rfl
theorem region_integral (hm : m.IsValid) (hrank : IsTieOrder m rank) (e : B × S) (he : e ∈ m.edges)
    (h : ℝ → ℝ → ℝ) (hmeas : Measurable (Function.uncurry h))
    (hbound : ∀ v c, |h v c| ≤ |v| + |c|) :
    Integrable (fun ω => ∫ p in edgeRegion m rank e ω,
      h (buyerQuantile (m.buyerLaw e.1) p.1) (sellerQuantile (m.sellerLaw e.2) p.2))
      (rankMeasure B S) ∧
    ∫ ω, (∫ p in edgeRegion m rank e ω,
      h (buyerQuantile (m.buyerLaw e.1) p.1) (sellerQuantile (m.sellerLaw e.2) p.2))
      ∂rankMeasure B S =
    ∫ t, (if e ∈ firstBest m rank t then h (t.1 e.1) (t.2 e.2) else 0) ∂typeMeasure m := by
  let H : ℝ × ℝ → ℝ := fun p =>
    h (buyerQuantile (m.buyerLaw e.1) p.1) (sellerQuantile (m.sellerLaw e.2) p.2)
  let E : Set (Profile B S) := {ω | e ∈ firstBest m rank (rankProfile m ω)}
  have hE : MeasurableSet E :=
    (measurable_rankProfile m) (measurableSet_mem_firstBest m rank hm hrank e)
  let G : Set (Profile B S) := {ω | ω.1 e.1 ∈ Ioo (0 : ℝ) 1 ∧ ω.2 e.2 ∈ Ioo (0 : ℝ) 1} ∩ E
  have hG : MeasurableSet G := by
    refine MeasurableSet.inter ?_ hE
    exact (measurableSet_Ioo.preimage ((measurable_pi_apply e.1).comp measurable_fst)).inter
      (measurableSet_Ioo.preimage ((measurable_pi_apply e.2).comp measurable_snd))
  let f : Profile B S → ℝ := fun ω => H (ω.1 e.1, ω.2 e.2)
  have hf : Measurable f := hmeas.comp
    (((Bridge.measurable_buyerQuantile _).comp ((measurable_pi_apply e.1).comp measurable_fst)).prodMk
      ((Bridge.measurable_sellerQuantile _).comp ((measurable_pi_apply e.2).comp measurable_snd)))
  let g : Profile B S → ℝ := G.indicator f
  have hgm : Measurable g := hf.indicator hG
  let T := fun x : Profile B S × (ℝ × ℝ) =>
    (Function.update x.1.1 e.1 x.2.1, Function.update x.1.2 e.2 x.2.2)
  have hT : MeasurePreserving T _ _ := T_mp (B := B) (S := S) e.1 e.2
  have h1 : ∀ ω p, g (T (ω, p)) = (edgeRegion m rank e ω).indicator H p := by
    intro ω p
    simp only [g, G, E, T, f, H, Set.indicator, edgeRegion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Function.update_self, rankProfile_update, Set.mem_prod]
  have hD : ∀ ω, MeasurableSet (edgeRegion m rank e ω) := by
    intro ω
    have : edgeRegion m rank e ω = (Ioo 0 1 ×ˢ Ioo 0 1) ∩ (fun p => T (ω, p)) ⁻¹' E := by
      ext p; simp [edgeRegion, E, T, rankProfile_update]
    rw [this]
    exact (measurableSet_Ioo.prod measurableSet_Ioo).inter
      ((hT.measurable.comp measurable_prodMk_left) hE)
  have h2 : ∀ ω, ∫ p in edgeRegion m rank e ω, H p =
      ∫ p, g (T (ω, p)) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    intro ω
    simp only [h1]
    rw [integral_indicator (hD ω)]
    congr 1
    rw [Measure.prod_restrict, Measure.restrict_restrict' (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_eq_left.2 (fun p hp => hp.1)]
    rfl
  have hbd : Integrable (fun ω : Profile B S =>
      |buyerQuantile (m.buyerLaw e.1) (ω.1 e.1)| + |sellerQuantile (m.sellerLaw e.2) (ω.2 e.2)|)
      (rankMeasure B S) := by
    have i1 := Meas.integrable_buyer m hm e.1
    have i2 := Meas.integrable_seller m hm e.2
    rw [typeMeasure_eq_map m hm] at i1 i2
    have j1 := (integrable_map_measure
      ((measurable_pi_apply e.1).comp measurable_fst).aestronglyMeasurable
      (measurable_rankProfile m).aemeasurable).1 i1
    have j2 := (integrable_map_measure
      ((measurable_pi_apply e.2).comp measurable_snd).aestronglyMeasurable
      (measurable_rankProfile m).aemeasurable).1 i2
    exact j1.abs.add j2.abs
  have hfint : Integrable f (rankMeasure B S) :=
    Integrable.mono' hbd hf.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, f, H] using hbound _ _)
  have hgint : Integrable g (rankMeasure B S) := hfint.indicator hG
  have hgT : Integrable (g ∘ T) _ := (hT.integrable_comp hgm.aestronglyMeasurable).2 hgint
  have hfun : (fun ω => ∫ p in edgeRegion m rank e ω, H p) =
      fun ω => ∫ p, (g ∘ T) (ω, p)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    funext h2
  have hmapI := integral_map (μ := (rankMeasure B S).prod
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))))
    hT.measurable.aemeasurable hgm.aestronglyMeasurable
  rw [hT.map_eq] at hmapI
  refine ⟨?_, ?_⟩
  · show Integrable (fun ω => ∫ p in edgeRegion m rank e ω, H p) _
    rw [hfun]; exact hgT.integral_prod_left
  · show ∫ ω, (∫ p in edgeRegion m rank e ω, H p) ∂_ = _
    rw [hfun, ← integral_prod _ hgT]
    simp only [Function.comp]
    rw [← hmapI]
    have hh : Measurable fun t : Profile B S => h (t.1 e.1) (t.2 e.2) :=
      Measurable.comp (g := Function.uncurry h) (f := fun t : Profile B S => (t.1 e.1, t.2 e.2))
        hmeas (((measurable_pi_apply e.1).comp measurable_fst).prodMk
          ((measurable_pi_apply e.2).comp measurable_snd))
    have hFm : Measurable fun t : Profile B S =>
        (if e ∈ firstBest m rank t then h (t.1 e.1) (t.2 e.2) else 0) :=
      Measurable.ite (measurableSet_mem_firstBest m rank hm hrank e) hh measurable_const
    rw [typeMeasure_eq_map m hm, integral_map (measurable_rankProfile m).aemeasurable
      hFm.aestronglyMeasurable]
    have hi : ∀ᵐ ω ∂(rankMeasure B S), ω.1 e.1 ∈ Ioo (0 : ℝ) 1 :=
      ((measurePreserving_eval (fun _ : B => volume.restrict (Ioo (0 : ℝ) 1)) e.1).comp
        measurePreserving_fst).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
    have hj : ∀ᵐ ω ∂(rankMeasure B S), ω.2 e.2 ∈ Ioo (0 : ℝ) 1 :=
      ((measurePreserving_eval (fun _ : S => volume.restrict (Ioo (0 : ℝ) 1)) e.2).comp
        measurePreserving_snd).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
    refine integral_congr_ae ?_
    filter_upwards [hi, hj] with ω hωi hωj
    obtain ⟨a1, a2⟩ := hωi
    obtain ⟨b1, b2⟩ := hωj
    simp only [g, G, E, f, H, Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo,
      a1, a2, b1, b2, rankProfile, and_self, true_and]
    split_ifs with hc <;> simp [hc]
theorem measurableSet_edgeRegion (hm : m.IsValid) (hrank : IsTieOrder m rank) (e : B × S)
    (ω : Profile B S) : MeasurableSet (edgeRegion m rank e ω) := by
  have hE : MeasurableSet {ω : Profile B S | e ∈ firstBest m rank (rankProfile m ω)} :=
    (measurable_rankProfile m) (measurableSet_mem_firstBest m rank hm hrank e)
  have hT : Measurable fun p : ℝ × ℝ => (Function.update ω.1 e.1 p.1, Function.update ω.2 e.2 p.2) :=
    (T_mp (B := B) (S := S) e.1 e.2).measurable.comp measurable_prodMk_left
  have : edgeRegion m rank e ω = (Ioo 0 1 ×ˢ Ioo 0 1) ∩
      (fun p : ℝ × ℝ => (Function.update ω.1 e.1 p.1, Function.update ω.2 e.2 p.2)) ⁻¹'
        {ω : Profile B S | e ∈ firstBest m rank (rankProfile m ω)} := by
    ext p; simp [edgeRegion, rankProfile_update]
  rw [this]
  exact (measurableSet_Ioo.prod measurableSet_Ioo).inter (hT hE)
theorem prop_3_2 (hm : m.IsValid) (hrank : IsTieOrder m rank) :
    (∀ e ∈ m.edges, ∀ ω : Profile B S, (∀ i, ω.1 i ∈ Ioo (0 : ℝ) 1) → (∀ j, ω.2 j ∈ Ioo (0 : ℝ) 1) →
      IsRankDownSet (edgeRegion m rank e ω) ∧
      ∀ᵐ p ∂(volume.restrict (edgeRegion m rank e ω)),
        sellerQuantile (m.sellerLaw e.2) p.2 ≤ buyerQuantile (m.buyerLaw e.1) p.1) ∧
    firstBestValue m rank =
      ∑ e ∈ m.edges, ∫ ω, (∫ p in edgeRegion m rank e ω,
        (buyerQuantile (m.buyerLaw e.1) p.1 - sellerQuantile (m.sellerLaw e.2) p.2)) ∂rankMeasure B S := by
  refine ⟨fun e he ω _ _ => ?_, ?_⟩
  · have hD := measurableSet_edgeRegion m rank hm hrank e ω
    refine ⟨⟨hD, fun p hp => hp.1, ?_⟩, ?_⟩
    · intro ρ σ ρ' σ' hmem hρ' hρρ' hσ' hσσ'
      obtain ⟨⟨hρ, hσ⟩, hfb⟩ := hmem
      have hρ'1 : ρ' ∈ Ioo (0 : ℝ) 1 := ⟨hρ', lt_of_le_of_lt hρρ' hρ.2⟩
      have hσ'1 : σ' ∈ Ioo (0 : ℝ) 1 := ⟨hσ', lt_of_le_of_lt hσσ' hσ.2⟩
      refine ⟨⟨hρ'1, hσ'1⟩, ?_⟩
      have hQB : buyerQuantile (m.buyerLaw e.1) ρ ≤ buyerQuantile (m.buyerLaw e.1) ρ' :=
        (Bridge.buyerQuantile_std (hm.buyerLaw_valid e.1)).anti hρ'1 hρ hρρ'
      have hQS : sellerQuantile (m.sellerLaw e.2) σ' ≤ sellerQuantile (m.sellerLaw e.2) σ := by
        have := (Bridge.sellerQuantile_std (hm.sellerLaw_valid e.2)).anti hσ'1 hσ hσσ'
        simp only at this
        linarith
      set t0 := rankProfile m ω
      set tA := updateSeller (updateBuyer t0 e.1 (buyerQuantile (m.buyerLaw e.1) ρ)) e.2
        (sellerQuantile (m.sellerLaw e.2) σ) with htA
      have hfbA : e ∈ firstBest m rank tA := hfb
      have eqB : updateSeller (updateBuyer t0 e.1 (buyerQuantile (m.buyerLaw e.1) ρ)) e.2
          (sellerQuantile (m.sellerLaw e.2) σ') =
          updateSeller tA e.2 (sellerQuantile (m.sellerLaw e.2) σ') := by
        simp [htA, updateSeller, updateBuyer]
      have sB := Comb.firstBest_seller_mono m rank hm hrank tA e.2
        (sellerQuantile (m.sellerLaw e.2) σ') ⟨e, hfbA, rfl⟩ (by simpa [htA, updateSeller] using hQS)
      have hfbB : e ∈ firstBest m rank (updateSeller tA e.2 (sellerQuantile (m.sellerLaw e.2) σ')) := by
        rw [sB]; exact hfbA
      set tB := updateSeller tA e.2 (sellerQuantile (m.sellerLaw e.2) σ') with htB
      have eqC : updateSeller (updateBuyer t0 e.1 (buyerQuantile (m.buyerLaw e.1) ρ')) e.2
          (sellerQuantile (m.sellerLaw e.2) σ') =
          updateBuyer tB e.1 (buyerQuantile (m.buyerLaw e.1) ρ') := by
        simp [htB, htA, updateSeller, updateBuyer]
      have sC := Comb.firstBest_buyer_mono m rank hm hrank tB e.1
        (buyerQuantile (m.buyerLaw e.1) ρ') ⟨e, hfbB, rfl⟩
        (by simpa [htB, htA, updateSeller, updateBuyer] using hQB)
      show e ∈ firstBest m rank (updateSeller (updateBuyer t0 e.1
        (buyerQuantile (m.buyerLaw e.1) ρ')) e.2 (sellerQuantile (m.sellerLaw e.2) σ'))
      rw [eqC, sC]; exact hfbB
    · refine (ae_restrict_iff' hD).2 (ae_of_all _ fun p hp => ?_)
      have := Comb.firstBest_edge m rank hm hrank _ hp.2
      simpa [updateSeller, updateBuyer] using this
  · have hgft : ∀ t : Profile B S, gft (firstBest m rank t) t =
        ∑ e ∈ m.edges, (if e ∈ firstBest m rank t then t.1 e.1 - t.2 e.2 else 0) := by
      intro t
      have hmem : firstBest m rank t ∈ m.family := (Comb.tbm_spec m rank hm hrank _).1
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Comb.family_subset_edges m hm hmem)]
      rfl
    unfold firstBestValue
    simp_rw [hgft]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun e he => ?_
      exact ((region_integral m rank hm hrank e he (fun v c => v - c)
        (measurable_fst.sub measurable_snd) (fun v c => abs_sub _ _)).2).symm
    · intro e _
      have hF : Measurable fun t : Profile B S =>
          (if e ∈ firstBest m rank t then t.1 e.1 - t.2 e.2 else 0) :=
        Measurable.ite (measurableSet_mem_firstBest m rank hm hrank e)
          (((measurable_pi_apply e.1).comp measurable_fst).sub
            ((measurable_pi_apply e.2).comp measurable_snd)) measurable_const
      refine Integrable.mono' ((Meas.integrable_buyer m hm e.1).abs.add
        (Meas.integrable_seller m hm e.2).abs) hF.aestronglyMeasurable (ae_of_all _ fun t => ?_)
      split_ifs
      · simpa [Real.norm_eq_abs] using abs_sub (t.1 e.1) (t.2 e.2)
      · simp only [norm_zero]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
end MatchingGFT.TightE.Decomp

end

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Local
namespace AuxL
section Sec
variable {D : Set (ℝ × ℝ)}
def hsec (D : Set (ℝ × ℝ)) (σ : ℝ) : Set ℝ := {ρ | (ρ, σ) ∈ D}
def vsec (D : Set (ℝ × ℝ)) (ρ : ℝ) : Set ℝ := {σ | (ρ, σ) ∈ D}
lemma lB_nonneg (D : Set (ℝ × ℝ)) (σ : ℝ) : 0 ≤ sectionLengthBuyer D σ :=
  Real.sSup_nonneg (fun _ hx => hx.1.1.le)
lemma lS_nonneg (D : Set (ℝ × ℝ)) (ρ : ℝ) : 0 ≤ sectionLengthSeller D ρ :=
  Real.sSup_nonneg (fun _ hx => hx.1.1.le)
lemma lB_le_one (D : Set (ℝ × ℝ)) (σ : ℝ) : sectionLengthBuyer D σ ≤ 1 :=
  Real.sSup_le (fun _ hx => hx.1.2.le) zero_le_one
lemma lS_le_one (D : Set (ℝ × ℝ)) (ρ : ℝ) : sectionLengthSeller D ρ ≤ 1 :=
  Real.sSup_le (fun _ hx => hx.1.2.le) zero_le_one
lemma lB_out (hD : IsRankDownSet D) {σ : ℝ} (hσ : σ ∉ Ioo (0 : ℝ) 1) :
    sectionLengthBuyer D σ = 0 := by
  have : {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} = ∅ := by
    ext ρ; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h; exact hσ (hD.subset h).2
  unfold sectionLengthBuyer; rw [this, Real.sSup_empty]
lemma lS_out (hD : IsRankDownSet D) {ρ : ℝ} (hρ : ρ ∉ Ioo (0 : ℝ) 1) :
    sectionLengthSeller D ρ = 0 := by
  have : {σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} = ∅ := by
    ext σ; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ h; exact hρ (hD.subset h).1
  unfold sectionLengthSeller; rw [this, Real.sSup_empty]
lemma le_lB (hD : IsRankDownSet D) {ρ σ : ℝ} (h : (ρ, σ) ∈ D) : ρ ≤ sectionLengthBuyer D σ :=
  le_csSup ⟨1, fun _ hx => hx.1.2.le⟩ ⟨(hD.subset h).1, h⟩
lemma le_lS (hD : IsRankDownSet D) {ρ σ : ℝ} (h : (ρ, σ) ∈ D) : σ ≤ sectionLengthSeller D ρ :=
  le_csSup ⟨1, fun _ hx => hx.1.2.le⟩ ⟨(hD.subset h).2, h⟩
lemma mem_of_lt_lB (hD : IsRankDownSet D) {ρ σ : ℝ} (h0 : 0 < ρ) (h : ρ < sectionLengthBuyer D σ) :
    (ρ, σ) ∈ D := by
  have hne : ({ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold sectionLengthBuyer at h; rw [hc, Real.sSup_empty] at h; linarith
  obtain ⟨x, ⟨_, hx⟩, hρx⟩ := exists_lt_of_lt_csSup hne h
  have hs := (hD.subset hx)
  exact hD.down x σ ρ σ hx h0 hρx.le hs.2.1 le_rfl
lemma mem_of_lt_lS (hD : IsRankDownSet D) {ρ σ : ℝ} (h0 : 0 < σ) (h : σ < sectionLengthSeller D ρ) :
    (ρ, σ) ∈ D := by
  have hne : ({σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    unfold sectionLengthSeller at h; rw [hc, Real.sSup_empty] at h; linarith
  obtain ⟨x, ⟨_, hx⟩, hσx⟩ := exists_lt_of_lt_csSup hne h
  have hs := (hD.subset hx)
  exact hD.down ρ x ρ σ hx hs.1.1 le_rfl h0 hσx.le
lemma hsec_sub (hD : IsRankDownSet D) (σ : ℝ) :
    Ioo 0 (sectionLengthBuyer D σ) ⊆ hsec D σ ∧ hsec D σ ⊆ Ioc 0 (sectionLengthBuyer D σ) :=
  ⟨fun _ h => mem_of_lt_lB hD h.1 h.2, fun _ h => ⟨(hD.subset h).1.1, le_lB hD h⟩⟩
lemma vsec_sub (hD : IsRankDownSet D) (ρ : ℝ) :
    Ioo 0 (sectionLengthSeller D ρ) ⊆ vsec D ρ ∧ vsec D ρ ⊆ Ioc 0 (sectionLengthSeller D ρ) :=
  ⟨fun _ h => mem_of_lt_lS hD h.1 h.2, fun _ h => ⟨(hD.subset h).2.1, le_lS hD h⟩⟩
lemma hsec_ae (hD : IsRankDownSet D) (σ : ℝ) :
    hsec D σ =ᵐ[volume] Ioo 0 (sectionLengthBuyer D σ) := by
  obtain ⟨h1, h2⟩ := hsec_sub hD σ
  refine (ae_eq_of_subset_of_measure_ge h1 ?_ measurableSet_Ioo.nullMeasurableSet ?_).symm
  · calc volume (hsec D σ) ≤ volume (Ioc 0 (sectionLengthBuyer D σ)) := measure_mono h2
      _ = volume (Ioo 0 (sectionLengthBuyer D σ)) := by rw [Real.volume_Ioc, Real.volume_Ioo]
  · exact ne_top_of_le_ne_top (b := volume (Ioc 0 (sectionLengthBuyer D σ)))
      (by simp) (measure_mono h2)
lemma vsec_ae (hD : IsRankDownSet D) (ρ : ℝ) :
    vsec D ρ =ᵐ[volume] Ioo 0 (sectionLengthSeller D ρ) := by
  obtain ⟨h1, h2⟩ := vsec_sub hD ρ
  refine (ae_eq_of_subset_of_measure_ge h1 ?_ measurableSet_Ioo.nullMeasurableSet ?_).symm
  · calc volume (vsec D ρ) ≤ volume (Ioc 0 (sectionLengthSeller D ρ)) := measure_mono h2
      _ = volume (Ioo 0 (sectionLengthSeller D ρ)) := by rw [Real.volume_Ioc, Real.volume_Ioo]
  · exact ne_top_of_le_ne_top (b := volume (Ioc 0 (sectionLengthSeller D ρ)))
      (by simp) (measure_mono h2)
lemma lB_eq_vol (hD : IsRankDownSet D) (σ : ℝ) :
    sectionLengthBuyer D σ = (volume (hsec D σ)).toReal := by
  rw [measure_congr (hsec_ae hD σ), Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (lB_nonneg D σ)]
lemma lS_eq_vol (hD : IsRankDownSet D) (ρ : ℝ) :
    sectionLengthSeller D ρ = (volume (vsec D ρ)).toReal := by
  rw [measure_congr (vsec_ae hD ρ), Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (lS_nonneg D ρ)]
lemma measurable_lB (hD : IsRankDownSet D) : Measurable (sectionLengthBuyer D) := by
  have : sectionLengthBuyer D = fun σ => (volume (hsec D σ)).toReal := funext (lB_eq_vol hD)
  rw [this]
  exact (measurable_measure_prodMk_right (μ := volume) hD.measurable).ennreal_toReal
lemma measurable_lS (hD : IsRankDownSet D) : Measurable (sectionLengthSeller D) := by
  have : sectionLengthSeller D = fun ρ => (volume (vsec D ρ)).toReal := funext (lS_eq_vol hD)
  rw [this]
  exact (measurable_measure_prodMk_left (ν := volume) hD.measurable).ennreal_toReal
lemma lB_anti (hD : IsRankDownSet D) {σ σ' : ℝ} (h0 : 0 < σ) (h : σ ≤ σ') :
    sectionLengthBuyer D σ' ≤ sectionLengthBuyer D σ := by
  refine Real.sSup_le (fun x hx => ?_) (lB_nonneg D σ)
  exact le_lB hD (hD.down x σ' x σ hx.2 hx.1.1 le_rfl h0 h)
lemma lS_anti (hD : IsRankDownSet D) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ ≤ ρ') :
    sectionLengthSeller D ρ' ≤ sectionLengthSeller D ρ := by
  refine Real.sSup_le (fun x hx => ?_) (lS_nonneg D ρ)
  exact le_lS hD (hD.down ρ' x ρ x hx.2 h0 h hx.1.1 le_rfl)
end Sec
section Fub
variable {D : Set (ℝ × ℝ)}
lemma integral_D_vsec (hD : IsRankDownSet D) (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F D) :
    ∫ p in D, F p = ∫ ρ, ∫ σ in vsec D ρ, F (ρ, σ) := by
  rw [← integral_indicator hD.measurable]
  have hI : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hF.integrable_indicator hD.measurable
  rw [Measure.volume_eq_prod, integral_prod _ hI]
  congr 1; funext ρ
  have hm : MeasurableSet (vsec D ρ) := measurable_prodMk_left hD.measurable
  rw [← integral_indicator hm]
  congr 1
lemma integral_D_hsec (hD : IsRankDownSet D) (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F D) :
    ∫ p in D, F p = ∫ σ, ∫ ρ in hsec D σ, F (ρ, σ) := by
  rw [← integral_indicator hD.measurable]
  have hI : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hF.integrable_indicator hD.measurable
  rw [Measure.volume_eq_prod, integral_prod_symm _ hI]
  congr 1; funext σ
  have hm : MeasurableSet (hsec D σ) := measurable_prodMk_right hD.measurable
  rw [← integral_indicator hm]
  congr 1
lemma integrableOn_fst (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun p : ℝ × ℝ => f p.1) D := by
  refine IntegrableOn.mono_set ?_ hD.subset
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.comp_fst _
lemma integrableOn_snd (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    IntegrableOn (fun p : ℝ × ℝ => f p.2) D := by
  refine IntegrableOn.mono_set ?_ hD.subset
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.comp_snd _
lemma F1 (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ p in D, f p.1 = ∫ ρ, sectionLengthSeller D ρ * f ρ := by
  rw [integral_D_vsec hD _ (integrableOn_fst hD hf)]
  congr 1; funext ρ
  show ∫ _ in vsec D ρ, f ρ = _
  rw [setIntegral_const, smul_eq_mul, Measure.real, ← lS_eq_vol hD]
lemma F2 (hD : IsRankDownSet D) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    ∫ p in D, f p.1 = ∫ σ, ∫ ρ in Ioo 0 (sectionLengthBuyer D σ), f ρ := by
  rw [integral_D_hsec hD _ (integrableOn_fst hD hf)]
  congr 1; funext σ
  exact setIntegral_congr_set (hsec_ae hD σ)
lemma F3 (hD : IsRankDownSet D) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    ∫ p in D, g p.2 = ∫ σ, sectionLengthBuyer D σ * g σ := by
  rw [integral_D_hsec hD _ (integrableOn_snd hD hg)]
  congr 1; funext σ
  show ∫ _ in hsec D σ, g σ = _
  rw [setIntegral_const, smul_eq_mul, Measure.real, ← lB_eq_vol hD]
lemma F4 (hD : IsRankDownSet D) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    ∫ p in D, g p.2 = ∫ ρ, ∫ σ in Ioo 0 (sectionLengthSeller D ρ), g σ := by
  rw [integral_D_vsec hD _ (integrableOn_snd hD hg)]
  congr 1; funext ρ
  exact setIntegral_congr_set (vsec_ae hD ρ)
end Fub
section Prof
variable {QB QS : ℝ → ℝ}
lemma btp_eq (QB : ℝ → ℝ) (a x : ℝ) : buyerThresholdProfit QB a x = x * (QB x - a) := by
  unfold buyerThresholdProfit; split_ifs with h <;> simp [h]
lemma stp_eq (QS : ℝ → ℝ) (b y : ℝ) : sellerThresholdProfit QS b y = y * (b - QS y) := by
  unfold sellerThresholdProfit; split_ifs with h <;> simp [h]
lemma IB_nonneg (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, QB u :=
  setIntegral_nonneg measurableSet_Ioo hQB0
lemma xQB_le (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQBint : IntegrableOn QB (Ioo 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * QB x ≤ ∫ u in Ioo (0 : ℝ) 1, QB u := by
  have hsub : Ioo 0 x ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hx.2.le
  calc x * QB x = ∫ _ in Ioo 0 x, QB x := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hx.1.le, sub_zero]
    _ ≤ ∫ u in Ioo 0 x, QB u := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hQBint.mono_set hsub)
          measurableSet_Ioo (fun u hu => ?_)
        exact hQBanti (hsub hu) hx hu.2.le
    _ ≤ ∫ u in Ioo (0 : ℝ) 1, QB u :=
        setIntegral_mono_set hQBint (ae_restrict_of_forall_mem measurableSet_Ioo hQB0)
          (Filter.Eventually.of_forall hsub)
variable (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
  (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQSmono : MonotoneOn QS (Ioo 0 1))
  (hQBint : IntegrableOn QB (Ioo 0 1)) (hQSint : IntegrableOn QS (Ioo 0 1))
include hQB0 hQBanti hQBint
lemma btp_le_IB {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) {x : ℝ} (hx : x ∈ Ico 0 t) :
    buyerThresholdProfit QB a x ≤ ∫ u in Ioo (0 : ℝ) 1, QB u := by
  rw [btp_eq]
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; simp [IB_nonneg hQB0]
  · calc x * (QB x - a) ≤ x * QB x := by nlinarith
      _ ≤ _ := xQB_le hQB0 hQBanti hQBint ⟨h, lt_of_lt_of_le hx.2 ht⟩
lemma bsp_bdd {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) :
    BddAbove (buyerThresholdProfit QB a '' Ico 0 t) := by
  refine ⟨∫ u in Ioo (0 : ℝ) 1, QB u, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact btp_le_IB hQB0 hQBanti hQBint ha ht hx
lemma bsp_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) : 0 ≤ buyerSectionProfit QB a t := by
  unfold buyerSectionProfit
  rcases le_or_gt t 0 with h | h
  · rw [Ico_eq_empty (not_lt.2 h), image_empty, Real.sSup_empty]
  · refine le_csSup_of_le (bsp_bdd hQB0 hQBanti hQBint ha ht) ⟨0, ⟨le_rfl, h⟩, rfl⟩ ?_
    simp [btp_eq]
lemma bsp_le {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) :
    buyerSectionProfit QB a t ≤ ∫ u in Ioo (0 : ℝ) 1, QB u := by
  refine Real.sSup_le ?_ (IB_nonneg hQB0)
  rintro _ ⟨x, hx, rfl⟩; exact btp_le_IB hQB0 hQBanti hQBint ha ht hx
lemma btp_le_bsp {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) {x : ℝ} (hx : x ∈ Ico 0 t) :
    buyerThresholdProfit QB a x ≤ buyerSectionProfit QB a t :=
  le_csSup (bsp_bdd hQB0 hQBanti hQBint ha ht) (mem_image_of_mem _ hx)
lemma bsp_anti {a a' t t' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (ht : t ≤ 1) (htt : t' ≤ t) :
    buyerSectionProfit QB a' t' ≤ buyerSectionProfit QB a t := by
  refine Real.sSup_le ?_ (bsp_nonneg hQB0 hQBanti hQBint ha ht)
  rintro _ ⟨x, hx, rfl⟩
  refine le_trans ?_ (btp_le_bsp hQB0 hQBanti hQBint ha ht ⟨hx.1, lt_of_lt_of_le hx.2 htt⟩)
  rw [btp_eq, btp_eq]; nlinarith [hx.1]
omit hQB0 hQBanti hQBint
include hQS0
lemma stp_le_b {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) {y : ℝ} (hy : y ∈ Ico 0 t) :
    sellerThresholdProfit QS b y ≤ b := by
  rw [stp_eq]
  rcases eq_or_lt_of_le hy.1 with h | h
  · rw [← h]; simp [hb]
  · have := hQS0 y ⟨h, lt_of_lt_of_le hy.2 ht⟩
    have hy1 : y ≤ 1 := (lt_of_lt_of_le hy.2 ht).le
    nlinarith
lemma ssp_bdd {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) :
    BddAbove (sellerThresholdProfit QS b '' Ico 0 t) := by
  refine ⟨b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact stp_le_b hQS0 hb ht hx
lemma ssp_nonneg {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) : 0 ≤ sellerSectionProfit QS b t := by
  unfold sellerSectionProfit
  rcases le_or_gt t 0 with h | h
  · rw [Ico_eq_empty (not_lt.2 h), image_empty, Real.sSup_empty]
  · refine le_csSup_of_le (ssp_bdd hQS0 hb ht) ⟨0, ⟨le_rfl, h⟩, rfl⟩ ?_
    simp [stp_eq]
lemma ssp_le {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) : sellerSectionProfit QS b t ≤ b := by
  refine Real.sSup_le ?_ hb
  rintro _ ⟨x, hx, rfl⟩; exact stp_le_b hQS0 hb ht hx
lemma stp_le_ssp {b t : ℝ} (hb : 0 ≤ b) (ht : t ≤ 1) {y : ℝ} (hy : y ∈ Ico 0 t) :
    sellerThresholdProfit QS b y ≤ sellerSectionProfit QS b t :=
  le_csSup (ssp_bdd hQS0 hb ht) (mem_image_of_mem _ hy)
lemma ssp_mono {b b' t t' : ℝ} (hb' : 0 ≤ b') (hbb : b' ≤ b) (ht : t ≤ 1) (htt : t' ≤ t) :
    sellerSectionProfit QS b' t' ≤ sellerSectionProfit QS b t := by
  have hb : 0 ≤ b := hb'.trans hbb
  refine Real.sSup_le ?_ (ssp_nonneg hQS0 hb ht)
  rintro _ ⟨y, hy, rfl⟩
  refine le_trans ?_ (stp_le_ssp hQS0 hb ht ⟨hy.1, lt_of_lt_of_le hy.2 htt⟩)
  rw [stp_eq, stp_eq]; nlinarith [hy.1]
end Prof
section Contr
noncomputable def xh (D : Set (ℝ × ℝ)) (h σ : ℝ) : ℝ :=
  Real.exp (-h) * sectionLengthBuyer D (σ / Real.exp (-(1 - h)))
noncomputable def yh (D : Set (ℝ × ℝ)) (h ρ : ℝ) : ℝ :=
  Real.exp (-(1 - h)) * sectionLengthSeller D (ρ / Real.exp (-h))
lemma theta_lt_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : Real.exp (-h) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith [hh.1])
lemma eta_lt_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : Real.exp (-(1 - h)) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith [hh.2])
variable {D : Set (ℝ × ℝ)}
lemma xh_nonneg (D : Set (ℝ × ℝ)) (h σ : ℝ) : 0 ≤ xh D h σ :=
  mul_nonneg (Real.exp_pos _).le (lB_nonneg _ _)
lemma yh_nonneg (D : Set (ℝ × ℝ)) (h ρ : ℝ) : 0 ≤ yh D h ρ :=
  mul_nonneg (Real.exp_pos _).le (lS_nonneg _ _)
lemma xh_lt_one {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (σ : ℝ) : xh D h σ < 1 := by
  unfold xh
  calc _ ≤ Real.exp (-h) * 1 :=
        mul_le_mul_of_nonneg_left (lB_le_one _ _) (Real.exp_pos _).le
    _ < 1 := by rw [mul_one]; exact theta_lt_one hh
lemma yh_le_eta {h : ℝ} (ρ : ℝ) : yh D h ρ ≤ Real.exp (-(1 - h)) := by
  unfold yh
  calc _ ≤ Real.exp (-(1 - h)) * 1 :=
        mul_le_mul_of_nonneg_left (lS_le_one _ _) (Real.exp_pos _).le
    _ = _ := mul_one _
lemma xh_out (hD : IsRankDownSet D) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ ∉ Ioo (0 : ℝ) 1) : xh D h σ = 0 := by
  unfold xh
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  rw [lB_out hD, mul_zero]
  intro hm
  apply hσ
  rcases le_or_gt σ 0 with h0 | h0
  · exact absurd hm.1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h0 hη.le))
  · refine ⟨h0, ?_⟩
    have := hm.2
    rw [div_lt_one hη] at this; linarith
lemma yh_out (hD : IsRankDownSet D) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {ρ : ℝ}
    (hρ : ρ ∉ Ioo (0 : ℝ) 1) : yh D h ρ = 0 := by
  unfold yh
  have hθ := Real.exp_pos (-h)
  have hθ1 := theta_lt_one hh
  rw [lS_out hD, mul_zero]
  intro hm
  apply hρ
  rcases le_or_gt ρ 0 with h0 | h0
  · exact absurd hm.1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h0 hθ.le))
  · refine ⟨h0, ?_⟩
    have := hm.2
    rw [div_lt_one hθ] at this; linarith
lemma measurable_xh (hD : IsRankDownSet D) (h : ℝ) : Measurable (xh D h) :=
  measurable_const.mul ((measurable_lB hD).comp (measurable_id.div_const _))
lemma measurable_yh (hD : IsRankDownSet D) (h : ℝ) : Measurable (yh D h) :=
  measurable_const.mul ((measurable_lS hD).comp (measurable_id.div_const _))
variable {QB QS : ℝ → ℝ}
  (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
  (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQSmono : MonotoneOn QS (Ioo 0 1))
  (hQBint : IntegrableOn QB (Ioo 0 1)) (hQSint : IntegrableOn QS (Ioo 0 1))
include hQB0 hQS0 hQBanti hQBint in
lemma adm_S (hD : IsRankDownSet D) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    xh D h σ * (QB (xh D h σ) - QS σ) ≤
      buyerSectionProfit QB (QS σ) (sectionLengthBuyer D σ) := by
  have ha := hQS0 σ hσ
  have ht := lB_le_one D σ
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  have hθ := Real.exp_pos (-h)
  have hθ1 := theta_lt_one hh
  rcases eq_or_lt_of_le (lB_nonneg D (σ / Real.exp (-(1 - h)))) with h0 | h0
  · have : xh D h σ = 0 := by unfold xh; rw [← h0, mul_zero]
    rw [this, zero_mul]; exact bsp_nonneg hQB0 hQBanti hQBint ha ht
  · rw [← btp_eq]
    refine btp_le_bsp hQB0 hQBanti hQBint ha ht ⟨xh_nonneg D h σ, ?_⟩
    have hle : sectionLengthBuyer D (σ / Real.exp (-(1 - h))) ≤ sectionLengthBuyer D σ := by
      refine lB_anti hD hσ.1 ?_
      rw [le_div_iff₀ hη]; nlinarith [hσ.1]
    unfold xh
    calc _ < 1 * sectionLengthBuyer D (σ / Real.exp (-(1 - h))) :=
          mul_lt_mul_of_pos_right hθ1 h0
      _ ≤ _ := by rw [one_mul]; exact hle
include hQB0 hQS0 in
lemma adm_B (hD : IsRankDownSet D) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    yh D h ρ * (QB ρ - QS (yh D h ρ)) ≤
      sellerSectionProfit QS (QB ρ) (sectionLengthSeller D ρ) := by
  have hb := hQB0 ρ hρ
  have ht := lS_le_one D ρ
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  have hθ := Real.exp_pos (-h)
  have hθ1 := theta_lt_one hh
  rcases eq_or_lt_of_le (lS_nonneg D (ρ / Real.exp (-h))) with h0 | h0
  · have : yh D h ρ = 0 := by unfold yh; rw [← h0, mul_zero]
    rw [this, zero_mul]; exact ssp_nonneg hQS0 hb ht
  · rw [← stp_eq]
    refine stp_le_ssp hQS0 hb ht ⟨yh_nonneg D h ρ, ?_⟩
    have hle : sectionLengthSeller D (ρ / Real.exp (-h)) ≤ sectionLengthSeller D ρ := by
      refine lS_anti hD hρ.1 ?_
      rw [le_div_iff₀ hθ]; nlinarith [hρ.1]
    unfold yh
    calc _ < 1 * sectionLengthSeller D (ρ / Real.exp (-h)) :=
          mul_lt_mul_of_pos_right hη1 h0
      _ ≤ _ := by rw [one_mul]; exact hle
end Contr
section Main
lemma prim_eq (Q : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in (0:ℝ)..t, Q u = ∫ u in Ioo 0 t, Q u := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
lemma prim_nonneg {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ ∫ u in (0:ℝ)..t, Q u := by
  rw [prim_eq Q ht.1]
  exact setIntegral_nonneg measurableSet_Ioo (fun u hu => hQ u ⟨hu.1, hu.2.trans_le ht.2⟩)
lemma prim_le {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hint : IntegrableOn Q (Ioo 0 1))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ∫ u in (0:ℝ)..t, Q u ≤ ∫ u in Ioo (0:ℝ) 1, Q u := by
  rw [prim_eq Q ht.1]
  exact setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo hQ)
    (Filter.Eventually.of_forall (Ioo_subset_Ioo_right ht.2))
lemma prim_cont {Q : ℝ → ℝ} (hQi : Integrable Q) :
    Continuous (fun b => ∫ u in (0:ℝ)..b, Q u) :=
  intervalIntegral.continuous_primitive (fun _ _ => hQi.intervalIntegrable) 0
noncomputable def J (Q : ℝ → ℝ) (h t : ℝ) : ℝ :=
  Real.exp (-(1 - h)) * (h * (∫ u in (0 : ℝ)..(Real.exp (-h) * t), Q u) +
    (1 - h) * ((Real.exp (-h) * t) * Q (Real.exp (-h) * t)))
lemma J_zero (Q : ℝ → ℝ) (h : ℝ) : J Q h 0 = 0 := by simp [J]
lemma ex_mem {h t : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Real.exp (-h) * t ∈ Ico (0:ℝ) 1 := by
  have hθ := Real.exp_pos (-h)
  have hθ1 := theta_lt_one hh
  refine ⟨mul_nonneg hθ.le ht.1, ?_⟩
  calc Real.exp (-h) * t ≤ Real.exp (-h) * 1 := mul_le_mul_of_nonneg_left ht.2 hθ.le
    _ < 1 := by rw [mul_one]; exact hθ1
lemma xQ_nonneg {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) : 0 ≤ x * Q x := by
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · rw [← h0, zero_mul]
  · exact mul_nonneg hx.1 (hQ x ⟨h0, hx.2⟩)
lemma J_nonneg {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) {h t : ℝ}
    (hh : h ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ J Q h t := by
  have hx := ex_mem hh ht
  unfold J
  refine mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hh.1.le ?_)
    (mul_nonneg (by linarith [hh.2]) (xQ_nonneg hQ hx)))
  exact prim_nonneg hQ ⟨hx.1, hx.2.le⟩
lemma J_le {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hQanti : AntitoneOn Q (Ioo 0 1))
    (hint : IntegrableOn Q (Ioo 0 1)) {h t : ℝ} (hh : h ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : J Q h t ≤ ∫ u in Ioo (0:ℝ) 1, Q u := by
  have hx := ex_mem hh ht
  have hI : 0 ≤ ∫ u in Ioo (0:ℝ) 1, Q u := IB_nonneg hQ
  have h1 : ∫ u in (0:ℝ)..(Real.exp (-h) * t), Q u ≤ ∫ u in Ioo (0:ℝ) 1, Q u :=
    prim_le hQ hint ⟨hx.1, hx.2.le⟩
  have h2 : (Real.exp (-h) * t) * Q (Real.exp (-h) * t) ≤ ∫ u in Ioo (0:ℝ) 1, Q u := by
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · rw [← h0, zero_mul]; exact hI
    · exact xQB_le hQ hQanti hint ⟨h0, hx.2⟩
  have h3 : h * (∫ u in (0:ℝ)..(Real.exp (-h) * t), Q u) +
      (1 - h) * ((Real.exp (-h) * t) * Q (Real.exp (-h) * t)) ≤ ∫ u in Ioo (0:ℝ) 1, Q u := by
    have := mul_le_mul_of_nonneg_left h1 hh.1.le
    have := mul_le_mul_of_nonneg_left h2 (by linarith [hh.2] : (0:ℝ) ≤ 1 - h)
    nlinarith
  have h4 : 0 ≤ h * (∫ u in (0:ℝ)..(Real.exp (-h) * t), Q u) +
      (1 - h) * ((Real.exp (-h) * t) * Q (Real.exp (-h) * t)) :=
    add_nonneg (mul_nonneg hh.1.le (prim_nonneg hQ ⟨hx.1, hx.2.le⟩))
      (mul_nonneg (by linarith [hh.2]) (xQ_nonneg hQ hx))
  unfold J
  exact (mul_le_of_le_one_left h4 (eta_lt_one hh).le).trans h3
lemma measurable_J {Q : ℝ → ℝ} (hQm : Measurable Q) (hQi : Integrable Q) :
    Measurable (fun p : ℝ × ℝ => J Q p.1 p.2) := by
  have hP := (prim_cont hQi).measurable
  have h1 : Measurable (fun p : ℝ × ℝ => Real.exp (-p.1) * p.2) := by fun_prop
  have h0 : Measurable (fun p : ℝ × ℝ => Real.exp (-(1 - p.1))) := by fun_prop
  unfold J
  exact h0.mul ((measurable_fst.mul (hP.comp h1)).add
      ((measurable_const.sub measurable_fst).mul (h1.mul (hQm.comp h1))))
lemma intJ {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hint : IntegrableOn Q (Ioo 0 1))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ h in Ioo (0:ℝ) 1, J Q h t = (1 / Real.exp 1) * ∫ u in (0:ℝ)..t, Q u := by
  have := lemma_3_9 Q hQ hint t ht
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at this
  exact this
lemma intK {Q : ℝ → ℝ} (hQ : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hint : IntegrableOn Q (Ioo 0 1))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ h in Ioo (0:ℝ) 1, J Q (1 - h) t = (1 / Real.exp 1) * ∫ u in (0:ℝ)..t, Q u := by
  have := lemma_3_9 Q hQ hint t ht
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (f := fun h => J Q h t) (d := 1)]
  simp only [sub_self, sub_zero]
  exact this
lemma intOn_K {Q : ℝ → ℝ} (hQm : Measurable Q) (hQi : Integrable Q) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : IntegrableOn (fun h => J Q (1 - h) t) (Ioo 0 1) := by
  have hfQ : IntegrableOn (fun h => (Real.exp (-(1 - h)) * t) * Q (Real.exp (-(1 - h)) * t))
      (Ioo 0 1) := by
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0
    · rw [← ht0]; simp only [mul_zero, zero_mul]; exact integrableOn_zero
    have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun h => Real.exp (-(1 - h)) * t)
        (Real.exp (-(1 - x)) * t) (Ioo 0 1) x := by
      intro x _
      have h1 : HasDerivAt (fun h : ℝ => -(1 - h)) 1 x := by
        have := ((hasDerivAt_id x).const_sub 1).neg
        simp only [neg_neg] at this
        exact this
      have h2 := h1.exp.mul_const t
      rw [mul_one] at h2
      exact h2.hasDerivWithinAt
    have hinj : InjOn (fun h => Real.exp (-(1 - h)) * t) (Ioo 0 1) := by
      intro a _ b _ hab
      simp only at hab
      have := Real.exp_injective (mul_right_cancel₀ ht0.ne' hab)
      linarith
    have himg : (fun h => Real.exp (-(1 - h)) * t) '' Ioo 0 1 ⊆ Ioo 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      have := ex_mem (h := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ ht
      refine ⟨mul_pos (Real.exp_pos _) ht0, ?_⟩
      show Real.exp (-(1 - x)) * t < 1
      exact this.2
    have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj Q).1
      (hQi.integrableOn.mono_set himg)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [abs_of_pos (mul_pos (Real.exp_pos _) ht0)]
  have hb : IntegrableOn (fun h => (1 - h) * ∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * t), Q u)
      (Ioo 0 1) := by
    have hc : Continuous (fun h => (1 - h) * ∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * t), Q u) :=
      (continuous_const.sub continuous_id).mul ((prim_cont hQi).comp (by fun_prop))
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hc : IntegrableOn (fun h => (1 - (1 - h)) *
      ((Real.exp (-(1 - h)) * t) * Q (Real.exp (-(1 - h)) * t))) (Ioo 0 1) := by
    refine Integrable.bdd_mul (c := 1) hfQ
      (by fun_prop : Measurable (fun h : ℝ => 1 - (1 - h))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun h hh => ?_))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hh.1, hh.2]
  show IntegrableOn (fun h => Real.exp (-(1 - (1 - h))) *
    ((1 - h) * (∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * t), Q u) +
      (1 - (1 - h)) * ((Real.exp (-(1 - h)) * t) * Q (Real.exp (-(1 - h)) * t)))) (Ioo 0 1)
  refine Integrable.bdd_mul (c := 1) (hb.add hc)
    (by fun_prop : Measurable (fun h : ℝ => Real.exp (-(1 - (1 - h))))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by linarith [hh.1])
lemma prodIoo_eq : (volume.restrict (Ioo (0:ℝ) 1)).prod (volume : Measure ℝ) =
    ((volume : Measure ℝ).prod volume).restrict (Ioo 0 1 ×ˢ univ) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]
lemma int_ind_const (c : ℝ) : Integrable ((Ioo (0:ℝ) 1).indicator (fun _ => c)) volume :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
variable {D : Set (ℝ × ℝ)} {QB QS : ℝ → ℝ}
lemma intA (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQBm : Measurable QB) (hQBi : Integrable QB) :
    Integrable (fun p : ℝ × ℝ => J QB p.1 (sectionLengthBuyer D p.2))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  refine Integrable.mono' ((int_ind_const (∫ u in Ioo (0:ℝ) 1, QB u)).comp_snd _)
    (((measurable_J hQBm hQBi).comp
      (measurable_fst.prodMk ((measurable_lB hD).comp measurable_snd))).aestronglyMeasurable) ?_
  rw [prodIoo_eq]
  refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) (fun p hp => ?_)
  have hh : p.1 ∈ Ioo (0:ℝ) 1 := hp.1
  try dsimp only
  by_cases hσ : p.2 ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hσ, Real.norm_eq_abs,
      abs_of_nonneg (J_nonneg hQB0 hh ⟨lB_nonneg _ _, lB_le_one _ _⟩)]
    exact J_le hQB0 hQBanti hQBi.integrableOn hh ⟨lB_nonneg _ _, lB_le_one _ _⟩
  · rw [indicator_of_notMem hσ, lB_out hD hσ, J_zero, norm_zero]
lemma intC (hD : IsRankDownSet D) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
    (hQSm : Measurable QS) (hQSi : Integrable QS) :
    Integrable (fun p : ℝ × ℝ => J QS (1 - p.1) (sectionLengthSeller D p.2))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  have hmeas : Measurable (fun p : ℝ × ℝ => J QS (1 - p.1) (sectionLengthSeller D p.2)) :=
    (measurable_J hQSm hQSi).comp ((measurable_const.sub measurable_fst).prodMk
      ((measurable_lS hD).comp measurable_snd))
  have hin : ∀ ρ, Integrable (fun h => J QS (1 - h) (sectionLengthSeller D ρ))
      (volume.restrict (Ioo (0:ℝ) 1)) :=
    fun ρ => intOn_K (t := sectionLengthSeller D ρ) hQSm hQSi ⟨lS_nonneg D ρ, lS_le_one D ρ⟩
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall hin
  · show Integrable (fun ρ => ∫ h, ‖J QS (1 - h) (sectionLengthSeller D ρ)‖
      ∂(volume.restrict (Ioo (0:ℝ) 1))) volume
    have heq : (fun ρ => ∫ h, ‖J QS (1 - h) (sectionLengthSeller D ρ)‖
        ∂(volume.restrict (Ioo (0:ℝ) 1))) =
        fun ρ => (1 / Real.exp 1) * ∫ u in (0:ℝ)..(sectionLengthSeller D ρ), QS u := by
      funext ρ
      have ht : sectionLengthSeller D ρ ∈ Icc (0:ℝ) 1 := ⟨lS_nonneg _ _, lS_le_one _ _⟩
      rw [← intK hQS0 hQSi.integrableOn ht]
      refine setIntegral_congr_fun measurableSet_Ioo (fun h hh => ?_)
      try dsimp only
      rw [Real.norm_eq_abs,
        abs_of_nonneg (J_nonneg hQS0 ⟨by linarith [hh.2], by linarith [hh.1]⟩ ht)]
    rw [heq]
    refine Integrable.mono' (int_ind_const (∫ u in Ioo (0:ℝ) 1, QS u))
      (measurable_const.mul ((prim_cont hQSi).measurable.comp
        (measurable_lS hD))).aestronglyMeasurable (Filter.Eventually.of_forall (fun ρ => ?_))
    try dsimp only
    by_cases hρ : ρ ∈ Ioo (0:ℝ) 1
    · have ht : sectionLengthSeller D ρ ∈ Icc (0:ℝ) 1 := ⟨lS_nonneg _ _, lS_le_one _ _⟩
      have h1 := prim_nonneg hQS0 ht
      have h2 := prim_le hQS0 hQSi.integrableOn ht
      have he : 0 < 1 / Real.exp 1 := by positivity
      have he1 : 1 / Real.exp 1 ≤ 1 := by
        rw [div_le_one (Real.exp_pos 1)]; exact Real.one_le_exp zero_le_one
      rw [indicator_of_mem hρ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he.le h1)]
      calc _ ≤ 1 * ∫ u in (0:ℝ)..(sectionLengthSeller D ρ), QS u :=
            mul_le_mul_of_nonneg_right he1 h1
        _ ≤ _ := by rw [one_mul]; exact h2
    · rw [indicator_of_notMem hρ, lS_out hD hρ, intervalIntegral.integral_same, mul_zero,
        norm_zero]
lemma int_prim_comp {Q : ℝ → ℝ} (hQ0 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u) (hQi : Integrable Q)
    {L : ℝ → ℝ} (hLm : Measurable L) (hL : ∀ σ, L σ ∈ Icc (0:ℝ) 1)
    (hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → L σ = 0) :
    Integrable (fun σ => ∫ u in (0:ℝ)..(L σ), Q u) := by
  refine Integrable.mono' (int_ind_const (∫ u in Ioo (0:ℝ) 1, Q u))
    ((prim_cont hQi).measurable.comp hLm).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun σ => ?_))
  try dsimp only
  by_cases hσ : σ ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hσ, Real.norm_eq_abs, abs_of_nonneg (prim_nonneg hQ0 (hL σ))]
    exact prim_le hQ0 hQi.integrableOn (hL σ)
  · rw [indicator_of_notMem hσ, hL0 σ hσ, intervalIntegral.integral_same, norm_zero]
lemma int_xQ_comp {Q : ℝ → ℝ} (hQ0 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u)
    (hQanti : AntitoneOn Q (Ioo 0 1)) (hQm : Measurable Q) (hQi : Integrable Q)
    {L : ℝ → ℝ} (hLm : Measurable L) (hL : ∀ σ, L σ ∈ Ico (0:ℝ) 1)
    (hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → L σ = 0) :
    Integrable (fun σ => L σ * Q (L σ)) := by
  refine Integrable.mono' (int_ind_const (∫ u in Ioo (0:ℝ) 1, Q u))
    (hLm.mul (hQm.comp hLm)).aestronglyMeasurable (Filter.Eventually.of_forall (fun σ => ?_))
  try dsimp only
  by_cases hσ : σ ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hσ, Real.norm_eq_abs, abs_of_nonneg (xQ_nonneg hQ0 (hL σ))]
    rcases eq_or_lt_of_le (hL σ).1 with h0 | h0
    · rw [← h0, zero_mul]; exact IB_nonneg hQ0
    · exact xQB_le hQ0 hQanti hQi.integrableOn ⟨h0, (hL σ).2⟩
  · rw [indicator_of_notMem hσ, hL0 σ hσ, zero_mul, norm_zero]
lemma int_xQ_comp_mono {Q : ℝ → ℝ} (hQ0 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ Q u)
    (hQmono : MonotoneOn Q (Ioo 0 1)) (hQm : Measurable Q)
    {L : ℝ → ℝ} (hLm : Measurable L) {e : ℝ} (he : e ∈ Ioo (0:ℝ) 1)
    (hL : ∀ σ, L σ ∈ Icc 0 e) (hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → L σ = 0) :
    Integrable (fun σ => L σ * Q (L σ)) := by
  refine Integrable.mono' (int_ind_const (Q e)) (hLm.mul (hQm.comp hLm)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun σ => ?_))
  try dsimp only
  by_cases hσ : σ ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hσ]
    rcases eq_or_lt_of_le (hL σ).1 with h0 | h0
    · rw [← h0, zero_mul, norm_zero]; exact hQ0 e he
    · have hm : L σ ∈ Ioo (0:ℝ) 1 := ⟨h0, (hL σ).2.trans_lt he.2⟩
      have hq := hQ0 _ hm
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0.le hq)]
      calc L σ * Q (L σ) ≤ 1 * Q e := mul_le_mul hm.2.le (hQmono hm he (hL σ).2) hq zero_le_one
        _ = Q e := one_mul _
  · rw [indicator_of_notMem hσ, hL0 σ hσ, zero_mul, norm_zero]
lemma int_L_mul {Q : ℝ → ℝ} (hQm : Measurable Q) (hQi : Integrable Q) {L : ℝ → ℝ}
    (hLm : Measurable L) (hL : ∀ σ, L σ ∈ Icc (0:ℝ) 1) :
    Integrable (fun σ => L σ * Q σ) := by
  refine Integrable.mono' hQi.norm (hLm.mul hQm).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun σ => ?_))
  try dsimp only
  rw [norm_mul, Real.norm_eq_abs (L σ), abs_of_nonneg (hL σ).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hL σ).2
lemma cv12 (hD : IsRankDownSet D) {Q : ℝ → ℝ} (hQi : Integrable Q) {c : ℝ} (hc : 0 < c) :
    ∫ s, sectionLengthSeller D s * Q (c * s) =
      c⁻¹ * ∫ σ, ∫ u in (0:ℝ)..(c * sectionLengthBuyer D σ), Q u := by
  have hf : IntegrableOn (fun x => Q (c * x)) (Ioo 0 1) :=
    (hQi.comp_mul_left' hc.ne').integrableOn
  rw [← F1 hD hf, F2 hD hf, ← integral_const_mul]
  congr 1; funext σ
  rw [← prim_eq (fun x => Q (c * x)) (lB_nonneg D σ),
    intervalIntegral.integral_comp_mul_left (f := Q) hc.ne']
  simp only [mul_zero, smul_eq_mul]
lemma cv34 (hD : IsRankDownSet D) {Q : ℝ → ℝ} (hQi : Integrable Q) {c : ℝ} (hc : 0 < c) :
    ∫ s, sectionLengthBuyer D s * Q (c * s) =
      c⁻¹ * ∫ ρ, ∫ u in (0:ℝ)..(c * sectionLengthSeller D ρ), Q u := by
  have hf : IntegrableOn (fun x => Q (c * x)) (Ioo 0 1) :=
    (hQi.comp_mul_left' hc.ne').integrableOn
  rw [← F3 hD hf, F4 hD hf, ← integral_const_mul]
  congr 1; funext ρ
  rw [← prim_eq (fun x => Q (c * x)) (lS_nonneg D ρ),
    intervalIntegral.integral_comp_mul_left (f := Q) hc.ne']
  simp only [mul_zero, smul_eq_mul]
lemma A_eq (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQBm : Measurable QB) (hQBi : Integrable QB)
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    ∫ σ, J QB h (sectionLengthBuyer D σ) =
      (1 - h) * (∫ σ, xh D h σ * QB (xh D h σ)) + h * (∫ ρ, yh D h ρ * QB ρ) := by
  have hθ := Real.exp_pos (-h)
  have hη := Real.exp_pos (-(1 - h))
  have hL1 : ∀ σ, Real.exp (-h) * sectionLengthBuyer D σ ∈ Ico (0:ℝ) 1 :=
    fun σ => ex_mem hh ⟨lB_nonneg _ _, lB_le_one _ _⟩
  have hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → Real.exp (-h) * sectionLengthBuyer D σ = 0 :=
    fun σ hσ => by rw [lB_out hD hσ, mul_zero]
  have hLm : Measurable (fun σ => Real.exp (-h) * sectionLengthBuyer D σ) :=
    measurable_const.mul (measurable_lB hD)
  have hg1 := int_prim_comp hQB0 hQBi hLm (fun σ => ⟨(hL1 σ).1, (hL1 σ).2.le⟩) hL0
  have hg2 := int_xQ_comp hQB0 hQBanti hQBm hQBi hLm hL1 hL0
  have e1 : ∫ σ, J QB h (sectionLengthBuyer D σ) =
      Real.exp (-(1 - h)) * h *
        (∫ σ, ∫ u in (0:ℝ)..(Real.exp (-h) * sectionLengthBuyer D σ), QB u) +
      Real.exp (-(1 - h)) * (1 - h) *
        (∫ σ, (Real.exp (-h) * sectionLengthBuyer D σ) *
          QB (Real.exp (-h) * sectionLengthBuyer D σ)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hg1.const_mul _) (hg2.const_mul _)]
    congr 1; funext σ; unfold J; ring
  have e2 : ∫ σ, xh D h σ * QB (xh D h σ) =
      Real.exp (-(1 - h)) * ∫ σ, (Real.exp (-h) * sectionLengthBuyer D σ) *
        QB (Real.exp (-h) * sectionLengthBuyer D σ) := by
    have := Measure.integral_comp_div (fun s => (Real.exp (-h) * sectionLengthBuyer D s) *
      QB (Real.exp (-h) * sectionLengthBuyer D s)) (Real.exp (-(1 - h)))
    rw [abs_of_pos hη, smul_eq_mul] at this
    exact this
  have e3 : ∫ ρ, yh D h ρ * QB ρ =
      Real.exp (-(1 - h)) *
        ∫ σ, ∫ u in (0:ℝ)..(Real.exp (-h) * sectionLengthBuyer D σ), QB u := by
    have hc : (fun ρ => yh D h ρ * QB ρ) = fun ρ => Real.exp (-(1 - h)) *
        (sectionLengthSeller D (ρ / Real.exp (-h)) * QB (Real.exp (-h) * (ρ / Real.exp (-h)))) := by
      funext ρ
      have : Real.exp (-h) * (ρ / Real.exp (-h)) = ρ := by field_simp
      simp only [yh]; rw [this]; ring
    rw [hc, Measure.integral_comp_div (fun s => Real.exp (-(1 - h)) *
        (sectionLengthSeller D s * QB (Real.exp (-h) * s))) (Real.exp (-h)), abs_of_pos hθ,
      smul_eq_mul, integral_const_mul, cv12 hD hQBi hθ, mul_left_comm,
      mul_inv_cancel_left₀ hθ.ne']
  rw [e1, e2, e3]; ring
lemma C_eq (hD : IsRankDownSet D) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQSm : Measurable QS) (hQSi : Integrable QS)
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    ∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ) =
      (1 - h) * (∫ σ, xh D h σ * QS σ) + h * (∫ ρ, yh D h ρ * QS (yh D h ρ)) := by
  have hθ := Real.exp_pos (-h)
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  have hL1 : ∀ ρ, Real.exp (-(1 - h)) * sectionLengthSeller D ρ ∈ Icc (0:ℝ) (Real.exp (-(1 - h))) :=
    fun ρ => ⟨mul_nonneg hη.le (lS_nonneg _ _),
      by simpa using mul_le_mul_of_nonneg_left (lS_le_one D ρ) hη.le⟩
  have hL0 : ∀ ρ, ρ ∉ Ioo (0:ℝ) 1 → Real.exp (-(1 - h)) * sectionLengthSeller D ρ = 0 :=
    fun ρ hρ => by rw [lS_out hD hρ, mul_zero]
  have hLm : Measurable (fun ρ => Real.exp (-(1 - h)) * sectionLengthSeller D ρ) :=
    measurable_const.mul (measurable_lS hD)
  have hg1 := int_prim_comp hQS0 hQSi hLm
    (fun ρ => ⟨(hL1 ρ).1, (hL1 ρ).2.trans hη1.le⟩) hL0
  have hg2 := int_xQ_comp_mono hQS0 hQSmono hQSm hLm ⟨hη, hη1⟩ hL1 hL0
  have e1 : ∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ) =
      Real.exp (-h) * (1 - h) *
        (∫ ρ, ∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * sectionLengthSeller D ρ), QS u) +
      Real.exp (-h) * h *
        (∫ ρ, (Real.exp (-(1 - h)) * sectionLengthSeller D ρ) *
          QS (Real.exp (-(1 - h)) * sectionLengthSeller D ρ)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hg1.const_mul _) (hg2.const_mul _)]
    congr 1; funext ρ; unfold J; rw [sub_sub_cancel]; ring
  have e2 : ∫ σ, xh D h σ * QS σ =
      Real.exp (-h) *
        ∫ ρ, ∫ u in (0:ℝ)..(Real.exp (-(1 - h)) * sectionLengthSeller D ρ), QS u := by
    have hc : (fun σ => xh D h σ * QS σ) = fun σ => Real.exp (-h) *
        (sectionLengthBuyer D (σ / Real.exp (-(1 - h))) *
          QS (Real.exp (-(1 - h)) * (σ / Real.exp (-(1 - h))))) := by
      funext σ
      have : Real.exp (-(1 - h)) * (σ / Real.exp (-(1 - h))) = σ := by field_simp
      simp only [xh]; rw [this]; ring
    rw [hc, Measure.integral_comp_div (fun s => Real.exp (-h) *
        (sectionLengthBuyer D s * QS (Real.exp (-(1 - h)) * s))) (Real.exp (-(1 - h))),
      abs_of_pos hη, smul_eq_mul, integral_const_mul, cv34 hD hQSi hη, mul_left_comm,
      mul_inv_cancel_left₀ hη.ne']
  have e3 : ∫ ρ, yh D h ρ * QS (yh D h ρ) =
      Real.exp (-h) * ∫ ρ, (Real.exp (-(1 - h)) * sectionLengthSeller D ρ) *
        QS (Real.exp (-(1 - h)) * sectionLengthSeller D ρ) := by
    have := Measure.integral_comp_div (fun s => (Real.exp (-(1 - h)) * sectionLengthSeller D s) *
      QS (Real.exp (-(1 - h)) * sectionLengthSeller D s)) (Real.exp (-h))
    rw [abs_of_pos hθ, smul_eq_mul] at this
    exact this
  rw [e1, e2, e3]; ring
lemma intOn_SS (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQBint : IntegrableOn QB (Ioo 0 1)) :
    IntegrableOn (fun σ => buyerSectionProfit QB (QS σ) (sectionLengthBuyer D σ)) (Ioo 0 1) := by
  have hanti : AntitoneOn (fun σ => buyerSectionProfit QB (QS σ) (sectionLengthBuyer D σ))
      (Ioo 0 1) := by
    intro σ hσ σ' hσ' hle
    exact bsp_anti hQB0 hQBanti hQBint (hQS0 σ hσ) (hQSmono hσ hσ' hle) (lB_le_one D σ)
      (lB_anti hD hσ.1 hle)
  refine Integrable.mono' (integrableOn_const (C := ∫ u in Ioo (0:ℝ) 1, QB u) (by simp))
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hanti).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun σ hσ => ?_))
  try dsimp only
  have ha := hQS0 σ hσ
  rw [Real.norm_eq_abs, abs_of_nonneg (bsp_nonneg hQB0 hQBanti hQBint ha (lB_le_one D σ))]
  exact bsp_le hQB0 hQBanti hQBint ha (lB_le_one D σ)
lemma intOn_SB (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQBint : IntegrableOn QB (Ioo 0 1)) :
    IntegrableOn (fun ρ => sellerSectionProfit QS (QB ρ) (sectionLengthSeller D ρ)) (Ioo 0 1) := by
  have hanti : AntitoneOn (fun ρ => sellerSectionProfit QS (QB ρ) (sectionLengthSeller D ρ))
      (Ioo 0 1) := by
    intro ρ hρ ρ' hρ' hle
    exact ssp_mono hQS0 (hQB0 ρ' hρ') (hQBanti hρ hρ' hle) (lS_le_one D ρ) (lS_anti hD hρ.1 hle)
  refine Integrable.mono' hQBint
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo hanti).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun ρ hρ => ?_))
  try dsimp only
  have hb := hQB0 ρ hρ
  rw [Real.norm_eq_abs, abs_of_nonneg (ssp_nonneg hQS0 hb (lS_le_one D ρ))]
  exact ssp_le hQS0 hb (lS_le_one D ρ)
lemma piS_le (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQBm : Measurable QB) (hQSm : Measurable QS)
    (hQBi : Integrable QB) (hQSi : Integrable QS) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    (∫ σ, xh D h σ * QB (xh D h σ)) - (∫ σ, xh D h σ * QS σ) ≤ benchmarkS QB QS D := by
  have hL : ∀ σ, xh D h σ ∈ Ico (0:ℝ) 1 := fun σ => ⟨xh_nonneg D h σ, xh_lt_one hh σ⟩
  have hL0 : ∀ σ, σ ∉ Ioo (0:ℝ) 1 → xh D h σ = 0 := fun σ hσ => xh_out hD hh hσ
  have i1 := int_xQ_comp hQB0 hQBanti hQBm hQBi (measurable_xh hD h) hL hL0
  have i2 := int_L_mul hQSm hQSi (measurable_xh hD h) (fun σ => ⟨(hL σ).1, (hL σ).2.le⟩)
  rw [← integral_sub i1 i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0:ℝ) 1)
    (f := fun σ => xh D h σ * QB (xh D h σ) - xh D h σ * QS σ)
    (fun σ hσ => by simp only [hL0 σ hσ, zero_mul, sub_self])]
  unfold benchmarkS
  refine setIntegral_mono_on (i1.sub i2).integrableOn
    (intOn_SS hD hQB0 hQS0 hQBanti hQSmono hQBi.integrableOn) measurableSet_Ioo
    (fun σ hσ => ?_)
  show xh D h σ * QB (xh D h σ) - xh D h σ * QS σ ≤ _
  rw [← mul_sub]
  exact adm_S hQB0 hQS0 hQBanti hQBi.integrableOn hD hh hσ
lemma piB_le (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQBm : Measurable QB) (hQSm : Measurable QS)
    (hQBi : Integrable QB) {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    (∫ ρ, yh D h ρ * QB ρ) - (∫ ρ, yh D h ρ * QS (yh D h ρ)) ≤ benchmarkB QB QS D := by
  have hη := Real.exp_pos (-(1 - h))
  have hη1 := eta_lt_one hh
  have hL0 : ∀ ρ, ρ ∉ Ioo (0:ℝ) 1 → yh D h ρ = 0 := fun ρ hρ => yh_out hD hh hρ
  have i1 := int_L_mul hQBm hQBi (measurable_yh hD h)
    (fun ρ => ⟨yh_nonneg D h ρ, (yh_le_eta ρ).trans hη1.le⟩)
  have i2 := int_xQ_comp_mono hQS0 hQSmono hQSm (measurable_yh hD h) ⟨hη, hη1⟩
    (fun ρ => ⟨yh_nonneg D h ρ, yh_le_eta ρ⟩) hL0
  rw [← integral_sub i1 i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0:ℝ) 1)
    (f := fun ρ => yh D h ρ * QB ρ - yh D h ρ * QS (yh D h ρ))
    (fun ρ hρ => by simp only [hL0 ρ hρ, zero_mul, sub_self])]
  unfold benchmarkB
  refine setIntegral_mono_on (i1.sub i2).integrableOn
    (intOn_SB hD hQB0 hQS0 hQBanti hQBi.integrableOn) measurableSet_Ioo (fun ρ hρ => ?_)
  show yh D h ρ * QB ρ - yh D h ρ * QS (yh D h ρ) ≤ _
  rw [← mul_sub]
  exact adm_B hQB0 hQS0 hD hh hρ
lemma main_meas (hD : IsRankDownSet D) (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u)
    (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u) (hQBanti : AntitoneOn QB (Ioo 0 1))
    (hQSmono : MonotoneOn QS (Ioo 0 1)) (hQBm : Measurable QB) (hQSm : Measurable QS)
    (hQBi : Integrable QB) (hQSi : Integrable QS) :
    ∫ p in D, (QB p.1 - QS p.2) ≤
      (Real.exp 1 / 2) * (benchmarkS QB QS D + benchmarkB QB QS D) := by
  have hA := intA hD hQB0 hQBanti hQBm hQBi
  have hC := intC hD hQS0 hQSm hQSi
  have hpt : ∀ h ∈ Ioo (0:ℝ) 1, (∫ σ, J QB h (sectionLengthBuyer D σ)) -
      (∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ)) ≤
        (1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D := by
    intro h hh
    rw [A_eq hD hQB0 hQBanti hQBm hQBi hh, C_eq hD hQS0 hQSmono hQSm hQSi hh]
    have h1 := piS_le hD hQB0 hQS0 hQBanti hQSmono hQBm hQSm hQBi hQSi hh
    have h2 := piB_le hD hQB0 hQS0 hQBanti hQSmono hQBm hQSm hQBi hh
    have := mul_le_mul_of_nonneg_left h1 (by linarith [hh.2] : (0:ℝ) ≤ 1 - h)
    have := mul_le_mul_of_nonneg_left h2 hh.1.le
    nlinarith
  have hIA : Integrable (fun h => ∫ σ, J QB h (sectionLengthBuyer D σ))
      (volume.restrict (Ioo (0:ℝ) 1)) := hA.integral_prod_left
  have hIC : Integrable (fun h => ∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ))
      (volume.restrict (Ioo (0:ℝ) 1)) := hC.integral_prod_left
  have hR : IntegrableOn (fun h : ℝ => (1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D)
      (Ioo 0 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  have hint : ∫ h in Ioo (0:ℝ) 1, ((∫ σ, J QB h (sectionLengthBuyer D σ)) -
      (∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ))) ≤
      ∫ h in Ioo (0:ℝ) 1, ((1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D) :=
    setIntegral_mono_on (hIA.sub hIC) hR measurableSet_Ioo hpt
  have eA : ∫ h in Ioo (0:ℝ) 1, ∫ σ, J QB h (sectionLengthBuyer D σ) =
      (1 / Real.exp 1) * ∫ p in D, QB p.1 := by
    rw [integral_integral_swap (f := fun h σ => J QB h (sectionLengthBuyer D σ)) hA,
      F2 hD hQBi.integrableOn, ← integral_const_mul]
    congr 1; funext σ
    rw [intJ hQB0 hQBi.integrableOn ⟨lB_nonneg _ _, lB_le_one _ _⟩,
      prim_eq QB (lB_nonneg D σ)]
  have eC : ∫ h in Ioo (0:ℝ) 1, ∫ ρ, J QS (1 - h) (sectionLengthSeller D ρ) =
      (1 / Real.exp 1) * ∫ p in D, QS p.2 := by
    rw [integral_integral_swap (f := fun h ρ => J QS (1 - h) (sectionLengthSeller D ρ)) hC,
      F4 hD hQSi.integrableOn, ← integral_const_mul]
    congr 1; funext ρ
    rw [intK hQS0 hQSi.integrableOn ⟨lS_nonneg _ _, lS_le_one _ _⟩,
      prim_eq QS (lS_nonneg D ρ)]
  have eR : ∫ h in Ioo (0:ℝ) 1, ((1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D) =
      (benchmarkS QB QS D + benchmarkB QB QS D) / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have e : (fun h : ℝ => (1 - h) * benchmarkS QB QS D + h * benchmarkB QB QS D) =
        fun h => benchmarkS QB QS D + h * (benchmarkB QB QS D - benchmarkS QB QS D) := by
      funext h; ring
    rw [e, intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun h : ℝ =>
          h * (benchmarkB QB QS D - benchmarkS QB QS D)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id]
    simp only [smul_eq_mul]; ring
  rw [integral_sub hIA hIC, eA, eC, eR] at hint
  rw [integral_sub (integrableOn_fst hD hQBi.integrableOn) (integrableOn_snd hD hQSi.integrableOn)]
  have he := Real.exp_pos 1
  calc (∫ p in D, QB p.1) - ∫ p in D, QS p.2
      = Real.exp 1 * ((1 / Real.exp 1) * (∫ p in D, QB p.1) -
          (1 / Real.exp 1) * ∫ p in D, QS p.2) := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_one_div_cancel he.ne', one_mul, one_mul]
    _ ≤ Real.exp 1 * ((benchmarkS QB QS D + benchmarkB QB QS D) / 2) :=
        mul_le_mul_of_nonneg_left hint he.le
    _ = _ := by ring
end Main
section WLOG
lemma ind_meas_aux {Q : ℝ → ℝ} (x : ℝ) (hc : MeasurableSet (Ioo (0:ℝ) 1 ∩ Q ⁻¹' Ioi x)) :
    MeasurableSet ((Ioo (0:ℝ) 1).indicator Q ⁻¹' Ioi x) := by
  have : (Ioo (0:ℝ) 1).indicator Q ⁻¹' Ioi x =
      (Ioo 0 1 ∩ Q ⁻¹' Ioi x) ∪ ((Ioo 0 1)ᶜ ∩ {_y | x < 0}) := by
    ext y
    by_cases hy : y ∈ Ioo (0:ℝ) 1
    · simp only [mem_preimage, indicator_of_mem hy, mem_Ioi, mem_union, mem_inter_iff,
        mem_compl_iff, mem_setOf_eq]
      tauto
    · simp only [mem_preimage, indicator_of_notMem hy, mem_Ioi, mem_union, mem_inter_iff,
        mem_compl_iff, mem_setOf_eq]
      tauto
  rw [this]
  exact hc.union (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
lemma ind_anti {Q : ℝ → ℝ} (hQ : AntitoneOn Q (Ioo 0 1)) :
    Measurable ((Ioo (0:ℝ) 1).indicator Q) := by
  refine measurable_of_Ioi (fun x => ind_meas_aux x ?_)
  refine Set.OrdConnected.measurableSet ⟨fun a ha b hb => ?_⟩
  intro c hc
  have hcI : c ∈ Ioo (0:ℝ) 1 := ⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩
  exact ⟨hcI, lt_of_lt_of_le hb.2 (hQ hcI hb.1 hc.2)⟩
lemma ind_mono {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Ioo 0 1)) :
    Measurable ((Ioo (0:ℝ) 1).indicator Q) := by
  refine measurable_of_Ioi (fun x => ind_meas_aux x ?_)
  refine Set.OrdConnected.measurableSet ⟨fun a ha b hb => ?_⟩
  intro c hc
  have hcI : c ∈ Ioo (0:ℝ) 1 := ⟨ha.1.1.trans_le hc.1, hc.2.trans_lt hb.1.2⟩
  exact ⟨hcI, lt_of_lt_of_le ha.2 (hQ ha.1 hcI hc.1)⟩
lemma bsp_congr {Q Q' : ℝ → ℝ} (hQ : EqOn Q Q' (Ioo 0 1)) (a : ℝ) {t : ℝ} (ht : t ≤ 1) :
    buyerSectionProfit Q a t = buyerSectionProfit Q' a t := by
  unfold buyerSectionProfit
  congr 1
  refine image_congr (fun x hx => ?_)
  unfold buyerThresholdProfit
  by_cases h0 : x = 0
  · simp [h0]
  · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hx.2.trans_le ht⟩
    simp [h0, hQ hx']
lemma ssp_congr {Q Q' : ℝ → ℝ} (hQ : EqOn Q Q' (Ioo 0 1)) (b : ℝ) {t : ℝ} (ht : t ≤ 1) :
    sellerSectionProfit Q b t = sellerSectionProfit Q' b t := by
  unfold sellerSectionProfit
  congr 1
  refine image_congr (fun x hx => ?_)
  unfold sellerThresholdProfit
  by_cases h0 : x = 0
  · simp [h0]
  · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hx.2.trans_le ht⟩
    simp [h0, hQ hx']
end WLOG
end AuxL
theorem theorem_3_5' (QB QS : ℝ → ℝ)
    (hQB0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QB u) (hQS0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ QS u)
    (hQBanti : AntitoneOn QB (Ioo 0 1)) (hQSmono : MonotoneOn QS (Ioo 0 1))
    (hQBint : IntegrableOn QB (Ioo 0 1)) (hQSint : IntegrableOn QS (Ioo 0 1))
    (D : Set (ℝ × ℝ)) (hD : IsRankDownSet D)
    (hgft : ∀ᵐ p ∂(volume.restrict D), QS p.2 ≤ QB p.1) :
    ∫ p in D, (QB p.1 - QS p.2) ≤
      (Real.exp 1 / 2) * (benchmarkS QB QS D + benchmarkB QB QS D) := by
  have eB : EqOn ((Ioo (0:ℝ) 1).indicator QB) QB (Ioo 0 1) := fun u hu => indicator_of_mem hu QB
  have eS : EqOn ((Ioo (0:ℝ) 1).indicator QS) QS (Ioo 0 1) := fun u hu => indicator_of_mem hu QS
  have h1 : ∫ p in D, (QB p.1 - QS p.2) =
      ∫ p in D, ((Ioo (0:ℝ) 1).indicator QB p.1 - (Ioo (0:ℝ) 1).indicator QS p.2) := by
    refine setIntegral_congr_fun hD.measurable (fun p hp => ?_)
    have hp' := hD.subset hp
    simp only [eB hp'.1, eS hp'.2]
  have h2 : benchmarkS QB QS D =
      benchmarkS ((Ioo (0:ℝ) 1).indicator QB) ((Ioo (0:ℝ) 1).indicator QS) D := by
    unfold benchmarkS
    refine setIntegral_congr_fun measurableSet_Ioo (fun σ hσ => ?_)
    simp only [eS hσ]
    exact AuxL.bsp_congr (fun u hu => (eB hu).symm) _ (AuxL.lB_le_one D σ)
  have h3 : benchmarkB QB QS D =
      benchmarkB ((Ioo (0:ℝ) 1).indicator QB) ((Ioo (0:ℝ) 1).indicator QS) D := by
    unfold benchmarkB
    refine setIntegral_congr_fun measurableSet_Ioo (fun ρ hρ => ?_)
    simp only [eB hρ]
    exact AuxL.ssp_congr (fun u hu => (eS hu).symm) _ (AuxL.lS_le_one D ρ)
  rw [h1, h2, h3]
  refine AuxL.main_meas hD (fun u hu => by rw [eB hu]; exact hQB0 u hu)
    (fun u hu => by rw [eS hu]; exact hQS0 u hu)
    (fun a ha b hb hab => by rw [eB ha, eB hb]; exact hQBanti ha hb hab)
    (fun a ha b hb hab => by rw [eS ha, eS hb]; exact hQSmono ha hb hab)
    (AuxL.ind_anti hQBanti) (AuxL.ind_mono hQSmono)
    (hQBint.integrable_indicator measurableSet_Ioo)
    (hQSint.integrable_indicator measurableSet_Ioo)
end MatchingGFT.TightE.Local

end

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Sect
variable {F G : Measure ℝ}
namespace AuxS
theorem Ioo_subset_sectionB {D : Set (ℝ × ℝ)} (hD : IsRankDownSet D) (σ : ℝ) :
    Ioo 0 (sectionLengthBuyer D σ) ⊆ {ρ | (ρ, σ) ∈ D} := by
  intro ρ hρ
  have hne : ({ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : sectionLengthBuyer D σ = 0 := by unfold sectionLengthBuyer; rw [h]; simp
    linarith [hρ.1, hρ.2]
  have hbdd : BddAbove {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} := ⟨1, fun x hx => hx.1.2.le⟩
  obtain ⟨ρ', hρ', hlt⟩ := exists_lt_of_lt_csSup hne hρ.2
  have hσ : 0 < σ := (hD.subset hρ'.2).2.1
  exact hD.down ρ' σ ρ σ hρ'.2 hρ.1 hlt.le hσ le_rfl
theorem Ioo_subset_sectionS {D : Set (ℝ × ℝ)} (hD : IsRankDownSet D) (ρ : ℝ) :
    Ioo 0 (sectionLengthSeller D ρ) ⊆ {σ | (ρ, σ) ∈ D} := by
  intro σ hσ
  have hne : ({σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : sectionLengthSeller D ρ = 0 := by unfold sectionLengthSeller; rw [h]; simp
    linarith [hσ.1, hσ.2]
  obtain ⟨σ', hσ', hlt⟩ := exists_lt_of_lt_csSup hne hσ.2
  have hρ : 0 < ρ := (hD.subset hσ'.2).1.1
  exact hD.down ρ σ' ρ σ hσ'.2 hρ le_rfl hσ.1 hlt.le
theorem sectionLengthBuyer_le_one (D : Set (ℝ × ℝ)) (σ : ℝ) : sectionLengthBuyer D σ ≤ 1 := by
  unfold sectionLengthBuyer
  rcases eq_empty_or_nonempty {ρ : ℝ | ρ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} with h | h
  · rw [h]; simp
  · exact csSup_le h fun x hx => hx.1.2.le
theorem sectionLengthSeller_le_one (D : Set (ℝ × ℝ)) (ρ : ℝ) : sectionLengthSeller D ρ ≤ 1 := by
  unfold sectionLengthSeller
  rcases eq_empty_or_nonempty {σ : ℝ | σ ∈ Ioo (0 : ℝ) 1 ∧ (ρ, σ) ∈ D} with h | h
  · rw [h]; simp
  · exact csSup_le h fun x hx => hx.1.2.le
noncomputable def gS (F G : Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  (max (virtualValue F (buyerQuantile F p.1) - ((sellerQuantile G p.2 : ℝ) : EReal)) 0).toReal
noncomputable def gB (F G : Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  (max (((buyerQuantile F p.1 : ℝ) : EReal) - virtualCost G (sellerQuantile G p.2)) 0).toReal
theorem gS_nonneg (p : ℝ × ℝ) : 0 ≤ gS F G p := EReal.toReal_nonneg (le_max_right _ _)
theorem gB_nonneg (p : ℝ × ℝ) : 0 ≤ gB F G p := EReal.toReal_nonneg (le_max_right _ _)
theorem measurable_gS : Measurable (gS F G) := by
  have h1 := VV.measurable_virtualValue F
  have h2 := Bridge.measurable_buyerQuantile F
  have h3 := Bridge.measurable_sellerQuantile G
  unfold gS; fun_prop
theorem measurable_gB : Measurable (gB F G) := by
  have h1 := VV.measurable_virtualCost G
  have h2 := Bridge.measurable_buyerQuantile F
  have h3 := Bridge.measurable_sellerQuantile G
  unfold gB; fun_prop
theorem gS_le (hF : IsTypeLaw F) (hG : IsTypeLaw G) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    gS F G p ≤ buyerQuantile F p.1 := by
  have hQ := Bridge.buyerQuantile_nonneg hF p.1 hp.1
  have hc := Bridge.sellerQuantile_nonneg hG p.2 hp.2
  have hv := VV.virtualValue_le hF (buyerQuantile F p.1)
  unfold gS
  have : max (virtualValue F (buyerQuantile F p.1) - ((sellerQuantile G p.2 : ℝ) : EReal)) 0 ≤
      ((buyerQuantile F p.1 : ℝ) : EReal) := by
    apply max_le _ (by exact_mod_cast hQ)
    calc virtualValue F (buyerQuantile F p.1) - ((sellerQuantile G p.2 : ℝ) : EReal)
        ≤ ((buyerQuantile F p.1 : ℝ) : EReal) - ((sellerQuantile G p.2 : ℝ) : EReal) :=
          EReal.sub_le_sub hv le_rfl
      _ = ((buyerQuantile F p.1 - sellerQuantile G p.2 : ℝ) : EReal) := by norm_cast
      _ ≤ ((buyerQuantile F p.1 : ℝ) : EReal) := by exact_mod_cast (by linarith)
  calc (max (virtualValue F (buyerQuantile F p.1) - ((sellerQuantile G p.2 : ℝ) : EReal)) 0).toReal
      ≤ (((buyerQuantile F p.1 : ℝ) : EReal)).toReal :=
        EReal.toReal_le_toReal this (by simp) (EReal.coe_ne_top _)
    _ = buyerQuantile F p.1 := EReal.toReal_coe _
theorem gB_le (hF : IsTypeLaw F) (hG : IsTypeLaw G) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    gB F G p ≤ buyerQuantile F p.1 := by
  have hQ := Bridge.buyerQuantile_nonneg hF p.1 hp.1
  have hc := Bridge.sellerQuantile_nonneg hG p.2 hp.2
  have hv := VV.le_virtualCost hG (sellerQuantile G p.2)
  unfold gB
  have : max (((buyerQuantile F p.1 : ℝ) : EReal) - virtualCost G (sellerQuantile G p.2)) 0 ≤
      ((buyerQuantile F p.1 : ℝ) : EReal) := by
    apply max_le _ (by exact_mod_cast hQ)
    calc ((buyerQuantile F p.1 : ℝ) : EReal) - virtualCost G (sellerQuantile G p.2)
        ≤ ((buyerQuantile F p.1 : ℝ) : EReal) - ((sellerQuantile G p.2 : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl hv
      _ = ((buyerQuantile F p.1 - sellerQuantile G p.2 : ℝ) : EReal) := by norm_cast
      _ ≤ ((buyerQuantile F p.1 : ℝ) : EReal) := by exact_mod_cast (by linarith)
  calc (max (((buyerQuantile F p.1 : ℝ) : EReal) - virtualCost G (sellerQuantile G p.2)) 0).toReal
      ≤ (((buyerQuantile F p.1 : ℝ) : EReal)).toReal :=
        EReal.toReal_le_toReal this (by simp) (EReal.coe_ne_top _)
    _ = buyerQuantile F p.1 := EReal.toReal_coe _
theorem integrable_indicator (hF : IsTypeLaw F) (hG : IsTypeLaw G) {D : Set (ℝ × ℝ)}
    (hD : IsRankDownSet D) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ p, 0 ≤ g p)
    (hgle : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, g p ≤ buyerQuantile F p.1) :
    Integrable (D.indicator g) (volume : Measure (ℝ × ℝ)) := by
  have hint : IntegrableOn (fun p : ℝ × ℝ => buyerQuantile F p.1) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
      (volume : Measure (ℝ × ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    refine (Integrable.comp_fst_iff (f := buyerQuantile F) ?_).2 (Bridge.buyerQuantile_std hF).int
    simp
  have hbig : Integrable ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator fun p : ℝ × ℝ => buyerQuantile F p.1)
      (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).2 hint
  refine hbig.mono' ((hg.indicator hD.measurable).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ D
  · have hp' := hD.subset hp
    rw [indicator_of_mem hp, indicator_of_mem hp', Real.norm_eq_abs, abs_of_nonneg (hg0 p)]
    exact hgle p hp'
  · rw [indicator_of_notMem hp, norm_zero]
    exact indicator_nonneg (fun q hq => (Bridge.buyerQuantile_nonneg hF q.1 hq.1)) _
end AuxS
open AuxS
theorem benchmarkS_le (hF : IsTypeLaw F) (hG : IsTypeLaw G) (D : Set (ℝ × ℝ))
    (hD : IsRankDownSet D) :
    benchmarkS (buyerQuantile F) (sellerQuantile G) D ≤
      ∫ p in D, (max (virtualValue F (buyerQuantile F p.1) -
        ((sellerQuantile G p.2 : ℝ) : EReal)) 0).toReal := by
  change _ ≤ ∫ p in D, gS F G p
  have hRHS0 : 0 ≤ ∫ p in D, gS F G p := setIntegral_nonneg hD.measurable fun p _ => gS_nonneg p
  have hI := integrable_indicator hF hG hD (gS F G) measurable_gS gS_nonneg (fun p hp => gS_le hF hG hp)
  set inner : ℝ → ℝ := fun σ => ∫ ρ, D.indicator (gS F G) (ρ, σ) with hinner
  have hRHS : ∫ p in D, gS F G p = ∫ σ, inner σ := by
    rw [← integral_indicator hD.measurable, Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod] at hI
    exact integral_prod_symm _ hI
  have hinnerI : Integrable inner := by
    rw [Measure.volume_eq_prod] at hI
    exact hI.integral_prod_right
  have hinner0 : ∀ σ, 0 ≤ inner σ := fun σ =>
    integral_nonneg fun ρ => indicator_nonneg (fun p _ => gS_nonneg p) _
  have hsec : ∀ σ ∈ Ioo (0 : ℝ) 1,
      buyerSectionProfit (buyerQuantile F) (sellerQuantile G σ) (sectionLengthBuyer D σ) ≤ inner σ := by
    intro σ hσ
    set ℓ := sectionLengthBuyer D σ
    set a := sellerQuantile G σ
    set S := {ρ : ℝ | (ρ, σ) ∈ D}
    have hSm : MeasurableSet S := measurable_prodMk_right hD.measurable
    have hSsub : S ⊆ Ioo 0 1 := fun ρ hρ => (hD.subset hρ).1
    have hgint : IntegrableOn (fun ρ => gS F G (ρ, σ)) S := by
      refine Integrable.mono' ((Bridge.buyerQuantile_std hF).int.mono_set hSsub)
        ((measurable_gS.comp measurable_prodMk_right).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' hSm).2 (ae_of_all _ fun ρ hρ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (gS_nonneg _)]
      exact gS_le hF hG (p := (ρ, σ)) ⟨hSsub hρ, hσ⟩
    have hinnerS : inner σ = ∫ ρ in S, gS F G (ρ, σ) := by
      rw [hinner, ← integral_indicator hSm]
      rfl
    have hIooS : ∫ ρ in Ioo 0 ℓ, gS F G (ρ, σ) ≤ inner σ := by
      rw [hinnerS]
      exact setIntegral_mono_set hgint (ae_of_all _ fun _ => gS_nonneg _)
        (Filter.Eventually.of_forall (Ioo_subset_sectionB hD σ))
    have hgintℓ : IntegrableOn (fun ρ => gS F G (ρ, σ)) (Ioo 0 ℓ) :=
      hgint.mono_set (Ioo_subset_sectionB hD σ)
    have hℓ1 : ℓ ≤ 1 := sectionLengthBuyer_le_one D σ
    unfold buyerSectionProfit
    rcases eq_empty_or_nonempty (Ico (0 : ℝ) ℓ) with he | hne
    · rw [he, image_empty, Real.sSup_empty]; exact hinner0 σ
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    unfold buyerThresholdProfit
    split_ifs with hx0
    · exact hinner0 σ
    have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hxpos, lt_of_lt_of_le hx.2 hℓ1⟩
    obtain ⟨hφint, hrev⟩ := VV.revenue_le hF x hx1
    refine le_trans ?_ hIooS
    have hsub : Ioc 0 x ⊆ Ioo 0 ℓ := fun ρ hρ => ⟨hρ.1, lt_of_le_of_lt hρ.2 hx.2⟩
    have hsub1 : Ioc 0 x ⊆ Ioo 0 1 := fun ρ hρ => ⟨hρ.1, lt_of_le_of_lt hρ.2 hx1.2⟩
    have key : ∫ ρ in Ioc 0 x, ((virtualValue F (buyerQuantile F ρ)).toReal - a) ≤
        ∫ ρ in Ioc 0 x, gS F G (ρ, σ) := by
      refine setIntegral_mono_on (hφint.sub (integrableOn_const (C := a) measure_Ioc_lt_top.ne)) (hgintℓ.mono_set hsub)
        measurableSet_Ioc fun ρ hρ => ?_
      have hne := VV.virtualValue_quantile_ne_bot hF ρ (hsub1 hρ)
      have hle := VV.virtualValue_le hF (buyerQuantile F ρ)
      have hnt : virtualValue F (buyerQuantile F ρ) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
      obtain ⟨r, hr⟩ : ∃ r : ℝ, virtualValue F (buyerQuantile F ρ) = (r : EReal) :=
        ⟨_, (EReal.coe_toReal hnt hne).symm⟩
      unfold gS
      simp only
      have hm : (max ((r : EReal) - ((a : ℝ) : EReal)) 0).toReal = max (r - a) 0 := by
        rw [← EReal.coe_sub, ← EReal.coe_zero, ← Monotone.map_max EReal.coe_strictMono.monotone,
          EReal.toReal_coe]
      rw [hr, hm, EReal.toReal_coe]; exact le_max_left _ _
    have hmono : ∫ ρ in Ioc 0 x, gS F G (ρ, σ) ≤ ∫ ρ in Ioo 0 ℓ, gS F G (ρ, σ) :=
      setIntegral_mono_set hgintℓ (ae_of_all _ fun _ => gS_nonneg _) (Filter.Eventually.of_forall hsub)
    have hcalc : ∫ ρ in Ioc 0 x, ((virtualValue F (buyerQuantile F ρ)).toReal - a) =
        (∫ ρ in (0 : ℝ)..x, (virtualValue F (buyerQuantile F ρ)).toReal) - x * a := by
      rw [integral_sub hφint (integrableOn_const (C := a) measure_Ioc_lt_top.ne), intervalIntegral.integral_of_le hxpos.le]
      simp [hxpos.le]
    rw [hcalc] at key
    nlinarith [key, hmono, hrev]
  unfold benchmarkS
  by_cases hint : IntegrableOn (fun σ => buyerSectionProfit (buyerQuantile F) (sellerQuantile G σ)
      (sectionLengthBuyer D σ)) (Ioo 0 1)
  · calc ∫ σ in Ioo (0 : ℝ) 1, buyerSectionProfit (buyerQuantile F) (sellerQuantile G σ)
          (sectionLengthBuyer D σ)
        ≤ ∫ σ in Ioo (0 : ℝ) 1, inner σ :=
          setIntegral_mono_on hint hinnerI.integrableOn measurableSet_Ioo hsec
      _ ≤ ∫ σ, inner σ := setIntegral_le_integral hinnerI (ae_of_all _ hinner0)
      _ = _ := hRHS.symm
  · rw [integral_undef hint]; exact hRHS0
theorem benchmarkB_le (hF : IsTypeLaw F) (hG : IsTypeLaw G) (D : Set (ℝ × ℝ))
    (hD : IsRankDownSet D) :
    benchmarkB (buyerQuantile F) (sellerQuantile G) D ≤
      ∫ p in D, (max (((buyerQuantile F p.1 : ℝ) : EReal) -
        virtualCost G (sellerQuantile G p.2)) 0).toReal := by
  change _ ≤ ∫ p in D, gB F G p
  have hRHS0 : 0 ≤ ∫ p in D, gB F G p := setIntegral_nonneg hD.measurable fun p _ => gB_nonneg p
  have hI := integrable_indicator hF hG hD (gB F G) measurable_gB gB_nonneg (fun p hp => gB_le hF hG hp)
  set inner : ℝ → ℝ := fun ρ => ∫ σ, D.indicator (gB F G) (ρ, σ) with hinner
  have hRHS : ∫ p in D, gB F G p = ∫ ρ, inner ρ := by
    rw [← integral_indicator hD.measurable, Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod] at hI
    exact integral_prod _ hI
  have hinnerI : Integrable inner := by
    rw [Measure.volume_eq_prod] at hI
    exact hI.integral_prod_left
  have hinner0 : ∀ ρ, 0 ≤ inner ρ := fun ρ =>
    integral_nonneg fun σ => indicator_nonneg (fun p _ => gB_nonneg p) _
  have hsec : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      sellerSectionProfit (sellerQuantile G) (buyerQuantile F ρ) (sectionLengthSeller D ρ) ≤ inner ρ := by
    intro ρ hρ
    set ℓ := sectionLengthSeller D ρ
    set b := buyerQuantile F ρ
    set S := {σ : ℝ | (ρ, σ) ∈ D}
    have hSm : MeasurableSet S := measurable_prodMk_left hD.measurable
    have hSsub : S ⊆ Ioo 0 1 := fun σ hσ => (hD.subset hσ).2
    have hgint : IntegrableOn (fun σ => gB F G (ρ, σ)) S := by
      haveI : IsFiniteMeasure (volume.restrict S) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hSsub) (by simp)⟩
      refine Integrable.mono' (integrable_const b)
        ((measurable_gB.comp measurable_prodMk_left).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' hSm).2 (ae_of_all _ fun σ hσ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (gB_nonneg _)]
      exact gB_le hF hG (p := (ρ, σ)) ⟨hρ, hSsub hσ⟩
    have hinnerS : inner ρ = ∫ σ in S, gB F G (ρ, σ) := by
      rw [hinner, ← integral_indicator hSm]
      rfl
    have hIooS : ∫ σ in Ioo 0 ℓ, gB F G (ρ, σ) ≤ inner ρ := by
      rw [hinnerS]
      exact setIntegral_mono_set hgint (ae_of_all _ fun _ => gB_nonneg _)
        (Filter.Eventually.of_forall (Ioo_subset_sectionS hD ρ))
    have hgintℓ : IntegrableOn (fun σ => gB F G (ρ, σ)) (Ioo 0 ℓ) :=
      hgint.mono_set (Ioo_subset_sectionS hD ρ)
    have hℓ1 : ℓ ≤ 1 := sectionLengthSeller_le_one D ρ
    unfold sellerSectionProfit
    rcases eq_empty_or_nonempty (Ico (0 : ℝ) ℓ) with he | hne
    · rw [he, image_empty, Real.sSup_empty]; exact hinner0 ρ
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    unfold sellerThresholdProfit
    split_ifs with hy0
    · exact hinner0 ρ
    have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hypos, lt_of_lt_of_le hy.2 hℓ1⟩
    obtain ⟨hψint, hcost⟩ := VV.cost_ge hG y hy1
    refine le_trans ?_ hIooS
    have hsub : Ioc 0 y ⊆ Ioo 0 ℓ := fun σ hσ => ⟨hσ.1, lt_of_le_of_lt hσ.2 hy.2⟩
    have hsub1 : Ioc 0 y ⊆ Ioo 0 1 := fun σ hσ => ⟨hσ.1, lt_of_le_of_lt hσ.2 hy1.2⟩
    have key : ∫ σ in Ioc 0 y, (b - (virtualCost G (sellerQuantile G σ)).toReal) ≤
        ∫ σ in Ioc 0 y, gB F G (ρ, σ) := by
      refine setIntegral_mono_on ((integrableOn_const (C := b) measure_Ioc_lt_top.ne).sub hψint) (hgintℓ.mono_set hsub)
        measurableSet_Ioc fun σ hσ => ?_
      have hnt := VV.virtualCost_quantile_ne_top hG σ (hsub1 hσ)
      have hle := VV.le_virtualCost hG (sellerQuantile G σ)
      have hne : virtualCost G (sellerQuantile G σ) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
      obtain ⟨r, hr⟩ : ∃ r : ℝ, virtualCost G (sellerQuantile G σ) = (r : EReal) :=
        ⟨_, (EReal.coe_toReal hnt hne).symm⟩
      unfold gB
      simp only
      have hm : (max (((b : ℝ) : EReal) - (r : EReal)) 0).toReal = max (b - r) 0 := by
        rw [← EReal.coe_sub, ← EReal.coe_zero, ← Monotone.map_max EReal.coe_strictMono.monotone,
          EReal.toReal_coe]
      rw [hr, hm, EReal.toReal_coe]; exact le_max_left _ _
    have hmono : ∫ σ in Ioc 0 y, gB F G (ρ, σ) ≤ ∫ σ in Ioo 0 ℓ, gB F G (ρ, σ) :=
      setIntegral_mono_set hgintℓ (ae_of_all _ fun _ => gB_nonneg _) (Filter.Eventually.of_forall hsub)
    have hcalc : ∫ σ in Ioc 0 y, (b - (virtualCost G (sellerQuantile G σ)).toReal) =
        y * b - (∫ σ in (0 : ℝ)..y, (virtualCost G (sellerQuantile G σ)).toReal) := by
      rw [integral_sub (integrableOn_const (C := b) measure_Ioc_lt_top.ne) hψint, intervalIntegral.integral_of_le hypos.le]
      simp [hypos.le]
    rw [hcalc] at key
    nlinarith [key, hmono, hcost]
  unfold benchmarkB
  by_cases hint : IntegrableOn (fun ρ => sellerSectionProfit (sellerQuantile G) (buyerQuantile F ρ)
      (sectionLengthSeller D ρ)) (Ioo 0 1)
  · calc ∫ ρ in Ioo (0 : ℝ) 1, sellerSectionProfit (sellerQuantile G) (buyerQuantile F ρ)
          (sectionLengthSeller D ρ)
        ≤ ∫ ρ in Ioo (0 : ℝ) 1, inner ρ :=
          setIntegral_mono_on hint hinnerI.integrableOn measurableSet_Ioo hsec
      _ ≤ ∫ ρ, inner ρ := setIntegral_le_integral hinnerI (ae_of_all _ hinner0)
      _ = _ := hRHS.symm
  · rw [integral_undef hint]; exact hRHS0
end MatchingGFT.TightE.Sect

end

section

open MeasureTheory Set
namespace MatchingGFT.TightE.Glue31
variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
theorem measurable_ereal_sub_coe {f : ℝ × ℝ → EReal} {g : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun p => f p - ((g p : ℝ) : EReal) := by
  have : (fun p => f p - ((g p : ℝ) : EReal)) = fun p => f p + (-((g p : ℝ) : EReal)) := by
    funext p; rw [sub_eq_add_neg]
  rw [this]
  exact hf.add (continuous_neg.measurable.comp (measurable_coe_real_ereal.comp hg))
theorem measurable_coe_sub_ereal {f : ℝ × ℝ → ℝ} {g : ℝ × ℝ → EReal} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun p => ((f p : ℝ) : EReal) - g p := by
  have : (fun p => ((f p : ℝ) : EReal) - g p) = fun p => ((f p : ℝ) : EReal) + (-(g p)) := by
    funext p; rw [sub_eq_add_neg]
  rw [this]
  exact (measurable_coe_real_ereal.comp hf).add (continuous_neg.measurable.comp hg)
noncomputable def hS (F : Measure ℝ) (v c : ℝ) : ℝ := (max (virtualValue F v - ((c : ℝ) : EReal)) 0).toReal
noncomputable def hB (G : Measure ℝ) (v c : ℝ) : ℝ := (max (((v : ℝ) : EReal) - virtualCost G c) 0).toReal
theorem hS_meas (F : Measure ℝ) : Measurable (Function.uncurry (hS F)) := by
  unfold hS
  have h1 : Measurable fun p : ℝ × ℝ => virtualValue F p.1 - ((p.2 : ℝ) : EReal) :=
    measurable_ereal_sub_coe ((VV.measurable_virtualValue F).comp measurable_fst) measurable_snd
  exact measurable_ereal_toReal.comp (h1.max measurable_const)
theorem hB_meas (G : Measure ℝ) : Measurable (Function.uncurry (hB G)) := by
  unfold hB
  have h1 : Measurable fun p : ℝ × ℝ => ((p.1 : ℝ) : EReal) - virtualCost G p.2 :=
    measurable_coe_sub_ereal measurable_fst ((VV.measurable_virtualCost G).comp measurable_snd)
  exact measurable_ereal_toReal.comp (h1.max measurable_const)
theorem ereal_pos_part_toReal_le {a : EReal} {x : ℝ} (ha : a ≤ (x : EReal)) :
    0 ≤ (max a 0).toReal ∧ (max a 0).toReal ≤ max x 0 := by
  have h0 : (0 : EReal) ≤ max a 0 := le_max_right _ _
  have hle : max a 0 ≤ ((max x 0 : ℝ) : EReal) := by
    apply max_le
    · exact ha.trans (by exact_mod_cast le_max_left x 0)
    · exact_mod_cast le_max_right x 0
  refine ⟨EReal.toReal_nonneg h0, ?_⟩
  have h1 := EReal.toReal_le_toReal hle (ne_bot_of_le_ne_bot (by simp) h0) (by simp)
  simpa using h1
theorem hS_bound {F : Measure ℝ} (hF : IsTypeLaw F) (v c : ℝ) : |hS F v c| ≤ |v| + |c| := by
  have ha : virtualValue F v - ((c : ℝ) : EReal) ≤ ((v - c : ℝ) : EReal) := by
    rw [EReal.coe_sub]; exact EReal.sub_le_sub (VV.virtualValue_le hF v) le_rfl
  obtain ⟨h0, h1⟩ := ereal_pos_part_toReal_le ha
  unfold hS
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  apply max_le
  · linarith [le_abs_self v, neg_abs_le c]
  · positivity
theorem hB_bound {G : Measure ℝ} (hG : IsTypeLaw G) (v c : ℝ) : |hB G v c| ≤ |v| + |c| := by
  have ha : ((v : ℝ) : EReal) - virtualCost G c ≤ ((v - c : ℝ) : EReal) := by
    rw [EReal.coe_sub]; exact EReal.sub_le_sub le_rfl (VV.le_virtualCost hG c)
  obtain ⟨h0, h1⟩ := ereal_pos_part_toReal_le ha
  unfold hB
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  apply max_le
  · linarith [le_abs_self v, neg_abs_le c]
  · positivity
theorem ae_pi_mem (I : Type*) [Fintype I] :
    ∀ᵐ x ∂(Measure.pi fun _ : I => volume.restrict (Ioo (0 : ℝ) 1)), ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  rw [ae_all_iff]
  intro i
  have hmp := measurePreserving_eval (fun _ : I => volume.restrict (Ioo (0 : ℝ) 1)) i
  have h1 : ∀ᵐ y ∂((Measure.pi fun _ : I => volume.restrict (Ioo (0 : ℝ) 1)).map (Function.eval i)),
      y ∈ Ioo (0 : ℝ) 1 := by
    rw [hmp.map_eq]; exact ae_restrict_mem measurableSet_Ioo
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1
theorem ae_rank_mem (B S : Type*) [Fintype B] [Fintype S] :
    ∀ᵐ ω ∂(rankMeasure B S), (∀ i, ω.1 i ∈ Ioo (0 : ℝ) 1) ∧ (∀ j, ω.2 j ∈ Ioo (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  have hA := ae_pi_mem B
  have hB' := ae_pi_mem S
  have h1 : ∀ᵐ ω ∂(rankMeasure B S), ∀ i, ω.1 i ∈ Ioo (0 : ℝ) 1 := by
    refine ae_of_ae_map (f := (Prod.fst : (B → ℝ) × (S → ℝ) → (B → ℝ)))
      (p := fun x : B → ℝ => ∀ i, x i ∈ Ioo (0 : ℝ) 1) measurable_fst.aemeasurable ?_
    unfold rankMeasure; rw [Measure.map_fst_prod]; simpa using hA
  have h2 : ∀ᵐ ω ∂(rankMeasure B S), ∀ j, ω.2 j ∈ Ioo (0 : ℝ) 1 := by
    refine ae_of_ae_map (f := (Prod.snd : (B → ℝ) × (S → ℝ) → (S → ℝ)))
      (p := fun x : S → ℝ => ∀ j, x j ∈ Ioo (0 : ℝ) 1) measurable_snd.aemeasurable ?_
    unfold rankMeasure; rw [Measure.map_snd_prod]; simpa using hB'
  exact h1.and h2
theorem sub_bound (v c : ℝ) : |(fun v c : ℝ => v - c) v c| ≤ |v| + |c| := by
  simpa using abs_sub v c
theorem sub_meas : Measurable (Function.uncurry fun v c : ℝ => v - c) := by
  have : (Function.uncurry fun v c : ℝ => v - c) = fun p : ℝ × ℝ => p.1 - p.2 := by
    funext p; rfl
  rw [this]; exact measurable_fst.sub measurable_snd
theorem edge_bound (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (e : B × S) (he : e ∈ m.edges) :
    ∫ ω, (∫ p in edgeRegion m rank e ω,
        (buyerQuantile (m.buyerLaw e.1) p.1 - sellerQuantile (m.sellerLaw e.2) p.2)) ∂rankMeasure B S ≤
      (Real.exp 1 / 2) *
        (∫ t, (if e ∈ firstBest m rank t then hS (m.buyerLaw e.1) (t.1 e.1) (t.2 e.2) else 0)
            ∂typeMeasure m +
          ∫ t, (if e ∈ firstBest m rank t then hB (m.sellerLaw e.2) (t.1 e.1) (t.2 e.2) else 0)
            ∂typeMeasure m) := by
  have hF := hm.buyerLaw_valid e.1
  have hG := hm.sellerLaw_valid e.2
  obtain ⟨iS, eS⟩ := Decomp.region_integral m rank hm hrank e he (hS (m.buyerLaw e.1)) (hS_meas _)
    (hS_bound hF)
  obtain ⟨iB, eB⟩ := Decomp.region_integral m rank hm hrank e he (hB (m.sellerLaw e.2)) (hB_meas _)
    (hB_bound hG)
  obtain ⟨iG, -⟩ := Decomp.region_integral m rank hm hrank e he (fun v c : ℝ => v - c) sub_meas
    sub_bound
  rw [← eS, ← eB, ← integral_add iS iB, ← integral_const_mul]
  refine integral_mono_ae iG ((iS.add iB).const_mul _) ?_
  have hP := Decomp.prop_3_2 m rank hm hrank
  filter_upwards [ae_rank_mem B S] with ω hω
  obtain ⟨hD, hgft⟩ := hP.1 e he ω hω.1 hω.2
  have hQB := Bridge.buyerQuantile_std hF
  have hQS := Bridge.sellerQuantile_std hG
  have hmono : MonotoneOn (sellerQuantile (m.sellerLaw e.2)) (Ioo 0 1) := by
    intro a ha b hb hab
    have := hQS.anti ha hb hab
    simpa using this
  have hQSint : IntegrableOn (sellerQuantile (m.sellerLaw e.2)) (Ioo 0 1) := by
    simpa using hQS.int.neg
  have h35 := Local.theorem_3_5' (buyerQuantile (m.buyerLaw e.1)) (sellerQuantile (m.sellerLaw e.2))
    (Bridge.buyerQuantile_nonneg hF) (Bridge.sellerQuantile_nonneg hG) hQB.anti hmono hQB.int hQSint
    _ hD hgft
  have hs := Sect.benchmarkS_le hF hG _ hD
  have hb := Sect.benchmarkB_le hF hG _ hD
  refine h35.trans ?_
  have he2 : 0 ≤ Real.exp 1 / 2 := by positivity
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) he2
  · exact hs
  · exact hb
theorem sum_ite_eq_sum (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (t : Profile B S) (f : B × S → ℝ) :
    ∑ e ∈ m.edges, (if e ∈ firstBest m rank t then f e else 0) = ∑ e ∈ firstBest m rank t, f e := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  intro he
  exact Comb.family_subset_edges m hm ((Comb.tbm_spec m rank hm hrank _).1) he
theorem measurableSet_mem_firstBest (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (e : B × S) : MeasurableSet {t | e ∈ firstBest m rank t} := by
  classical
  have : {t | e ∈ firstBest m rank t} =
      ⋃ M ∈ m.family.filter (fun M => e ∈ M), {t | firstBest m rank t = M} := by
    ext t
    simp only [ Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro h
      exact ⟨firstBest m rank t, ⟨(Comb.tbm_spec m rank hm hrank _).1, h⟩, rfl⟩
    · rintro ⟨M, ⟨-, hM⟩, hMt⟩; show e ∈ firstBest m rank t; rw [hMt]; exact hM
  rw [this]
  exact Finset.measurableSet_biUnion _ fun M _ => Meas.measurableSet_firstBest m rank hm hrank M
theorem measurable_pair (e : B × S) : Measurable fun t : Profile B S => (t.1 e.1, t.2 e.2) :=
  ((measurable_pi_apply e.1).comp measurable_fst).prodMk ((measurable_pi_apply e.2).comp measurable_snd)
theorem int_ite (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) (e : B × S) (h : ℝ → ℝ → ℝ) (hmeas : Measurable (Function.uncurry h))
    (hbound : ∀ v c, |h v c| ≤ |v| + |c|) :
    Integrable (fun t => if e ∈ firstBest m rank t then h (t.1 e.1) (t.2 e.2) else 0) (typeMeasure m) := by
  classical
  have hfb := measurableSet_mem_firstBest m hm rank hrank e
  have hdom : Integrable (fun t : Profile B S => |t.1 e.1| + |t.2 e.2|) (typeMeasure m) :=
    (Meas.integrable_buyer m hm e.1).abs.add (Meas.integrable_seller m hm e.2).abs
  have hm2 : Measurable fun t : Profile B S => h (t.1 e.1) (t.2 e.2) := by
    have := hmeas.comp (measurable_pair (B := B) (S := S) e)
    exact this
  refine hdom.mono' (Measurable.ite hfb hm2 measurable_const).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  split_ifs
  · simpa using hbound (t.1 e.1) (t.2 e.2)
  · simp only [norm_zero]; positivity
theorem fb_le (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) :
    firstBestValue m rank ≤
      (Real.exp 1 / 2) * (expectedGFT m (gsom m rank) + expectedGFT m (gbom m rank)) := by
  classical
  have hP := Decomp.prop_3_2 m rank hm hrank
  rw [hP.2]
  have hint : ∀ e ∈ m.edges,
      Integrable (fun t => if e ∈ firstBest m rank t then hS (m.buyerLaw e.1) (t.1 e.1) (t.2 e.2) else 0)
        (typeMeasure m) ∧
      Integrable (fun t => if e ∈ firstBest m rank t then hB (m.sellerLaw e.2) (t.1 e.1) (t.2 e.2) else 0)
        (typeMeasure m) := fun e _ =>
    ⟨int_ite m hm rank hrank e _ (hS_meas _) (hS_bound (hm.buyerLaw_valid e.1)),
     int_ite m hm rank hrank e _ (hB_meas _) (hB_bound (hm.sellerLaw_valid e.2))⟩
  calc ∑ e ∈ m.edges, ∫ ω, (∫ p in edgeRegion m rank e ω,
          (buyerQuantile (m.buyerLaw e.1) p.1 - sellerQuantile (m.sellerLaw e.2) p.2)) ∂rankMeasure B S
      ≤ ∑ e ∈ m.edges, (Real.exp 1 / 2) *
          (∫ t, (if e ∈ firstBest m rank t then hS (m.buyerLaw e.1) (t.1 e.1) (t.2 e.2) else 0)
              ∂typeMeasure m +
            ∫ t, (if e ∈ firstBest m rank t then hB (m.sellerLaw e.2) (t.1 e.1) (t.2 e.2) else 0)
              ∂typeMeasure m) :=
        Finset.sum_le_sum fun e he => edge_bound m hm rank hrank e he
    _ = (Real.exp 1 / 2) *
          (∫ t, ∑ e ∈ m.edges,
              (if e ∈ firstBest m rank t then hS (m.buyerLaw e.1) (t.1 e.1) (t.2 e.2) else 0)
              ∂typeMeasure m +
            ∫ t, ∑ e ∈ m.edges,
              (if e ∈ firstBest m rank t then hB (m.sellerLaw e.2) (t.1 e.1) (t.2 e.2) else 0)
              ∂typeMeasure m) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, integral_finsetSum _ (fun e he => (hint e he).1),
          integral_finsetSum _ (fun e he => (hint e he).2)]
    _ ≤ (Real.exp 1 / 2) * (expectedGFT m (gsom m rank) + expectedGFT m (gbom m rank)) := by
        have he2 : 0 ≤ Real.exp 1 / 2 := by positivity
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) he2
        · refine integral_mono (integrable_finsetSum _ fun e he => (hint e he).1)
            (Meas.integrable_gft_gsom m rank hm hrank) fun t => ?_
          rw [sum_ite_eq_sum m hm rank hrank t (fun e => hS (m.buyerLaw e.1) (t.1 e.1) (t.2 e.2))]
          exact Comb.gsom_gft_ge m rank hm hrank t (Comb.tbm_spec m rank hm hrank _).1
        · refine integral_mono (integrable_finsetSum _ fun e he => (hint e he).2)
            (Meas.integrable_gft_gbom m rank hm hrank) fun t => ?_
          rw [sum_ite_eq_sum m hm rank hrank t (fun e => hB (m.sellerLaw e.2) (t.1 e.1) (t.2 e.2))]
          exact Comb.gbom_gft_ge m rank hm hrank t (Comb.tbm_spec m rank hm hrank _).1
theorem theorem_3_1' (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ)
    (hrank : IsTieOrder m rank) :
    Integrable (fun t => gft (firstBest m rank t) t) (typeMeasure m) ∧
    Integrable (fun t => gft ((gsom m rank).alloc t) t) (typeMeasure m) ∧
    Integrable (fun t => gft ((gbom m rank).alloc t) t) (typeMeasure m) ∧
    (1 / Real.exp 1) * firstBestValue m rank ≤ groExpectedGFT m rank ∧
    IsDSIC (gro m rank) ∧ IsExPostIR (gro m rank) ∧ IsExAnteWBB m (gro m rank) := by
  refine ⟨Meas.integrable_gft_firstBest m rank hm hrank, Meas.integrable_gft_gsom m rank hm hrank,
    Meas.integrable_gft_gbom m rank hm hrank, ?_, (Incent.gro_dsic_ir m hm rank hrank).1,
    (Incent.gro_dsic_ir m hm rank hrank).2, WBB.gro_wbb m hm rank hrank⟩
  have h := fb_le m hm rank hrank
  have hgro : groExpectedGFT m rank =
      (1 / 2) * expectedGFT m (gsom m rank) + (1 / 2) * expectedGFT m (gbom m rank) := by
    simp [groExpectedGFT, coinAverage, gro]
  rw [hgro]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ he]
  nlinarith [h]
end MatchingGFT.TightE.Glue31

end

open MeasureTheory
open MatchingGFT.TightE
theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : m.IsValid) (rank : Finset (B × S) → ℕ) (hrank : IsTieOrder m rank) :
    Integrable (fun t => gft (firstBest m rank t) t) (typeMeasure m) ∧
    Integrable (fun t => gft ((gsom m rank).alloc t) t) (typeMeasure m) ∧
    Integrable (fun t => gft ((gbom m rank).alloc t) t) (typeMeasure m) ∧
    (1 / Real.exp 1) * firstBestValue m rank ≤ groExpectedGFT m rank ∧
    IsDSIC (gro m rank) ∧ IsExPostIR (gro m rank) ∧ IsExAnteWBB m (gro m rank) :=
  MatchingGFT.TightE.Glue31.theorem_3_1' m hm rank hrank

