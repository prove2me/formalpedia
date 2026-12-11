-- Prove2me | solution 1 for SharedBregman20261210.each_path_strictly_wins
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-12-10T20:47:43.973241+00:00
-- url     : https://prove2.me/submissions/bcbddb61-e762-4067-bf37-cdfba0dc6c00
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_14.hex_5e.Thm_SharedBregman20261210_four_path_certified_gaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open SharedBregman20261210

noncomputable section

private theorem path_pos (path : Path) {c u : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ domain) : 0 < pathCurvature path c u := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u < 1 := hu.2
  have hc0 : 0 ≤ c := hc.1
  have hc1 : c ≤ 1 := hc.2
  have hden : 0 < 1-u := sub_pos.mpr hu1
  cases path
  · change 0 < 1-c+c/(1-u)
    by_cases hc' : c = 0
    · simp [hc']
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hc1)
        (div_pos (lt_of_le_of_ne hc0 (Ne.symm hc')) hden)
  · change 0 < ((1 + Real.sqrt u)^(-c) + (1 - Real.sqrt u)^(-c)) / 2
    have hs0 := Real.sqrt_nonneg u
    have hs1 : Real.sqrt u < 1 := by
      nlinarith [Real.sq_sqrt hu0, sq_nonneg (Real.sqrt u - 1)]
    exact div_pos (add_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hs1) _)) (by norm_num)
  · exact Real.rpow_pos_of_pos hden _
  · change 0 < 1/(1-c*u)
    have hle : c*u ≤ u := by simpa using mul_le_mul_of_nonneg_right hc1 hu0
    exact one_div_pos.mpr (by linarith)

private theorem kernel_range {a u : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ domain) :
    0 ≤ kernel a u ∧ kernel a u ≤ 1/(1-u) := by
  have ha1 : a ≤ 1 := ha.2
  have hu1 : u < 1 := hu.2
  have hle : a*u ≤ u := by simpa using mul_le_mul_of_nonneg_right ha1 hu.1
  have hden : 0 < 1-a*u := by linarith
  change 0 ≤ a/(1-a*u) ∧ a/(1-a*u) ≤ 1/(1-u)
  refine ⟨div_nonneg ha.1 hden.le, (div_le_div_iff₀ hden (sub_pos.mpr hu1)).mpr ?_⟩
  linarith

private theorem loss_range {w u : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ domain) :
    0 ≤ fixedTwoScaleLoss w u ∧ fixedTwoScaleLoss w u ≤ 2 * entropyPenalty (1/2) u := by
  have ha := kernel_range (a := 1/20) (by constructor <;> norm_num) hu
  have hb := kernel_range (a := 999/1000) (by constructor <;> norm_num) hu
  have hw' : 0 ≤ 1-w := sub_nonneg.mpr hw.2
  refine ⟨add_nonneg (mul_nonneg hw' ha.1) (mul_nonneg hw.1 hb.1), ?_⟩
  calc
    fixedTwoScaleLoss w u ≤ (1-w)*(1/(1-u)) + w*(1/(1-u)) :=
      add_le_add (mul_le_mul_of_nonneg_left ha.2 hw') (mul_le_mul_of_nonneg_left hb.2 hw.1)
    _ = 2 * entropyPenalty (1/2) u := by unfold entropyPenalty; ring

private def score (w : ℝ) (path : Path) (c p u : ℝ) : ℝ :=
  |p*pathCurvature path c u - fixedTwoScaleLoss w u| /
    (p*pathCurvature path c u + entropyPenalty (1/2) u)

private theorem v_pos (path : Path) {c p u : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < p) (hu : u ∈ domain) : 0 < p*pathCurvature path c u :=
  mul_pos hp (path_pos path hc hu)

private theorem penalty_pos {u : ℝ} (hu : u ∈ domain) : 0 < entropyPenalty (1/2) u :=
  div_pos (by norm_num) (sub_pos.mpr hu.2)

private theorem score_nonneg (w : ℝ) (path : Path) {c p u : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p) (hu : u ∈ domain) : 0 ≤ score w path c p u :=
  div_nonneg (abs_nonneg _) (add_pos (v_pos path hc hp hu) (penalty_pos hu)).le

private theorem score_le_two {w c p u : ℝ} (path : Path) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p) (hu : u ∈ domain) : score w path c p u ≤ 2 := by
  have hv := v_pos path hc hp hu
  have hb := penalty_pos hu
  have hA := loss_range hw hu
  apply (div_le_iff₀ (add_pos hv hb)).mpr
  apply abs_le.mpr
  constructor <;> linarith [hA.1, hA.2]

private theorem score_compare (x y : ℝ) (path : Path) {c p u : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p) (hu : u ∈ domain) :
    score x path c p u ≤ score y path c p u + 2* |x-y| := by
  let v := p*pathCurvature path c u
  let B := entropyPenalty (1/2) u
  have hv : 0 < v := v_pos path hc hp hu
  have hb : 0 < B := penalty_pos hu
  have ha := kernel_range (a := 1/20) (by constructor <;> norm_num) hu
  have hb' := kernel_range (a := 999/1000) (by constructor <;> norm_num) hu
  have hker : |kernel (999/1000) u - kernel (1/20) u| ≤ 1/(1-u) := by
    apply abs_le.mpr
    constructor <;> linarith [ha.1, ha.2, hb'.1, hb'.2]
  have hdiff : |fixedTwoScaleLoss y u - fixedTwoScaleLoss x u| ≤ 2* |x-y| *(v+B) := by
    calc
      |fixedTwoScaleLoss y u - fixedTwoScaleLoss x u| =
          |y-x| * |kernel (999/1000) u - kernel (1/20) u| := by
        rw [← abs_mul]
        congr 1
        unfold fixedTwoScaleLoss
        ring
      _ ≤ |y-x| * (1/(1-u)) := mul_le_mul_of_nonneg_left hker (abs_nonneg _)
      _ = 2* |x-y| *B := by rw [abs_sub_comm y x]; unfold B entropyPenalty; ring
      _ ≤ 2* |x-y| *(v+B) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnum : |v-fixedTwoScaleLoss x u| ≤
      |v-fixedTwoScaleLoss y u| + 2* |x-y| *(v+B) := by
    calc
      |v-fixedTwoScaleLoss x u| =
          |(v-fixedTwoScaleLoss y u) + (fixedTwoScaleLoss y u-fixedTwoScaleLoss x u)| := by
        congr 1
        ring
      _ ≤ |v-fixedTwoScaleLoss y u| + |fixedTwoScaleLoss y u-fixedTwoScaleLoss x u| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) hdiff
  change |v-fixedTwoScaleLoss x u|/(v+B) ≤ |v-fixedTwoScaleLoss y u|/(v+B) + 2* |x-y|
  apply (div_le_iff₀ (add_pos hv hb)).mpr
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt (add_pos hv hb))]
  exact hnum

private theorem score_image_nonempty (w : ℝ) (path : Path) (c p : ℝ) :
    (score w path c p '' domain).Nonempty :=
  ⟨score w path c p 0, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩

private theorem score_image_bdd {w c p : ℝ} (path : Path) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p) : BddAbove (score w path c p '' domain) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact score_le_two path hw hc hp hu

private theorem rate_compare {x y c p : ℝ} (path : Path) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p) :
    pathRate (fixedTwoScaleLoss x) (entropyPenalty (1/2)) path c p ≤
      pathRate (fixedTwoScaleLoss y) (entropyPenalty (1/2)) path c p + 2* |x-y| := by
  change sSup (score x path c p '' domain) ≤ sSup (score y path c p '' domain) + 2* |x-y|
  refine csSup_le (score_image_nonempty x path c p) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact (score_compare x y path hc hp hu).trans
    (add_le_add (le_csSup (score_image_bdd path hy hc hp) ⟨u,hu,rfl⟩) (le_refl _))

private def feasibleRates (w : ℝ) (path : Path) : Set ℝ :=
  {R | ∃ c p : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ 0 < p ∧
    R = pathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) path c p}

private theorem feasible_nonempty (w : ℝ) (path : Path) : (feasibleRates w path).Nonempty :=
  ⟨_, 0,1,le_rfl,zero_le_one,zero_lt_one,rfl⟩

private theorem feasible_bdd {w : ℝ} (path : Path) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (feasibleRates w path) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c,p,hc0,hc1,hp,rfl⟩
  have hz : (0 : ℝ) ∈ domain := ⟨le_rfl, zero_lt_one⟩
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0,hc1⟩
  exact (score_nonneg w path hc hp hz).trans
    (le_csSup (score_image_bdd path hw hc hp) ⟨0,hz,rfl⟩)

private theorem optimum_compare {x y : ℝ} (path : Path) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    optimalPathRate (fixedTwoScaleLoss x) (entropyPenalty (1/2)) path ≤
      optimalPathRate (fixedTwoScaleLoss y) (entropyPenalty (1/2)) path + 2* |x-y| := by
  change sInf (feasibleRates x path) ≤ sInf (feasibleRates y path) + 2* |x-y|
  have h : sInf (feasibleRates x path) - 2* |x-y| ≤ sInf (feasibleRates y path) := by
    refine le_csInf (feasible_nonempty y path) ?_
    rintro _ ⟨c,p,hc0,hc1,hp,rfl⟩
    have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0,hc1⟩
    have hleft : sInf (feasibleRates x path) ≤
        pathRate (fixedTwoScaleLoss x) (entropyPenalty (1/2)) path c p :=
      csInf_le (feasible_bdd path hx) ⟨c,p,hc0,hc1,hp,rfl⟩
    linarith [rate_compare (x := x) path hy hc hp]
  linarith

private theorem interval_from_witness (path : Path) (w upper lower δ : ℝ)
    (hδ : 0 < δ) (hl : 0 < w-δ) (hr : w+δ < 1) (hgap : upper+4*δ < lower)
    (hwin : optimalPathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) path ≤ upper)
    (hlose : ∀ other : Path, other ≠ path →
      lower ≤ optimalPathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) other) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ x ∈ Set.Ioo l r, ∀ other : Path,
      other ≠ path → optimalPathRate (fixedTwoScaleLoss x) (entropyPenalty (1/2)) path <
        optimalPathRate (fixedTwoScaleLoss x) (entropyPenalty (1/2)) other := by
  refine ⟨w-δ,w+δ,hl,by linarith,hr,?_⟩
  intro x hx other hother
  have ha : w-δ < x := hx.1
  have hb : x < w+δ := hx.2
  have hdist : |x-w| < δ := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hdist' : |w-x| < δ := by rwa [abs_sub_comm]
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hw' : w ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  linarith [optimum_compare path hx' hw', optimum_compare other hw' hx', hlose other hother]

theorem solution (path : Path) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ w ∈ Set.Ioo l r, ∀ other : Path,
      other ≠ path →
        optimalPathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) path <
          optimalPathRate (fixedTwoScaleLoss w) (entropyPenalty (1/2)) other := by
  have bounds := four_path_certified_gaps path
  cases path
  · refine interval_from_witness .arithmetic (83/25000) (67/20000) (71/20000) (1/40000)
      ?_ ?_ ?_ ?_ bounds.1 bounds.2 <;> norm_num
  · refine interval_from_witness .power (303/10000) (119/10000) (127/10000) (1/10000)
      ?_ ?_ ?_ ?_ bounds.1 bounds.2 <;> norm_num
  · refine interval_from_witness .geometric (9/125) (57/2000) (289/10000) (1/20000)
      ?_ ?_ ?_ ?_ bounds.1 bounds.2 <;> norm_num
  · refine interval_from_witness .harmonic (99/100) (1/1000) (1/5) (1/200)
      ?_ ?_ ?_ ?_ bounds.1 bounds.2 <;> norm_num
