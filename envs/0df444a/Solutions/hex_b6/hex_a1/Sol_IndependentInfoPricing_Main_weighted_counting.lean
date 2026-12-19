-- Prove2me | solution 1 for IndependentInfoPricing.Main.weighted_counting
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:45.969046+00:00
-- url     : https://prove2.me/submissions/c84743a0-5c02-4d0b-a1cf-1c9909299bf7

import Definitions.hex_17.hex_7d.Def_IndependentInfoPricing_Main_Analysis

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def wt (a : ι → ℝ) (S : Finset ι) := ∏ i, if i ∈ S then a i else 1-a i

private lemma wt_nonneg {a : ι → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) :
    0 ≤ wt a S := Finset.prod_nonneg fun i _ => by
  split
  · exact (ha i).1
  · exact sub_nonneg.mpr (ha i).2

private lemma cube_eq (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a F = ∑ S, wt a S * F S := by
  rw [cubeExpectation, Finset.powerset_univ]; rfl

private lemma cube_one (a : ι → ℝ) : cubeExpectation a (fun _ => 1) = 1 := by
  have h : (∏ i, (a i + (1-a i))) = 1 := by simp
  rw [Finset.prod_add] at h
  rw [cubeExpectation]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_one, Finset.prod_ite]
  have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h2 : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [h1, h2]

private lemma split_cube (a : ι → ℝ) (F : Finset ι → ℝ) (i : ι) :
    cubeExpectation a F = ∑ S : Finset ι with i ∉ S,
      (∏ j ∈ Finset.univ.erase i, if j ∈ S then a j else 1 - a j) *
        (a i * F (insert i S) + (1 - a i) * F S) := by
  rw [cube_eq, ← Finset.sum_filter_add_sum_filter_not _ (fun S => i ∈ S)]
  have eq : (∑ S : Finset ι with i ∈ S, wt a S * F S) =
      ∑ S : Finset ι with i ∉ S, wt a (insert i S) * F (insert i S) := by
    refine Finset.sum_bij' (fun S _ => S.erase i) (fun S _ => insert i S)
      (by simp) (by simp) ?_ ?_ ?_
    · exact fun S hS => Finset.insert_erase (Finset.mem_filter.mp hS).2
    · exact fun S hS => Finset.erase_insert (Finset.mem_filter.mp hS).2
    · intro S hS
      rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
  rw [eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hnot := (Finset.mem_filter.mp hS).2
  unfold wt
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul (Finset.univ : Finset ι) (fun j => if j ∈ S then a j else 1 - a j)
      (Finset.mem_univ i), if_pos (Finset.mem_insert_self _ _), if_neg hnot]
  have he : (∏ j ∈ Finset.univ.erase i, if j ∈ insert i S then a j else 1 - a j) =
      ∏ j ∈ Finset.univ.erase i, if j ∈ S then a j else 1 - a j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [he]
  ring

private lemma complement_cube (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation (fun i => 1 - a i) (fun S => F Sᶜ) = cubeExpectation a F := by
  rw [cube_eq, cube_eq]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro S _
  congr 1
  unfold wt
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]

private lemma sum_drop (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) (S : Finset ι)
    (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ S, b i * (φ S - φ (S.erase i))) ≤ φ S := by
  have telescope (T : Finset ι) (ht : T ⊆ S) :
      (∑ i ∈ T, (φ S - φ (S.erase i))) ≤ φ S - φ (S \ T) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      have hsub := Finset.insert_subset_iff.mp ht
      have hu : S.erase i ∪ (S \ T) = S := by
        ext j
        by_cases hji : j = i
        · simp [hji, hi]
        · simp [hji]; tauto
      have hn : S.erase i ∩ (S \ T) = S \ insert i T := by
        ext j; simp; tauto
      have h := hs (S.erase i) (S \ T)
      rw [hu, hn] at h
      rw [Finset.sum_insert hi]
      linarith [ih hsub.2]
  let T := S.filter fun i => φ (S.erase i) ≤ φ S
  have ht : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∑ i ∈ T, (φ S - φ (S.erase i)) := by
      unfold T
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact mul_le_of_le_one_left (sub_nonneg.mpr h) (hb i).2
      · exact mul_nonpos_of_nonneg_of_nonpos (hb i).1 (sub_nonpos.mpr (le_of_not_ge h))
    _ ≤ φ S := (telescope T ht).trans (sub_le_self _ (hφ _))

private lemma covariance (a w : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a (fun S => countPositive w S * F S) =
      (∑ i, w i * a i) * cubeExpectation a F +
      cubeExpectation a (fun S => ∑ i ∈ S, w i * (1-a i) * (F S - F (S.erase i))) := by
  have expand (G : Finset ι → ι → ℝ) :
      cubeExpectation a (fun S => ∑ i ∈ S, G S i) =
        ∑ i, cubeExpectation a (fun S => if i ∈ S then G S i else 0) := by
    simp only [cube_eq]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Finset ι)))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [countPositive, Finset.sum_mul]
  rw [expand (fun S i => w i * F S), expand (fun S i => w i * (1-a i) * (F S - F (S.erase i))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_cube _ _ i, split_cube a F i, split_cube _ _ i, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h := (Finset.mem_filter.mp hS).2
  simp only [Finset.mem_insert_self, ↓reduceIte, if_neg h, Finset.erase_insert h]
  ring

private lemma positive_mean (a w : ι → ℝ) :
    cubeExpectation a (countPositive w) = ∑ i, w i * a i := by
  have hz : cubeExpectation a (fun _ => 0) = 0 := by simp [cubeExpectation]
  simpa [cube_one, hz] using covariance a w (fun _ => 1)

private lemma count_bound (a w : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ)
    (C : Finset ι → ℝ) (hC : ∀ S, 0 ≤ C S) (hanti : Antitone C) :
    cubeExpectation a (fun S => (1 + countPositive w S) * C S * φ S) ≤
      (cubeExpectation a (countPositive w) + 2) * cubeExpectation a (fun S => C S * φ S) := by
  let F (S : Finset ι) := C S * φ S
  let b (i : ι) := w i * (1-a i)
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 := by
    have h := sub_nonneg.mpr (ha i).2
    exact ⟨mul_nonneg (hw i).1 h, (mul_le_of_le_one_right (hw i).1
      (sub_le_self _ (ha i).1)).trans (hw i).2⟩
  have point (S : Finset ι) : (∑ i ∈ S, b i * (F S - F (S.erase i))) ≤ F S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_drop φ hφ hs S b hb) (hC S))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm (C S)]
    apply mul_le_mul_of_nonneg_left _ (hb i).1
    unfold F
    rw [mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hanti (Finset.erase_subset _ _)) (hφ _)) _
  have err : cubeExpectation a (fun S => ∑ i ∈ S, b i * (F S - F (S.erase i))) ≤
      cubeExpectation a F := by
    rw [cube_eq, cube_eq]
    exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (point S) (wt_nonneg ha S)
  have expand : cubeExpectation a (fun S => (1 + countPositive w S) * C S * φ S) =
      cubeExpectation a F + cubeExpectation a (fun S => countPositive w S * F S) := by
    rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by unfold F; ring
  rw [expand, covariance, positive_mean]
  change _ ≤ _ * cubeExpectation a F
  unfold b at err
  linarith

private lemma count_one (a w : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (φ : Finset ι → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) :
    cubeExpectation a (fun S => (1 + countPositive w S) * φ S) ≤
      (cubeExpectation a (countPositive w) + 2) * cubeExpectation a φ := by
  simpa using count_bound a w ha hw φ hφ hs (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => le_rfl)

theorem solution {Q : ℕ} (α w w' : Fin Q → ℝ)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hw' : ∀ i, w' i ∈ Set.Icc (0 : ℝ) 1)
    (φ : Finset (Fin Q) → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hs : NonmonotoneSubmod.Shared.Submodular φ) :
    cubeExpectation α (fun S => (1 + countPositive w S) * φ S) ≤
      (cubeExpectation α (countPositive w) + 2) * cubeExpectation α φ ∧
    cubeExpectation α (fun S => (1 + countPositive w S) * (1 + countNegative w' S) * φ S) ≤
      (cubeExpectation α (countPositive w) + 2) * (cubeExpectation α (countNegative w') + 2) * cubeExpectation α φ := by
  refine ⟨count_one α w hα hw φ hφ hs, ?_⟩
  let C (S : Finset (Fin Q)) := 1 + countNegative w' S
  have hc (S : Finset (Fin Q)) : 0 ≤ C S :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hw' i).1)
  have hm : Antitone C := by
    intro S T h
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h) (fun i _ _ => (hw' i).1))
  refine le_trans (count_bound α w hα hw φ hφ hs C hc hm) ?_
  rw [mul_assoc]
  have hcnt : 0 ≤ cubeExpectation α (countPositive w) := by
    rw [positive_mean]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).1 (hα i).1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← complement_cube α (fun S => C S * φ S), ← complement_cube α (countNegative w'),
    ← complement_cube α φ]
  have hsub : NonmonotoneSubmod.Shared.Submodular (fun S => φ Sᶜ) := by
    intro S T
    simpa [Finset.compl_union, Finset.compl_inter, add_comm] using hs Sᶜ Tᶜ
  have hα' (i : Fin Q) : 1 - α i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hα i).2, sub_le_self _ (hα i).1⟩
  simp only [C, countNegative, ← Finset.compl_eq_univ_sdiff, compl_compl]
  exact count_one _ w' hα' hw' (fun S => φ Sᶜ) (fun _ => hφ _) hsub
