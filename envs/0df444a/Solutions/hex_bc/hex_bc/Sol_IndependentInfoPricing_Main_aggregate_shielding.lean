-- Prove2me | solution 1 for IndependentInfoPricing.Main.aggregate_shielding
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:45.926782+00:00
-- url     : https://prove2.me/submissions/0d0db38d-aad9-4080-9698-8a3729a14ce9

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

private lemma cube_mono (a b : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hab : ∀ i, a i ≤ b i)
    (F : Finset ι → ℝ) (hm : Monotone F) : cubeExpectation a F ≤ cubeExpectation b F := by
  let p (U : Finset ι) (i : ι) := if i ∈ U then b i else a i
  have h (U : Finset ι) : cubeExpectation a F ≤ cubeExpectation (p U) F := by
    induction U using Finset.induction_on with
    | empty => simp [p]
    | @insert i U hi ih =>
      refine ih.trans ?_
      rw [split_cube _ _ i, split_cube (p (insert i U)) _ i]
      refine Finset.sum_le_sum fun S _ => ?_
      have he : (∏ j ∈ Finset.univ.erase i, if j ∈ S then p (insert i U) j else 1-p (insert i U) j) =
          ∏ j ∈ Finset.univ.erase i, if j ∈ S then p U j else 1-p U j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [p, (Finset.mem_erase.mp hj).1]
      rw [he]
      apply mul_le_mul_of_nonneg_left
      · simp only [p, Finset.mem_insert_self, ↓reduceIte, if_neg hi]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hab i))
          (sub_nonneg.mpr (hm (Finset.subset_insert i S)))]
      · refine Finset.prod_nonneg fun j _ => ?_
        have hp : p U j ∈ Set.Icc (0 : ℝ) 1 := by unfold p; split; exact hb j; exact ha j
        split
        · exact hp.1
        · exact sub_nonneg.mpr hp.2
  simpa [p] using h Finset.univ

private lemma fair_shield (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, 1 / 2 ≤ a i) (r : ι → ℝ≥0∞) :
    1 / 2 ≤ cubeExpectation a (fun S => if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0) := by
  let b (_ : ι) : ℝ := 1 / 2
  let F (S : Finset ι) : ℝ := if (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i then 1 else 0
  have hm : Monotone F := by
    intro S T hst
    unfold F
    have hsum : (∑ i ∈ S, r i) ≤ ∑ i ∈ T, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => bot_le
    split_ifs with h h' <;> norm_num
    exact h' (h.trans hsum)
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 := by norm_num [b]
  refine le_trans ?_ (cube_mono b a hb ha hf F hm)
  have hc : cubeExpectation b (fun S => F Sᶜ) = cubeExpectation b F := by
    simpa only [b, show (1:ℝ)-1/2 = 1/2 by norm_num] using complement_cube b F
  have hpair (S : Finset ι) : 1 ≤ F S + F Sᶜ := by
    have h : (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i ∨ (∑ i, r i) / 2 ≤ ∑ i ∈ Sᶜ, r i := by
      rcases le_total (∑ i ∈ S, r i) (∑ i ∈ Sᶜ, r i) with h | h
      · right
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add h le_rfl)
      · left
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_two]
        exact (Finset.sum_add_sum_compl S r).symm.le.trans (add_le_add le_rfl h)
    unfold F
    rcases h with h | h <;> rw [if_pos h] <;> split <;> norm_num
  have hp : cubeExpectation b (fun _ => 1) ≤ cubeExpectation b F + cubeExpectation b (fun S => F Sᶜ) := by
    rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun S _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpair S) (wt_nonneg hb S)
  rw [hc, cube_one] at hp
  linarith

theorem solution {m : ℕ} (W : Marginals (Fin m)) (hW : nonnegativeLaws W)
    (hhalf : ∀ i, HalfTail (W i)) :
    (1 / 2 : ℝ≥0∞) ≤ productLaw W {v | (∑ i, scalarRevenue (W i)) / 2 ≤ ENNReal.ofReal (∑ i, v i)} := by
  have : ∀ i, IsProbabilityMeasure (W i) := hW.1
  let r (i : Fin m) := scalarRevenue (W i)
  let A (i : Fin m) := {x : ℝ | r i ≤ ENNReal.ofReal x}
  have hm (i : Fin m) : MeasurableSet (A i) := measurableSet_le measurable_const measurable_id.ennreal_ofReal
  let p (i : Fin m) := (W i).real (A i)
  have hp (i : Fin m) : p i ∈ Set.Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩
  have hh (i : Fin m) : 1 / 2 ≤ p i := by
    have ht := ENNReal.toReal_mono (measure_ne_top (W i) _) (hhalf i)
    norm_num [ENNReal.toReal_div] at ht
    exact ht
  let B (S : Finset (Fin m)) := Set.univ.pi (fun i => if i ∈ S then A i else (A i)ᶜ)
  have hmB (S : Finset (Fin m)) : MeasurableSet (B S) := by
    refine MeasurableSet.pi (Set.to_countable _) (fun i _ => ?_)
    split; exact hm i; exact (hm i).compl
  have mem (v : Values (Fin m)) (S : Finset (Fin m)) (h : v ∈ B S) (i : Fin m) :
      i ∈ S ↔ v i ∈ A i := by
    have hi := h i (Set.mem_univ i)
    by_cases hmem : i ∈ S <;> simp [hmem] at hi ⊢ <;> exact hi
  have hprob (S : Finset (Fin m)) : (Measure.pi W).real (B S) = wt p S := by
    unfold B
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, p, measureReal_def]
    · rw [if_neg hi, if_neg hi, ← measureReal_def, measureReal_compl (hm i)]
      simp [p, measureReal_def]
  let T := Finset.univ.filter (fun S : Finset (Fin m) => (∑ i, r i) / 2 ≤ ∑ i ∈ S, r i)
  have hd : (↑T : Set (Finset (Fin m))).PairwiseDisjoint B := by
    intro S _ U _ hne
    exact Set.disjoint_left.mpr fun v hv hu => hne (Finset.ext fun i => (mem v S hv i).trans (mem v U hu i).symm)
  have hmass : 1 / 2 ≤ (Measure.pi W).real (⋃ S ∈ T, B S) := by
    rw [measureReal_biUnion_finset hd (fun S _ => hmB S)]
    simp only [hprob, T, Finset.sum_filter]
    simpa [cube_eq, mul_ite] using fair_shield p hp hh r
  have hae : ∀ᵐ v ∂Measure.pi W, ∀ i, 0 ≤ v i := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.quasiMeasurePreserving_eval W i).ae (show ∀ᵐ x ∂W i, 0 ≤ x by
      simpa [ae_iff, Set.Iio] using hW.2 i)
  refine le_trans ?_ (measure_mono_ae (μ := Measure.pi W) (s := ⋃ S ∈ T, B S) ?_)
  · apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
    norm_num [ENNReal.toReal_div]
    exact hmass
  filter_upwards [hae] with v hv hvB
  obtain ⟨S, hS, hvS⟩ := Set.mem_iUnion₂.mp hvB
  change (∑ i, r i) / 2 ≤ ENNReal.ofReal (∑ i, v i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hv i)]
  exact (Finset.mem_filter.mp hS).2.trans ((Finset.sum_le_sum fun i hi => show r i ≤ ENNReal.ofReal (v i) from (mem v S hvS i).mp hi).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => bot_le)))
