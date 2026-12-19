-- Prove2me | solution 1 for IndependentInfoPricing.Main.weighted_shielding
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:47.051171+00:00
-- url     : https://prove2.me/submissions/2d72feca-b5f6-449b-a734-a09289766311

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

private lemma prod_bernoulli (a u v : ι → ℝ) :
    (∑ S : Finset ι, wt a S * (∏ i, if i ∈ S then u i else v i)) =
      ∏ i, (a i * u i + (1-a i)*v i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [wt, ← Finset.prod_mul_distrib]
  have he : (∏ i, (if i ∈ S then a i else 1-a i) * (if i ∈ S then u i else v i)) =
      ∏ i, if i ∈ S then a i*u i else (1-a i)*v i := by
    exact Finset.prod_congr rfl fun i _ => by split <;> rfl
  rw [he, Finset.prod_ite]
  have h1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have h2 : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [h1,h2]

private lemma union_law (a : ι → ℝ) (F : Finset ι → ℝ) :
    cubeExpectation a (fun S => cubeExpectation a (fun T => F (S ∪ T))) =
      cubeExpectation (fun i => a i + (1-a i)*a i) F := by
  have mass (U : Finset ι) :
      (∑ S : Finset ι, wt a S * ∑ T : Finset ι, wt a T * (if S ∪ T = U then 1 else 0)) =
        wt (fun i => a i + (1-a i)*a i) U := by
    let u (i : ι) : ℝ := if i ∈ U then 1 else 0
    let v (i : ι) : ℝ := if i ∈ U then a i else 1-a i
    have sub (S : Finset ι) : (∑ T : Finset ι, wt a T * (if S ∪ T = U then 1 else 0)) =
        ∏ i, if i ∈ S then u i else v i := by
      let z (i : ι) := if i ∈ S then u i else 1-u i
      have ht (T : Finset ι) : (if S ∪ T = U then (1:ℝ) else 0) =
          ∏ i, if i ∈ T then u i else z i := by
        rw [← show (∏ i : ι, if (i ∈ S ∪ T ↔ i ∈ U) then (1:ℝ) else 0) =
            (if S ∪ T = U then 1 else 0) by
          rw [Finset.prod_boole]; simp only [Finset.mem_univ, forall_const, Finset.ext_iff]]
        exact Finset.prod_congr rfl fun i _ => by
          by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> by_cases hk : i ∈ U <;> simp [hi,hj,hk,u,z]
      simp_rw [ht]
      rw [prod_bernoulli]
      exact Finset.prod_congr rfl fun i _ => by
        by_cases hi : i ∈ S <;> by_cases hj : i ∈ U <;> simp [hi,hj,u,v,z] <;> ring
    simp_rw [sub]
    rw [prod_bernoulli, wt]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ U <;> simp [hi,u,v] <;> ring
  simp only [cube_eq]
  simp_rw [← mass]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun U S : Finset ι => wt a S * ∑ T : Finset ι, wt a T * ((if S ∪ T = U then 1 else 0) * F U))]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun U T : Finset ι => wt a T * ((if S ∪ T = U then 1 else 0) * F U))]
  simp [ite_mul, mul_ite]

private lemma tilt_bound (a m : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ i, (1-a i)*m i = 4)
    (F : Finset ι → ℝ) (hF : ∀ S, 0 ≤ F S) (hM : Monotone F)
    (hsub : NonmonotoneSubmod.Shared.Submodular F) :
    (∑ S : Finset ι, wt a S * F S * ∏ i, if i ∈ S then 1 else 1-m i/2) ≤
      Real.exp (-2) * (2 * cubeExpectation a F) := by
  let c (i : ι) := 1 - (1-a i)*m i/2
  let b (i : ι) := a i / c i
  let d (i : ι) := a i + (1-a i)*a i
  have hc (i : ι) : (1+a i)/2 ≤ c i := by
    unfold c
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr (ha i).2) (hm i).2]
  have hc0 (i : ι) : 0 < c i := by linarith [hc i, (ha i).1]
  have hd (i : ι) : d i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold d
    constructor
    · exact add_nonneg (ha i).1 (mul_nonneg (sub_nonneg.mpr (ha i).2) (ha i).1)
    · nlinarith [sq_nonneg (1-a i)]
  have hbd (i : ι) : b i ≤ d i := by
    apply (div_le_iff₀ (hc0 i)).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc i) (hd i).1)
    unfold d
    nlinarith [mul_nonneg (sq_nonneg (a i)) (sub_nonneg.mpr (ha i).2)]
  have hb (i : ι) : b i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (ha i).1 (hc0 i).le, (hbd i).trans (hd i).2⟩
  have union : cubeExpectation d F ≤ 2 * cubeExpectation a F := by
    unfold d
    rw [← union_law, two_mul]
    have add (S : Finset ι) : cubeExpectation a (fun T => F (S ∪ T)) ≤ F S + cubeExpectation a F := by
      have hconst : cubeExpectation a (fun _ => F S) = F S := by
        rw [cube_eq, ← Finset.sum_mul]
        have h := cube_one a
        simp only [cube_eq, mul_one] at h
        rw [h, one_mul]
      conv_rhs => lhs; rw [← hconst]
      rw [cube_eq, cube_eq, cube_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [hsub S T, hF (S ∩ T)]) (wt_nonneg ha T)
    calc
      _ ≤ ∑ S, wt a S * (F S + cubeExpectation a F) := by
        rw [cube_eq]
        exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (add S) (wt_nonneg ha S)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have h := cube_one a
        simp only [cube_eq, mul_one] at h
        rw [h, one_mul, ← cube_eq]
  have hprod : (∏ i, c i) ≤ Real.exp (-2) := by
    have h : ∑ i, -((1 - a i) * m i) / 2 = -2 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib, hsum]; norm_num
    rw [← h, Real.exp_sum]
    exact Finset.prod_le_prod (fun i _ => (hc0 i).le) fun i _ => by
      unfold c
      linarith [Real.add_one_le_exp (-((1 - a i) * m i) / 2)]
  calc
    _ = (∏ i, c i) * cubeExpectation b F := by
      rw [cube_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [mul_right_comm, ← mul_assoc, wt, wt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp only [if_pos hi, mul_one, b]
        field_simp [(hc0 i).ne']
      · simp only [if_neg hi, b, mul_sub, mul_one]
        have he : c i * (a i / c i) = a i := by field_simp [(hc0 i).ne']
        rw [he]; unfold c; ring
    _ ≤ _ := by
      have hn : 0 ≤ cubeExpectation b F := by
        rw [cube_eq]; exact Finset.sum_nonneg fun S _ => mul_nonneg (wt_nonneg hb S) (hF S)
      exact mul_le_mul hprod ((cube_mono b d hb hd hbd F hM).trans union) hn (Real.exp_pos _).le

private lemma prod_lower (u : ι → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (U : Finset ι) :
    1 - (∑ i ∈ U, u i) / 2 ≤ ∏ i ∈ U, (1-u i/2) := by
  induction U using Finset.induction_on with
  | empty => norm_num
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs : 0 ≤ ∑ i ∈ U, u i := Finset.sum_nonneg fun j _ => (hu j).1
    have hp : 0 ≤ 1 - u i / 2 := by linarith [(hu i).2]
    nlinarith [mul_le_mul_of_nonneg_left ih hp, mul_nonneg hs (hu i).1]

private lemma fail_bound (D : Marginals ι) (hD : nonnegativeLaws D) {t : ℝ} (ht : 0 < t)
    (u : ℝ → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ x : ℝ, 0 ≤ x → u x = min x t / t)
    (hm : Measurable u) (S : Finset ι) :
    1 - 2 * (∏ i, if i ∈ S then 1 else 1-(∫ x, u x ∂D i)/2) ≤
      (productLaw D).real {w | t ≤ ∑ i ∈ Finset.univ \ S, min (w i) t} := by
  have : ∀ i, IsProbabilityMeasure (D i) := hD.1
  let A := {w : Values ι | t ≤ ∑ i ∈ Finset.univ \ S, min (w i) t}
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  let g (i : ι) (x : ℝ) := if i ∈ S then (1:ℝ) else 1-u x/2
  have hg (i : ι) (x : ℝ) : g i x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold g
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · constructor <;> linarith [(hu x).1, (hu x).2]
  have hgm (i : ι) : Measurable (g i) := by
    unfold g; split_ifs <;> fun_prop
  have hprod (w : Values ι) : (∏ i, g i (w i)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun i _ => (hg i _).1,
     Finset.prod_le_one (fun i _ => (hg i _).1) (fun i _ => (hg i _).2)⟩
  have hgi : Integrable (fun w : Values ι => ∏ i, g i (w i)) (Measure.pi D) := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hprod w).1]; exact (hprod w).2
  have hae : ∀ᵐ w ∂Measure.pi D, ∀ i, 0 ≤ w i := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval D i).ae (show ∀ᵐ x ∂D i, 0 ≤ x by
      simpa [ae_iff, Set.Iio] using hD.2 i)
  have bound : (∫ w, Aᶜ.indicator (1 : Values ι → ℝ) w ∂Measure.pi D) ≤
      ∫ w, 2 * ∏ i, g i (w i) ∂Measure.pi D := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (Set.indicator_nonneg
      (fun _ _ => zero_le_one))) (hgi.const_mul 2)
    filter_upwards [hae] with w hw
    by_cases h : w ∈ Aᶜ
    · rw [Set.indicator_of_mem h]
      have hsum : (∑ i ∈ Finset.univ \ S, u (w i)) < 1 := by
        simp_rw [show ∀ i, u (w i) = min (w i) t / t from fun i => hu' _ (hw i)]
        rw [← Finset.sum_div, div_lt_one ht]
        exact lt_of_not_ge h
      have hfac : (∏ i, g i (w i)) = ∏ i ∈ Finset.univ \ S, (1 - u (w i)/2) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S) (f := fun i => g i (w i)),
          Finset.prod_eq_one (s := S) (f := fun i => g i (w i)) (fun i hi => by simp [g,hi]), mul_one]
        exact Finset.prod_congr rfl fun i hi => by simp [g, (Finset.mem_sdiff.mp hi).2]
      rw [hfac]
      linarith [prod_lower (fun i => u (w i)) (fun _ => hu _) (Finset.univ \ S)]
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (by norm_num) (hprod w).1
  have int (i : ι) : (∫ x, g i x ∂D i) = if i ∈ S then 1 else 1-(∫ x, u x ∂D i)/2 := by
    have hi : Integrable u (D i) := Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]; exact (hu x).2)
    by_cases h : i ∈ S
    · simp [g,h]
    simp only [g, if_neg h, integral_sub (integrable_const (1:ℝ)) (hi.div_const 2), integral_div]
    simp
  rw [integral_indicator_one hA.compl, measureReal_compl hA, integral_const_mul,
    integral_fintype_prod_eq_prod g] at bound
  simp_rw [int] at bound
  have h1 : (Measure.pi D).real Set.univ = 1 := by simp [measureReal_def]
  rw [h1] at bound
  change _ ≤ (Measure.pi D).real A
  linarith

theorem solution {Q : ℕ} (α : Fin Q → ℝ)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (D : Marginals (Fin Q)) (hD : nonnegativeLaws D)
    (t : ℝ) (ht : 0 < t)
    (hmean : (∑ i, ENNReal.ofReal (1 - α i) * cappedMean (D i) t) = ENNReal.ofReal (4 * t))
    (φ : Finset (Fin Q) → ℝ) (hφ : ∀ S, 0 ≤ φ S)
    (hm : Monotone φ) (hs : NonmonotoneSubmod.Shared.Submodular φ) :
    ENNReal.ofReal (1 - 4 * Real.exp (-2)) * ENNReal.ofReal (cubeExpectation α φ) ≤
      shieldingExpectation α D t φ := by
  have : ∀ i, IsProbabilityMeasure (D i) := hD.1
  let u (x : ℝ) := min (max x 0) t / t
  have hu (x : ℝ) : u x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_min (le_max_right _ _) ht.le) ht.le, (div_le_one ht).mpr (min_le_right _ _)⟩
  have hu' (x : ℝ) (hx : 0 ≤ x) : u x = min x t / t := by simp [u, max_eq_left hx]
  have hum : Measurable u := by unfold u; fun_prop
  let m (i : Fin Q) := ∫ x, u x ∂D i
  have hi (i : Fin Q) : Integrable u (D i) := Integrable.of_bound hum.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]; exact (hu x).2)
  have hb (i : Fin Q) : m i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg (fun x => (hu x).1), ?_⟩
    simpa using integral_mono (hi i) (integrable_const (1:ℝ)) (fun x => (hu x).2)
  have he (i : Fin Q) : cappedMean (D i) t = ENNReal.ofReal (t * m i) := by
    unfold m
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hi i).const_mul t)
      (Filter.Eventually.of_forall fun x => mul_nonneg ht.le (hu x).1)]
    apply lintegral_congr_ae
    have hae : ∀ᵐ x ∂D i, 0 ≤ x := by simpa [ae_iff, Set.Iio] using hD.2 i
    filter_upwards [hae] with x hx
    rw [hu' x hx, mul_div_cancel₀ _ ht.ne']
  have hsum : ∑ i, (1-α i)*m i = 4 := by
    have eq (i : Fin Q) : ENNReal.ofReal (1-α i) * cappedMean (D i) t =
        ENNReal.ofReal (((1-α i)*m i)*t) := by
      rw [he, ← ENNReal.ofReal_mul (sub_nonneg.mpr (hα i).2)]
      congr 1; ring
    simp_rw [eq] at hmean
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (hα i).2) (hb i).1) ht.le), ← Finset.sum_mul] at hmean
    exact mul_right_cancel₀ ht.ne' ((ENNReal.ofReal_eq_ofReal_iff (mul_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hα i).2) (hb i).1) ht.le)
      (by positivity)).mp hmean)
  let P (S : Finset (Fin Q)) := ∏ i, if i ∈ S then 1 else 1-m i/2
  let A (S : Finset (Fin Q)) := {w : Values (Fin Q) | t ≤ ∑ i ∈ Finset.univ \ S, min (w i) t}
  have htilt : (∑ S, wt α S * φ S * P S) ≤ Real.exp (-2) * (2 * cubeExpectation α φ) :=
    tilt_bound α m hα hb hsum φ hφ hm hs
  have hn (S : Finset (Fin Q)) := mul_nonneg (wt_nonneg hα S) (hφ S)
  have he0 : 0 ≤ cubeExpectation α φ := by rw [cube_eq]; exact Finset.sum_nonneg fun S _ => hn S
  rw [← ENNReal.ofReal_mul' he0, shieldingExpectation, Finset.powerset_univ]
  calc
    _ ≤ ENNReal.ofReal (∑ S, wt α S * φ S * (1-2*P S)) := by
      apply ENNReal.ofReal_le_ofReal
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← cube_eq]
      have eq : (∑ S, wt α S * φ S * (2 * P S)) = 2 * (∑ S, wt α S * φ S * P S) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
      rw [eq]; linarith
    _ ≤ ENNReal.ofReal (∑ S, wt α S * φ S * (Measure.pi D).real (A S)) := by
      apply ENNReal.ofReal_le_ofReal
      exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
        (fail_bound D hD ht u hu hu' hum S) (hn S)
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg (hn S) measureReal_nonneg)]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [ENNReal.ofReal_mul (hn S), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rfl
