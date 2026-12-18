-- Prove2me | solution 1 for SelectionBiasReg.lemma_C_7
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:11:54.803823+00:00
-- url     : https://prove2.me/submissions/c0a4b4eb-e2b6-48d5-ab17-c303530d10fd

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory SelectionBiasReg

private lemma c4Q_eq_zero_of_not_mem {η : ℝ} {q : ℝ → ℝ} (hq : q ∈ c4Q η) {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) 1) : q t = 0 := by
  rcases hq with rfl | rfl
  · exact Set.indicator_of_notMem ht 1
  · have ht1 : t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h => ht ⟨h.1, by linarith [h.2]⟩
    have ht2 : t ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h => ht ⟨by linarith [h.1], h.2⟩
    rw [stepDensity, Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
    ring

private lemma c4Q_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {q : ℝ → ℝ} (hq : q ∈ c4Q η) (t : ℝ) :
    q t ≤ 1 / cMid η := by
  have hc : 0 < cMid η := by dsimp [cMid]; linarith
  have hc1 : cMid η < 1 := by dsimp [cMid]; linarith
  rcases hq with rfl | rfl
  · rw [unifDensity]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Pi.one_apply, le_div_iff₀ hc, one_mul]; exact hc1.le
    · rw [Set.indicator_of_notMem ht]; exact div_nonneg zero_le_one hc.le
  · dsimp [stepDensity]
    by_cases ht1 : t ∈ Set.Icc (0 : ℝ) (1 / 2)
    · have ht2 : t ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h => by linarith [ht1.2, h.1]
      rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2, Pi.one_apply, mul_one, mul_zero, add_zero]
      exact div_le_div_of_nonneg_right hη1.le hc.le
    · rw [Set.indicator_of_notMem ht1, mul_zero, zero_add]
      by_cases ht2 : t ∈ Set.Ioc (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_mem ht2, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem ht2, mul_zero]; exact div_nonneg zero_le_one hc.le

private lemma c4Q_nonneg {η : ℝ} (hη0 : 0 < η) {q : ℝ → ℝ} (hq : q ∈ c4Q η) (t : ℝ) : 0 ≤ q t := by
  have hc : 0 < cMid η := by dsimp [cMid]; linarith
  rcases hq with rfl | rfl
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  · dsimp [stepDensity]
    apply add_nonneg
    · exact mul_nonneg (div_nonneg hη0.le hc.le) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    · exact mul_nonneg (div_nonneg zero_le_one hc.le) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)

private lemma c4Q_measurable {η : ℝ} {q : ℝ → ℝ} (hq : q ∈ c4Q η) : Measurable q := by
  rcases hq with rfl | rfl
  · exact measurable_const.indicator measurableSet_Icc
  · exact (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).add
      (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))

private lemma indicator_shift_l1 {I : Set ℝ} {a b : ℝ} (hsub : I ⊆ Set.Icc a b)
    (hsup : Set.Ioo a b ⊆ I) (z z' : ℝ) :
    ∫⁻ y, ENNReal.ofReal |I.indicator (1 : ℝ → ℝ) (y - z) - I.indicator 1 (y - z')| ∂volume ≤
      ENNReal.ofReal (2 * |z - z'|) := by
  suffices h : ∀ u v : ℝ, u ≤ v →
      ∫⁻ y, ENNReal.ofReal |I.indicator (1 : ℝ → ℝ) (y - u) - I.indicator 1 (y - v)| ∂volume ≤
        ENNReal.ofReal (2 * (v - u)) by
    rcases le_total z z' with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact h z z' hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hsymm : ∀ y, |I.indicator (1 : ℝ → ℝ) (y - z) - I.indicator 1 (y - z')| =
          |I.indicator (1 : ℝ → ℝ) (y - z') - I.indicator 1 (y - z)| := fun y => abs_sub_comm _ _
      simp_rw [hsymm]
      exact h z' z hle
  intro u v huv
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · simp
  · let S := Set.Icc (a + u) (a + v) ∪ Set.Icc (b + u) (b + v)
    have hpt : ∀ y, ENNReal.ofReal |I.indicator (1 : ℝ → ℝ) (y - u) - I.indicator 1 (y - v)| ≤
        S.indicator (fun _ => (1 : ENNReal)) y := by
      intro y
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem hyS, ENNReal.ofReal_le_one]
        by_cases h1 : y - u ∈ I <;> by_cases h2 : y - v ∈ I <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2]
      · rw [Set.indicator_of_notMem hyS]
        have h1 : y ∉ Set.Icc (a + u) (a + v) := fun h => hyS (Or.inl h)
        have h2 : y ∉ Set.Icc (b + u) (b + v) := fun h => hyS (Or.inr h)
        have heq : I.indicator (1 : ℝ → ℝ) (y - u) = I.indicator 1 (y - v) := by
          by_cases huI : y - u ∈ I
          · have hvI : y - v ∈ I := by
              have hle_b : y - v < b := by linarith [(hsub huI).2]
              have hgt_a : a < y - v := by
                by_contra hle_a
                push Not at hle_a
                exact h1 ⟨by linarith [(hsub huI).1], by linarith⟩
              exact hsup ⟨hgt_a, hle_b⟩
            simp [Set.indicator_of_mem huI, Set.indicator_of_mem hvI]
          · have hvI : y - v ∉ I := by
              intro hvI
              have hgt_a : a < y - u := by linarith [(hsub hvI).1]
              have hlt_b : y - u < b := by
                by_contra hle_b
                push Not at hle_b
                exact h2 ⟨by linarith, by linarith [(hsub hvI).2]⟩
              exact huI (hsup ⟨hgt_a, hlt_b⟩)
            simp [Set.indicator_of_notMem huI, Set.indicator_of_notMem hvI]
        simp [heq]
    calc ∫⁻ y, ENNReal.ofReal |I.indicator (1 : ℝ → ℝ) (y - u) - I.indicator 1 (y - v)| ∂volume
        ≤ ∫⁻ y, S.indicator (fun _ => (1 : ENNReal)) y ∂volume := lintegral_mono hpt
      _ = volume S := lintegral_indicator_one (measurableSet_Icc.union measurableSet_Icc)
      _ ≤ volume (Set.Icc (a + u) (a + v)) + volume (Set.Icc (b + u) (b + v)) := measure_union_le _ _
      _ = ENNReal.ofReal (v - u) + ENNReal.ofReal (v - u) := by
          rw [Real.volume_Icc, Real.volume_Icc]
          congr 1 <;> congr 1 <;> ring
      _ = ENNReal.ofReal (2 * (v - u)) := by
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr huv) (sub_nonneg.mpr huv)]; congr 1; ring

theorem solution {d : ℕ} (Xs : Set (Rd d)) (η R B : ℝ) (f₀ : Xs → ℝ) (Dstar : Measure Xs)
    (hP : C4Params Xs η R B f₀ Dstar) :
    Assumption1 (c4F Xs B) {Dstar} (c4Q η) (Dstar.prod (unifOn (-(B * R)) (B * R + 1)))
      (cMid η / (2 * B * R + 1)) (6 / cMid η) := by
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have hR0 := hP.radius_nonneg
  have hB0 := hP.B_pos
  have hc0 : 0 < cMid η := by dsimp [cMid]; linarith
  have hc1 : cMid η < 1 := by dsimp [cMid]; linarith
  have hBR0 : 0 ≤ B * R := mul_nonneg hB0.le hR0
  let H : ℝ := 2 * B * R + 1
  have hH1 : 1 ≤ H := by dsimp [H]; linarith
  have hH0 : 0 < H := by linarith
  let μY : Measure ℝ := unifOn (-(B * R)) (B * R + 1)
  have hμY_prob : IsProbabilityMeasure μY := by
    constructor
    dsimp [μY, unifOn]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
        show B * R + 1 - -(B * R) = H by dsimp [H]; ring,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [one_div_mul_cancel hH0.ne', ENNReal.ofReal_one]
  have : IsProbabilityMeasure Dstar := hP.prob
  have hfst : (Dstar.prod μY).map Prod.fst = Dstar := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (Dstar.prod μY).map Prod.snd = μY := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- smooth_D
    intro ν hν A hA
    rw [Set.mem_singleton_iff] at hν
    rw [hν, hfst]
    have h1le : 1 ≤ 1 / (cMid η / H) := by
      rw [one_div_div, le_div_iff₀ hc0, one_mul]
      exact le_trans hc1.le hH1
    calc Dstar A = 1 * Dstar A := (one_mul _).symm
      _ ≤ ENNReal.ofReal (1 / (cMid η / H)) * Dstar A := by
          apply mul_le_mul_of_nonneg_right _ (bot_le)
          exact ENNReal.one_le_ofReal.mpr h1le
  · -- smooth_Q
    intro q hq A hA
    rw [hsnd]
    have hsub_Icc : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-(B * R)) (B * R + 1) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpt : ∀ y ∈ A, ENNReal.ofReal (q y) ≤
        ENNReal.ofReal (1 / (cMid η / H)) *
          (ENNReal.ofReal (1 / (B * R + 1 - -(B * R))) *
            (Set.Icc (-(B * R)) (B * R + 1)).indicator 1 y) := by
      intro y _
      by_cases hy : y ∈ Set.Icc (-(B * R)) (B * R + 1)
      · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one,
            ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hcalc : 1 / (cMid η / H) * (1 / (B * R + 1 - -(B * R))) = 1 / cMid η := by
          dsimp [H]
          have h1 : 2 * B * R + 1 ≠ 0 := hH0.ne'
          have h2 : B * R + 1 - -(B * R) = 2 * B * R + 1 := by ring
          rw [h2]; field_simp
        rw [hcalc]
        exact c4Q_le hη0 hη1 hq y
      · have hy01 : y ∉ Set.Icc (0 : ℝ) 1 := fun h => hy (hsub_Icc h)
        rw [c4Q_eq_zero_of_not_mem hq hy01, ENNReal.ofReal_zero]
        exact bot_le
    calc noiseLaw q A
        = ∫⁻ y in A, ENNReal.ofReal (q y) ∂volume := by
          rw [noiseLaw, withDensity_apply _ hA]
      _ ≤ ∫⁻ y in A, ENNReal.ofReal (1 / (cMid η / H)) *
            (ENNReal.ofReal (1 / (B * R + 1 - -(B * R))) *
              (Set.Icc (-(B * R)) (B * R + 1)).indicator 1 y) ∂volume :=
          setLIntegral_mono' hA hpt
      _ = ENNReal.ofReal (1 / (cMid η / H)) * μY A := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          dsimp [μY, unifOn]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          rw [Measure.restrict_apply hA,
              ← lintegral_indicator hA,
              ← lintegral_indicator_one (hA.inter measurableSet_Icc)]
          apply lintegral_congr; intro y
          by_cases hyA : y ∈ A <;> by_cases hyI : y ∈ Set.Icc (-(B * R)) (B * R + 1) <;>
            simp [hyA, hyI]
  · -- lipschitz_Q
    intro q hq z z'
    rcases hq with rfl | rfl
    · have h1 := indicator_shift_l1 (I := Set.Icc (0 : ℝ) 1) Set.Subset.rfl Set.Ioo_subset_Icc_self
        z z'
      refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [le_div_iff₀ hc0]
      linarith
    · have hpt : ∀ y, ENNReal.ofReal |stepDensity η (y - z) - stepDensity η (y - z')| ≤
          ENNReal.ofReal (η / cMid η) *
            ENNReal.ofReal |(Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z) -
              (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z')| +
          ENNReal.ofReal (1 / cMid η) *
            ENNReal.ofReal |(Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z) -
              (Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z')| := by
        intro y
        rw [← ENNReal.ofReal_mul (div_nonneg hη0.le hc0.le),
            ← ENNReal.ofReal_mul (div_nonneg zero_le_one hc0.le),
            ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hη0.le hc0.le) (abs_nonneg _))
              (mul_nonneg (div_nonneg zero_le_one hc0.le) (abs_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        dsimp [stepDensity]
        have htri : η / cMid η * (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z) +
              1 / cMid η * (Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z) -
              (η / cMid η * (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z') +
              1 / cMid η * (Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z')) =
            η / cMid η * ((Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z) -
                (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z')) +
              1 / cMid η * ((Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z) -
                (Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z')) := by ring
        rw [htri]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hη0.le hc0.le),
            abs_of_nonneg (div_nonneg zero_le_one hc0.le)]
      have h_int1 := indicator_shift_l1 (I := Set.Icc (0 : ℝ) (1 / 2)) Set.Subset.rfl
        Set.Ioo_subset_Icc_self z z'
      have h_int2 := indicator_shift_l1 (I := Set.Ioc (1 / 2 : ℝ) 1) Set.Ioc_subset_Icc_self
        Set.Ioo_subset_Ioc_self z z'
      calc ∫⁻ y, ENNReal.ofReal |stepDensity η (y - z) - stepDensity η (y - z')| ∂volume
          ≤ ∫⁻ y, (ENNReal.ofReal (η / cMid η) *
              ENNReal.ofReal |(Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z) -
                (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z')| +
            ENNReal.ofReal (1 / cMid η) *
              ENNReal.ofReal |(Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z) -
                (Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z')|) ∂volume := lintegral_mono hpt
        _ = ENNReal.ofReal (η / cMid η) *
              (∫⁻ y, ENNReal.ofReal |(Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z) -
                (Set.Icc (0 : ℝ) (1 / 2)).indicator 1 (y - z')| ∂volume) +
            ENNReal.ofReal (1 / cMid η) *
              (∫⁻ y, ENNReal.ofReal |(Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z) -
                (Set.Ioc (1 / 2 : ℝ) 1).indicator 1 (y - z')| ∂volume) := by
            rw [lintegral_add_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact (Measurable.const_mul (Measurable.ennreal_ofReal (by
              exact (Measurable.abs (((measurable_const.indicator measurableSet_Icc).comp
                (measurable_id.sub_const z)).sub ((measurable_const.indicator measurableSet_Icc).comp
                (measurable_id.sub_const z')))))) _)
        _ ≤ ENNReal.ofReal (η / cMid η) * ENNReal.ofReal (2 * |z - z'|) +
            ENNReal.ofReal (1 / cMid η) * ENNReal.ofReal (2 * |z - z'|) := by
            gcongr
        _ ≤ ENNReal.ofReal (6 / cMid η * |z - z'|) := by
            rw [← ENNReal.ofReal_mul (div_nonneg hη0.le hc0.le),
                ← ENNReal.ofReal_mul (div_nonneg zero_le_one hc0.le),
                ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hη0.le hc0.le) (by positivity))
                  (mul_nonneg (div_nonneg zero_le_one hc0.le) (by positivity))]
            apply ENNReal.ofReal_le_ofReal
            have hsum : η / cMid η * (2 * |z - z'|) + 1 / cMid η * (2 * |z - z'|) =
                (2 * η + 2) / cMid η * |z - z'| := by ring
            rw [hsum]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact div_le_div_of_nonneg_right (by linarith) hc0.le
  · -- smooth_P
    intro f hf ν hν q hq A hA
    rw [Set.mem_singleton_iff] at hν
    rw [hν]
    rcases hf with ⟨w, hw_norm, hw⟩
    have hf_meas : Measurable f := by
      have : f = fun x : Xs => inner ℝ w (x : Rd d) := funext hw
      rw [this]
      exact (innerSL ℝ w).continuous.measurable.comp measurable_subtype_coe
    have hΦ_meas : Measurable (fun p : Xs × ℝ => (p.1, f p.1 + p.2)) :=
      measurable_fst.prodMk ((hf_meas.comp measurable_fst).add measurable_snd)
    have hfx : ∀ x : Xs, |f x| ≤ B * R := fun x => by
      rw [hw x]
      calc |inner ℝ w (x : Rd d)| ≤ ‖w‖ * ‖(x : Rd d)‖ := abs_real_inner_le_norm w x
        _ ≤ B * R := mul_le_mul hw_norm (hP.norm_le x.1 x.2) (norm_nonneg _) hB0.le
    have hinner : ∀ x : Xs,
        (noiseLaw q) {t | (x, f x + t) ∈ A} ≤
          ENNReal.ofReal (1 / (cMid η / H) ^ 2) * μY {y | (x, y) ∈ A} := by
      intro x
      have hAx : MeasurableSet {y | (x, y) ∈ A} :=
        hA.preimage (measurable_const.prodMk measurable_id)
      have hAtx : MeasurableSet {t | (x, f x + t) ∈ A} :=
        hA.preimage (measurable_const.prodMk (measurable_const.add measurable_id))
      have h_eq : (noiseLaw q) {t | (x, f x + t) ∈ A} =
          ∫⁻ y in {y | (x, y) ∈ A}, ENNReal.ofReal (q (y - f x)) ∂volume := by
        rw [noiseLaw, withDensity_apply _ hAtx, ← lintegral_indicator hAtx]
        have h_sub : ∫⁻ t, ({t | (x, f x + t) ∈ A}).indicator (fun t => ENNReal.ofReal (q t)) t ∂volume =
            ∫⁻ y, ({y | (x, y) ∈ A}).indicator (fun y => ENNReal.ofReal (q (y - f x))) y ∂volume := by
          rw [← lintegral_sub_right_eq_self (fun y => ({y | (x, y) ∈ A}).indicator (fun y => ENNReal.ofReal (q (y - f x))) y) (-f x)]
          congr 1; ext t
          by_cases ht : (x, t + f x) ∈ A <;> simp [ht, add_comm]
        rw [h_sub, lintegral_indicator hAx]
      rw [h_eq]
      have hpt : ∀ y ∈ {y | (x, y) ∈ A},
          ENNReal.ofReal (q (y - f x)) ≤
            ENNReal.ofReal (1 / (cMid η / H) ^ 2) *
              (ENNReal.ofReal (1 / (B * R + 1 - -(B * R))) *
                (Set.Icc (-(B * R)) (B * R + 1)).indicator 1 y) := by
        intro y _
        by_cases hy : y ∈ Set.Icc (-(B * R)) (B * R + 1)
        · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one,
              ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hcalc : 1 / (cMid η / H) ^ 2 * (1 / (B * R + 1 - -(B * R))) = H / cMid η ^ 2 := by
            dsimp [H]
            have h1 : 2 * B * R + 1 ≠ 0 := hH0.ne'
            have h2 : B * R + 1 - -(B * R) = 2 * B * R + 1 := by ring
            rw [h2]; field_simp
          rw [hcalc]
          have hle1 : q (y - f x) ≤ 1 / cMid η := c4Q_le hη0 hη1 hq (y - f x)
          have hle2 : 1 / cMid η ≤ H / cMid η ^ 2 := by
            rw [div_le_div_iff₀ hc0 (sq_pos_of_pos hc0)]
            nlinarith
          exact le_trans hle1 hle2
        · have hy01 : y - f x ∉ Set.Icc (0 : ℝ) 1 := by
            intro h
            apply hy
            have hfx_bd := abs_le.mp (hfx x)
            exact ⟨by linarith [h.1, hfx_bd.1], by linarith [h.2, hfx_bd.2]⟩
          rw [c4Q_eq_zero_of_not_mem hq hy01, ENNReal.ofReal_zero]
          exact bot_le
      calc ∫⁻ y in {y | (x, y) ∈ A}, ENNReal.ofReal (q (y - f x)) ∂volume
          ≤ ∫⁻ y in {y | (x, y) ∈ A},
              ENNReal.ofReal (1 / (cMid η / H) ^ 2) *
                (ENNReal.ofReal (1 / (B * R + 1 - -(B * R))) *
                  (Set.Icc (-(B * R)) (B * R + 1)).indicator 1 y) ∂volume :=
            setLIntegral_mono' hAx hpt
        _ = ENNReal.ofReal (1 / (cMid η / H) ^ 2) * μY {y | (x, y) ∈ A} := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            dsimp [μY, unifOn]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                Measure.restrict_apply hAx,
                ← lintegral_indicator hAx,
                ← lintegral_indicator_one (hAx.inter measurableSet_Icc)]
            congr 1
            apply lintegral_congr; intro y
            by_cases hyA : y ∈ {y | (x, y) ∈ A} <;> by_cases hyI : y ∈ Set.Icc (-(B * R)) (B * R + 1) <;>
              simp [hyA, hyI]
    have : IsFiniteMeasure (noiseLaw q) := by
      refine ⟨?_⟩
      rw [noiseLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have h_le : ∀ t, ENNReal.ofReal (q t) ≤
          (Set.Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (1 / cMid η)) t := by
        intro t
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem ht]; exact ENNReal.ofReal_le_ofReal (c4Q_le hη0 hη1 hq t)
        · rw [Set.indicator_of_notMem ht, c4Q_eq_zero_of_not_mem hq ht, ENNReal.ofReal_zero]
      calc ∫⁻ t, ENNReal.ofReal (q t) ∂volume
          ≤ ∫⁻ t, (Set.Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (1 / cMid η)) t ∂volume :=
            lintegral_mono h_le
        _ = ENNReal.ofReal (1 / cMid η) * volume (Set.Icc (0 : ℝ) 1) := by
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])
    calc jointLaw f Dstar q A
        = (Dstar.prod (noiseLaw q)) ((fun p : Xs × ℝ => (p.1, f p.1 + p.2)) ⁻¹' A) :=
          Measure.map_apply hΦ_meas hA
      _ = ∫⁻ x, (noiseLaw q) {t | (x, f x + t) ∈ A} ∂Dstar := by
          rw [Measure.prod_apply (hA.preimage hΦ_meas)]
          rfl
      _ ≤ ∫⁻ x, ENNReal.ofReal (1 / (cMid η / H) ^ 2) * μY {y | (x, y) ∈ A} ∂Dstar :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (1 / (cMid η / H) ^ 2) * ∫⁻ x, μY {y | (x, y) ∈ A} ∂Dstar :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (1 / (cMid η / H) ^ 2) * (Dstar.prod μY) A := by
          rw [Measure.prod_apply hA]; rfl
