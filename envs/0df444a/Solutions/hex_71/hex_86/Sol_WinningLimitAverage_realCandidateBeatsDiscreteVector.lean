-- Prove2me | solution 1 for WinningLimitAverage.realCandidateBeatsDiscreteVector
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:19:10.854235+00:00
-- url     : https://prove2.me/submissions/c7cab0f2-1896-41ab-8462-36f864afb0c0

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents

namespace WinningLimitAverage
open MeasureTheory Filter Topology

instance isProbabilityMeasure_unifIcc : IsProbabilityMeasure unifIcc := by
  constructor; simp [unifIcc]

theorem unifIcc_Ioi {t : ℝ} (h0 : 0 ≤ t) :
    unifIcc (Set.Ioi t) = ENNReal.ofReal (1 - t) := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Ioi]
  have : Set.Ioi t ∩ Set.Icc 0 1 = Set.Ioc t 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Ioc]

theorem transpose_measurePreserving (n m : ℕ) :
    MeasurePreserving (fun s : ScoreMatrix n m => fun a v => s v a) (scoreMeasure n m)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => unifIcc) := by
  have h1 : scoreMeasure n m = (Measure.pi fun _ : Fin n × Fin m => unifIcc).map
      (MeasurableEquiv.curry (Fin n) (Fin m) ℝ) := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin m) => unifIcc)
    simp only [Measure.infinitePi_eq_pi] at this
    rw [scoreMeasure, ← this]
  have h2 : (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => unifIcc) =
      (Measure.pi fun _ : Fin m × Fin n => unifIcc).map
      (MeasurableEquiv.curry (Fin m) (Fin n) ℝ) := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin n) => unifIcc)
    simp only [Measure.infinitePi_eq_pi] at this
    rw [← this]
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm (Fin n) (Fin m)))
      (Measure.pi fun _ : Fin n × Fin m => unifIcc)
      (Measure.pi fun _ : Fin m × Fin n => unifIcc) :=
    measurePreserving_piCongrLeft (fun _ => unifIcc) (Equiv.prodComm (Fin n) (Fin m))
  refine ⟨by fun_prop, ?_⟩
  rw [h1, h2, Measure.map_map (by fun_prop) (by fun_prop), ← h3.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- Independence of the candidates' score columns. -/
theorem scoreMeasure_forall_columns (n m : ℕ) (E : Fin m → Set (Fin n → ℝ))
    (hE : ∀ a, MeasurableSet (E a)) :
    scoreMeasure n m {s | ∀ a, (fun v => s v a) ∈ E a} =
      ∏ a, (Measure.pi fun _ : Fin n => unifIcc) (E a) := by
  have hT := transpose_measurePreserving n m
  have : {s : ScoreMatrix n m | ∀ a, (fun v => s v a) ∈ E a} =
      (fun s : ScoreMatrix n m => fun a v => s v a) ⁻¹' (Set.univ.pi E) := by
    ext s; simp
  rw [this, hT.measure_preimage (MeasurableSet.univ_pi hE).nullMeasurableSet, Measure.pi_pi]

theorem measurableSet_of_lt_pattern {n : ℕ} (β : Fin n → ℝ) (Φ : (Fin n → Bool) → Prop) :
    MeasurableSet {x : Fin n → ℝ | Φ (fun v => decide (β v < x v))} := by
  have hf : Measurable (fun x : Fin n → ℝ => fun v => decide (β v < x v)) := by
    rw [measurable_pi_iff]
    intro v
    apply measurable_to_bool
    have h := measurableSet_lt (measurable_const (a := β v))
      (measurable_pi_apply (X := fun _ : Fin n => ℝ) v)
    convert h using 1
    ext x; simp
  exact hf (Set.to_countable _).measurableSet

theorem measurableSet_card_lt {n : ℕ} (β : Fin n → ℝ) (c : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < c} := by
  have h := measurableSet_of_lt_pattern β
    (fun b => ((Finset.univ.filter fun v => b v = true).card : ℝ) < c)
  have he : {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < c} =
      {x : Fin n → ℝ | (fun b => ((Finset.univ.filter fun v => b v = true).card : ℝ) < c)
        (fun v => decide (β v < x v))} := by
    ext x; simp
  rw [he]; exact h

/-- `(∏ u)^{(n-1)/n} ≤ ∏_{v ≠ v₀} u_v` when `u_{v₀}` is the minimum of the nonnegative `u`. -/
theorem rpow_prod_le_prod_erase_min {n : ℕ} (u : Fin n → ℝ) (hu0 : ∀ v, 0 ≤ u v)
    (v0 : Fin n) (hv0 : ∀ v, u v0 ≤ u v) :
    (∏ v, u v) ^ (((n : ℝ) - 1) / n) ≤ ∏ v ∈ Finset.univ.erase v0, u v := by
  have hn : 0 < n := Fin.pos v0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ v, u v with hP
  set Q := ∏ v ∈ Finset.univ.erase v0, u v with hQ
  have hPQ : P = u v0 * Q := (Finset.mul_prod_erase _ _ (Finset.mem_univ v0)).symm
  have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun v _ => hu0 v
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun v _ => hu0 v
  rcases hP0.lt_or_eq with hPpos | hPzero
  · have hu0pos : 0 < u v0 := by
      rcases (hu0 v0).lt_or_eq with h | h
      · exact h
      · rw [hPQ, ← h, zero_mul] at hPpos; exact absurd hPpos (lt_irrefl 0)
    have hpow : u v0 ^ n ≤ P := by
      have : ∏ _v : Fin n, u v0 ≤ P :=
        Finset.prod_le_prod (fun v _ => hu0 v0) (fun v _ => hv0 v)
      simpa [Finset.prod_const] using this
    have hroot : u v0 ≤ P ^ ((1 : ℝ) / n) := by
      have h1 : u v0 = (u v0 ^ n) ^ ((1 : ℝ) / n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0pos.le]
        field_simp
        simp
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hpow (by positivity)
    have hexp : ((n : ℝ) - 1) / n = 1 - 1 / n := by field_simp
    rw [hexp, Real.rpow_sub hPpos, Real.rpow_one]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hPpos _)]
    calc P = u v0 * Q := hPQ
      _ = Q * u v0 := mul_comm _ _
      _ ≤ Q * P ^ ((1 : ℝ) / n) := mul_le_mul_of_nonneg_left hroot hQ0
  · rw [← hPzero]
    rcases Nat.lt_or_ge 1 n with h2 | h1
    · rw [Real.zero_rpow]
      · exact hQ0
      · have : (1 : ℝ) < n := by exact_mod_cast h2
        exact (div_pos (by linarith) hnR).ne'
    · have : n = 1 := by omega
      subst this
      have : Finset.univ.erase v0 = (∅ : Finset (Fin 1)) := by
        ext v; simp [Fin.fin_one_eq_zero v, Fin.fin_one_eq_zero v0]
      simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero]
      rw [hQ, this, Finset.prod_empty]

/-- `0 ≤ 2 ln m / m ≤ 1`. -/
theorem dsBase_nonneg (m : ℕ) : 0 ≤ dsBase m := by
  unfold dsBase
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    have := Real.log_nonneg this
    positivity

theorem two_log_le (m : ℕ) : 2 * Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  have hm : (0 : ℝ) < m := by exact_mod_cast h
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have h1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hm.le] at h1
  have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  nlinarith [sq_nonneg (Real.sqrt m - 2)]

theorem dsBase_le_one (m : ℕ) : dsBase m ≤ 1 := by
  unfold dsBase
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have hm : (0 : ℝ) < m := by exact_mod_cast h
    rw [div_le_one hm]; exact two_log_le m

theorem one_sub_dsBase_pow_le (m : ℕ) (hm : 0 < m) :
    (1 - dsBase m) ^ m ≤ 1 / (m : ℝ) ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have := Real.one_sub_div_pow_le_exp_neg (n := m) (t := 2 * Real.log m) (two_log_le m)
  unfold dsBase
  refine this.trans (le_of_eq ?_)
  rw [Real.exp_neg, show 2 * Real.log m = Real.log ((m : ℝ) ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]

theorem dsLevel_mem (n m p : ℕ) : 0 ≤ dsLevel n m p ∧ dsLevel n m p ≤ 1 := by
  unfold dsLevel
  have h0 := dsBase_nonneg m
  have h1 := dsBase_le_one m
  have he : 0 ≤ ((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2) := by positivity
  constructor
  · have := Real.rpow_le_one h0 h1 he; linarith
  · have := Real.rpow_nonneg h0 (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2))
    linarith

/-- The per-vector estimate in the proof of Lemma 4.7. -/
theorem column_fail_prob_le (n : ℕ) (hn : 0 < n) (β : Fin n → ℝ)
    (hβ : ∀ v, 0 ≤ β v ∧ β v ≤ 1) :
    (Measure.pi fun _ : Fin n => unifIcc).real
      {x | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < n - 1} ≤
      1 - scoreSummary n β := by
  set ν := Measure.pi fun _ : Fin n => unifIcc
  set C := {x : Fin n → ℝ | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < n - 1}
  have hCm : MeasurableSet C := measurableSet_card_lt β _
  -- the maximiser of β
  obtain ⟨v0, -, hv0⟩ := Finset.exists_max_image Finset.univ β
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set D := Set.univ.pi fun v : Fin n => if v = v0 then Set.univ else Set.Ioi (β v)
  have hDC : D ⊆ Cᶜ := by
    intro x hx
    simp only [D, Set.mem_pi, Set.mem_univ, true_implies] at hx
    simp only [C, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
    have hsub : Finset.univ.erase v0 ⊆ Finset.univ.filter fun v => β v < x v := by
      intro v hv
      have hne := Finset.ne_of_mem_erase hv
      have := hx v
      simp only [hne, if_false, Set.mem_Ioi] at this
      simp [this]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← h1]; exact_mod_cast this
  have hDval : ν.real D = ∏ v ∈ Finset.univ.erase v0, (1 - β v) := by
    rw [measureReal_def, Measure.pi_pi]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v0)]
    simp only [↓reduceIte, measure_univ, one_mul]
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro v hv
    rw [if_neg (Finset.ne_of_mem_erase hv), unifIcc_Ioi (hβ v).1, ENNReal.toReal_ofReal]
    linarith [(hβ v).2]
  have hB : scoreSummary n β ≤ ∏ v ∈ Finset.univ.erase v0, (1 - β v) :=
    rpow_prod_le_prod_erase_min (fun v => 1 - β v) (fun v => by linarith [(hβ v).2]) v0
      (fun v => by linarith [hv0 v (Finset.mem_univ v)])
  have hcompl : ν.real C = 1 - ν.real Cᶜ := by
    rw [measureReal_compl hCm]; simp
  have hmono : ν.real D ≤ ν.real Cᶜ := measureReal_mono hDC
  rw [hcompl]; linarith

/-- Explicit bound behind Lemma 4.7: `Pr[A_R] ≥ 1 − (n²)^n / m²`. -/
theorem eventAR_prob_ge (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    1 - ((n ^ 2) ^ n : ℕ) / (m : ℝ) ^ 2 ≤ scoreProb n m (eventAR n m) := by
  set μ := scoreMeasure n m
  have : IsProbabilityMeasure μ := by unfold μ scoreMeasure; infer_instance
  have hn2 : 0 < n ^ 2 := by positivity
  set lev : (Fin n → Fin (n ^ 2)) → Fin n → ℝ := fun p v => dsLevel n m ((p v : ℕ) + 1)
  set C : (Fin n → ℝ) → Set (Fin n → ℝ) := fun β =>
    {x | ((Finset.univ.filter fun v => β v < x v).card : ℝ) < n - 1}
  set Bad : (Fin n → Fin (n ^ 2)) → Set (ScoreMatrix n m) := fun p =>
    {s | dsBase m < scoreSummary n (lev p) ∧ ∀ a, (fun v => s v a) ∈ C (lev p)}
  have hsub : (eventAR n m)ᶜ ⊆ ⋃ p, Bad p := by
    intro s hs
    simp only [eventAR, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_exists,
      not_le] at hs
    obtain ⟨β, hβ, hBβ, hall⟩ := hs
    -- write β = lev p
    have : ∀ v, ∃ q : Fin (n ^ 2), β v = dsLevel n m ((q : ℕ) + 1) := by
      intro v
      obtain ⟨p, hp1, hp2, hpv⟩ := hβ v
      exact ⟨⟨p - 1, by omega⟩, by rw [hpv]; congr 1; simp; omega⟩
    choose p hp using this
    have hβp : β = lev p := funext hp
    subst hβp
    exact Set.mem_iUnion.2 ⟨p, hBβ, fun a => hall a⟩
  have hbad : ∀ p, μ (Bad p) ≤ ENNReal.ofReal (1 / (m : ℝ) ^ 2) := by
    intro p
    by_cases hp : dsBase m < scoreSummary n (lev p)
    · have hset : Bad p = {s | ∀ a, (fun v => s v a) ∈ C (lev p)} := by
        ext s; simp [Bad, hp]
      have hlev : ∀ v, 0 ≤ lev p v ∧ lev p v ≤ 1 := fun v => dsLevel_mem _ _ _
      have hCm : MeasurableSet (C (lev p)) := measurableSet_card_lt _ _
      rw [hset, scoreMeasure_forall_columns n m (fun _ => C (lev p)) (fun _ => hCm),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hcol := column_fail_prob_le n hn (lev p) hlev
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      have hB1 : scoreSummary n (lev p) ≤ 1 := by
        unfold scoreSummary
        apply Real.rpow_le_one
        · exact Finset.prod_nonneg fun v _ => by linarith [(hlev v).2]
        · exact Finset.prod_le_one (fun v _ => by linarith [(hlev v).2])
            (fun v _ => by linarith [(hlev v).1])
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact div_nonneg (by linarith) (by linarith)
      calc ((Measure.pi fun _ : Fin n => unifIcc) (C (lev p))).toReal ^ m
          ≤ (1 - dsBase m) ^ m := by
            apply pow_le_pow_left₀ ENNReal.toReal_nonneg
            exact hcol.trans (by linarith)
        _ ≤ 1 / (m : ℝ) ^ 2 := one_sub_dsBase_pow_le m hm
    · have : Bad p = ∅ := by ext s; simp [Bad, hp]
      rw [this, measure_empty]; exact bot_le
  have hcompl_le : μ (eventAR n m)ᶜ ≤ ((n ^ 2) ^ n : ℕ) * ENNReal.ofReal (1 / (m : ℝ) ^ 2) := by
    calc μ (eventAR n m)ᶜ ≤ μ (⋃ p, Bad p) := measure_mono hsub
      _ ≤ ∑ p, μ (Bad p) := measure_iUnion_fintype_le μ Bad
      _ ≤ ∑ _p : Fin n → Fin (n ^ 2), ENNReal.ofReal (1 / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p _ => hbad p
      _ = ((n ^ 2) ^ n : ℕ) * ENNReal.ofReal (1 / (m : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
  have hsum : (1 : ENNReal) ≤ μ (eventAR n m) + μ (eventAR n m)ᶜ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (eventAR n m ∪ (eventAR n m)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
  have hcr : (μ (eventAR n m)ᶜ).toReal ≤ ((n ^ 2) ^ n : ℕ) / (m : ℝ) ^ 2 := by
    have := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hcompl_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast,
      ← div_eq_mul_one_div] at this
    exact this
  have h1 : 1 ≤ (μ (eventAR n m)).toReal + (μ (eventAR n m)ᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsum
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  unfold scoreProb
  linarith

theorem realCandidateBeatsDiscreteVector_aux (n : ℕ) (hn : 0 < n) :
    Tendsto (fun m : ℕ => scoreProb n m (eventAR n m)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun m : ℕ => 1 - ((n ^ 2) ^ n : ℕ) / (m : ℝ) ^ 2) atTop (𝓝 1) := by
    have : Tendsto (fun m : ℕ => ((n ^ 2) ^ n : ℕ) / (m : ℝ) ^ 2) atTop (𝓝 0) := by
      have h := tendsto_natCast_atTop_atTop (R := ℝ)
      have h2 : Tendsto (fun m : ℕ => (m : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).comp h
      exact h2.const_div_atTop _
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm using eventAR_prob_ge n m hn hm
  · filter_upwards with m
    unfold scoreProb
    have : IsProbabilityMeasure (scoreMeasure n m) := by unfold scoreMeasure; infer_instance
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

end WinningLimitAverage

open WinningLimitAverage Filter Topology

theorem solution (n : ℕ) (hn : 0 < n) :
    Tendsto (fun m : ℕ => WinningLimitAverage.scoreProb n m (WinningLimitAverage.eventAR n m))
      atTop (𝓝 1) :=
  realCandidateBeatsDiscreteVector_aux n hn
