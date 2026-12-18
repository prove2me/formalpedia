-- Prove2me | solution 1 for WinningLimitAverage.cyclicThresholdCommitteeExists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:22:46.760325+00:00
-- url     : https://prove2.me/submissions/8d28600c-6b7c-4414-af2b-7e1cc54a93e6

import Mathlib
import Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents
import Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold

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

theorem unifIcc_Ici {t : ℝ} (h0 : 0 ≤ t) :
    unifIcc (Set.Ici t) = ENNReal.ofReal (1 - t) := by
  rw [unifIcc, Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici t ∩ Set.Icc 0 1 = Set.Icc t 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]; constructor
    · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  rw [this, Real.volume_Icc]

instance isProbabilityMeasure_scoreMeasure (n m : ℕ) : IsProbabilityMeasure (scoreMeasure n m) := by
  unfold scoreMeasure; infer_instance

theorem scoreProb_le_one (n m : ℕ) (A : Set (ScoreMatrix n m)) : scoreProb n m A ≤ 1 := by
  unfold scoreProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem scoreProb_nonneg (n m : ℕ) (A : Set (ScoreMatrix n m)) : 0 ≤ scoreProb n m A :=
  ENNReal.toReal_nonneg

/-- `Pr[A] ≥ 1 − Pr[Aᶜ]` for an arbitrary (not necessarily measurable) set. -/
theorem one_sub_compl_le_scoreProb (n m : ℕ) (A : Set (ScoreMatrix n m)) :
    1 - (scoreMeasure n m Aᶜ).toReal ≤ scoreProb n m A := by
  set μ := scoreMeasure n m
  have hsum : (1 : ENNReal) ≤ μ A + μ Aᶜ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measure_union_le _ _
  have h1 : 1 ≤ (μ A).toReal + (μ Aᶜ).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsum
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at this
  unfold scoreProb; linarith

/-- Squeeze: if `Pr[Aᶜ] ≤ b m` eventually and `b m → 0`, then `Pr[A] → 1`. -/
theorem tendsto_scoreProb_one_of_compl_le {n : ℕ} (A : ∀ m, Set (ScoreMatrix n m)) (b : ℕ → ℝ)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (hle : ∀ᶠ m in Filter.atTop, (scoreMeasure n m (A m)ᶜ).toReal ≤ b m) :
    Filter.Tendsto (fun m => scoreProb n m (A m)) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun m => 1 - b m) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hle] with m hm
    linarith [one_sub_compl_le_scoreProb n m (A m)]
  · filter_upwards with m using scoreProb_le_one n m (A m)

end WinningLimitAverage

namespace WinningLimitAverage
open MeasureTheory Filter Topology

theorem card_voterGroup_le (n k : ℕ) (i : Fin k) :
    (voterGroup n k i).card ≤ ⌈(n : ℝ) / k⌉₊ := by
  set A := ⌈(i : ℝ) * n / k⌉₊
  set B := ⌈((i : ℝ) + 1) * n / k⌉₊
  have h1 : (voterGroup n k i).card ≤ (Finset.Ico A B).card := by
    apply Finset.card_le_card_of_injOn (fun v : Fin n => (v : ℕ))
    · intro v hv
      simp only [voterGroup, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
      simpa [A, B] using hv
    · intro a _ b _ h; exact Fin.ext h
  have h2 : B ≤ A + ⌈(n : ℝ) / k⌉₊ := by
    have : ((i : ℝ) + 1) * n / k = (i : ℝ) * n / k + (n : ℝ) / k := by ring
    simp only [B, A, this]
    exact Nat.ceil_add_le _ _
  rw [Nat.card_Ico] at h1
  omega

theorem cyclic_index_eq (k : ℕ) (i j : Fin k) :
    (((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat = ((i - j : Fin k) : ℕ) := by
  have hk : 0 < k := Fin.pos i
  rw [Fin.coe_sub]
  have hj := j.isLt
  have : ((i : ℤ) - (j : ℤ)) = (((i : ℕ) + (k - (j : ℕ)) : ℕ) : ℤ) + (-1) * (k : ℤ) := by
    push_cast [Nat.cast_sub hj.le]; ring
  rw [this, Int.add_mul_emod_self_right, ← Int.natCast_mod, Int.toNat_natCast]
  congr 1; omega

theorem sum_fin_sub (k : ℕ) : ∑ i : Fin k, ((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) =
    (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hs : ∑ i : Fin k, ((i : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) k]
    have := Finset.sum_range_id_mul_two k
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    have h' : ((∑ i ∈ Finset.range k, i : ℕ) : ℝ) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, this, Nat.cast_mul, Nat.cast_sub h]; simp
    push_cast at h'
    linarith
  have : ∑ i : Fin k, ((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) =
      ∑ i : Fin k, ((k : ℝ) - 1) - ∑ i : Fin k, ((i : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i; push_cast; ring
  rw [this, hs]; simp; ring

/-- `∏_{l=1}^k (1 − θ_l)^{⌈n/k⌉} = r/m`. -/
theorem prod_one_sub_theta (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hm : 0 < m) :
    ∏ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^ ⌈(n : ℝ) / k⌉₊ = r / m := by
  set d := ⌈(n : ℝ) / k⌉₊
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) < d := by
    have : 0 < (n : ℝ) / k := by positivity
    exact_mod_cast Nat.ceil_pos.2 this
  set L := Real.log r - Real.log m
  have hterm : ∀ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^ d =
      Real.exp (((k : ℝ) - (((i : ℕ) + 1 : ℕ) : ℝ)) * (2 * L / ((k : ℝ) * ((k : ℝ) - 1)))) := by
    intro i
    simp only [cyclicTheta, sub_sub_cancel]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  rw [Finset.prod_congr rfl (fun i _ => hterm i), ← Real.exp_sum, ← Finset.sum_mul, sum_fin_sub]
  have : (k : ℝ) * ((k : ℝ) - 1) / 2 * (2 * L / ((k : ℝ) * ((k : ℝ) - 1))) = L := by
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    field_simp
  rw [this, Real.exp_sub, Real.exp_log hr, Real.exp_log (by exact_mod_cast hm)]

theorem cyclicTheta_mem (n m k : ℕ) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r) (hrm : r < m) (l : ℕ)
    (hl : l ≤ k) : 0 ≤ cyclicTheta n m k r l ∧ cyclicTheta n m k r l ≤ 1 := by
  unfold cyclicTheta
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlR : (l : ℝ) ≤ k := by exact_mod_cast hl
  have hL : Real.log r - Real.log m ≤ 0 := by
    have := Real.log_lt_log hr hrm; linarith
  have h1 : 0 ≤ ((k : ℝ) - l) / ((k : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have h2 : 2 * (Real.log r - Real.log m) / n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  have h3 : 0 ≤ ((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ) := by positivity
  have hneg : ((k : ℝ) - l) / ((k : ℝ) - 1) * (2 * (Real.log r - Real.log m) / n) *
      (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
  constructor
  · have := Real.exp_le_one_iff.2 hneg; linarith
  · have := Real.exp_pos (((k : ℝ) - l) / ((k : ℝ) - 1) * (2 * (Real.log r - Real.log m) / n) *
      (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ))); linarith

/-- The column event "candidate `a` can serve as `c_j`". -/
def colGood (n m k : ℕ) (r : ℝ) (j : Fin k) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin k, ∀ v ∈ voterGroup n k i,
    cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1) ≤ x v}

theorem measurableSet_colGood (n m k : ℕ) (r : ℝ) (j : Fin k) :
    MeasurableSet (colGood n m k r j) := by
  have : colGood n m k r j = ⋂ i : Fin k, ⋂ v ∈ voterGroup n k i,
      {x : Fin n → ℝ | cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1) ≤ x v} := by
    ext x; simp [colGood]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.biInter (Finset.countable_toSet _) fun v _ => ?_
  exact measurableSet_le measurable_const (measurable_pi_apply v)

theorem colGood_prob_ge (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hrm : r < m) (j : Fin k) :
    ENNReal.ofReal (r / m) ≤ (Measure.pi fun _ : Fin n => unifIcc) (colGood n m k r j) := by
  have hm : 0 < m := by
    have : (0 : ℝ) < m := hr.trans hrm
    exact_mod_cast this
  have : NeZero k := ⟨by omega⟩
  set θ : Fin k → ℝ := fun i => cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1)
  have hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1 := by
    intro i
    apply cyclicTheta_mem n m k hk r hr hrm
    rw [cyclic_index_eq]; have := (i - j).isLt; omega
  set t : Fin n → ℝ := fun v => 1 - ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i),
    (1 - θ i)
  have hprod01 : ∀ v, 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i) ∧
      ∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i) ≤ 1 := by
    intro v
    exact ⟨Finset.prod_nonneg fun i _ => by linarith [(hθ i).2],
      Finset.prod_le_one (fun i _ => by linarith [(hθ i).2]) (fun i _ => by linarith [(hθ i).1])⟩
  set Bx := Set.univ.pi fun v => Set.Ici (t v)
  have hsub : Bx ⊆ colGood n m k r j := by
    intro x hx i v hv
    simp only [Bx, Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies] at hx
    have hle : ∏ i' ∈ Finset.univ.filter (fun i' => v ∈ voterGroup n k i'), (1 - θ i') ≤
        1 - θ i := by
      have hi : i ∈ Finset.univ.filter (fun i' => v ∈ voterGroup n k i') := by simp [hv]
      rw [← Finset.mul_prod_erase _ _ hi]
      have : ∏ i' ∈ (Finset.univ.filter (fun i' => v ∈ voterGroup n k i')).erase i,
          (1 - θ i') ≤ 1 :=
        Finset.prod_le_one (fun i _ => by linarith [(hθ i).2]) (fun i _ => by linarith [(hθ i).1])
      have h0 : 0 ≤ 1 - θ i := by linarith [(hθ i).2]
      nlinarith
    have := hx v
    show θ i ≤ x v
    simp only [t] at this
    linarith
  have hBx : (Measure.pi fun _ : Fin n => unifIcc) Bx =
      ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ (voterGroup n k i).card) := by
    rw [Measure.pi_pi]
    have : ∀ v, unifIcc (Set.Ici (t v)) =
        ENNReal.ofReal (∏ i ∈ Finset.univ.filter (fun i => v ∈ voterGroup n k i), (1 - θ i)) := by
      intro v
      rw [unifIcc_Ici (by simp only [t]; linarith [(hprod01 v).2])]
      simp [t]
    simp_rw [this]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => (hprod01 v).1)]
    congr 1
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun i => voterGroup n k i)]
    · simp [Finset.prod_const]
    · intro v i; simp
  calc ENNReal.ofReal (r / m)
      = ENNReal.ofReal (∏ i : Fin k, (1 - cyclicTheta n m k r ((i : ℕ) + 1)) ^
          ⌈(n : ℝ) / k⌉₊) := by rw [prod_one_sub_theta n m k hn hk r hr hm]
    _ = ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ ⌈(n : ℝ) / k⌉₊) := by
        congr 1
        refine (Fintype.prod_equiv (Equiv.addRight j) _ _ ?_)
        intro i
        simp only [θ, Equiv.coe_addRight, cyclic_index_eq, add_sub_cancel_right]
    _ ≤ ENNReal.ofReal (∏ i : Fin k, (1 - θ i) ^ (voterGroup n k i).card) := by
        apply ENNReal.ofReal_le_ofReal
        apply Finset.prod_le_prod
        · intro i _; exact pow_nonneg (by linarith [(hθ i).2]) _
        · intro i _
          exact pow_le_pow_of_le_one (by linarith [(hθ i).2]) (by linarith [(hθ i).1])
            (card_voterGroup_le n k i)
    _ = _ := hBx.symm
    _ ≤ _ := measure_mono hsub

theorem cyclic_compl_le (n m k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℝ) (hr : 0 < r)
    (hrm : r < m) :
    (scoreMeasure n m {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ).toReal
      ≤ k * Real.exp (-r) := by
  set ν := Measure.pi fun _ : Fin n => unifIcc
  have hsub : {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ ⊆
      ⋃ j : Fin k, {s : ScoreMatrix n m | ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} := by
    intro s hs
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, Set.mem_setOf_eq, Set.mem_compl_iff, not_forall,
      not_not] at hcon
    choose c hc using hcon
    exact hs ⟨c, fun i j v hv => hc j i v hv⟩
  have hj : ∀ j : Fin k, scoreMeasure n m {s : ScoreMatrix n m |
      ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} ≤ ENNReal.ofReal (Real.exp (-r)) := by
    intro j
    rw [scoreMeasure_forall_columns n m (fun _ => (colGood n m k r j)ᶜ)
      (fun _ => (measurableSet_colGood n m k r j).compl), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prob_compl_eq_one_sub (measurableSet_colGood n m k r j)]
    have hg := colGood_prob_ge n m k hn hk r hr hrm j
    have hm : (0 : ℝ) < m := hr.trans hrm
    calc (1 - ν (colGood n m k r j)) ^ m ≤ (1 - ENNReal.ofReal (r / m)) ^ m := by
          gcongr
      _ = ENNReal.ofReal ((1 - r / m) ^ m) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
            ENNReal.ofReal_pow (by rw [sub_nonneg, div_le_one hm]; exact hrm.le)]
      _ ≤ ENNReal.ofReal (Real.exp (-r)) :=
          ENNReal.ofReal_le_ofReal (Real.one_sub_div_pow_le_exp_neg hrm.le)
  have : scoreMeasure n m {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k r s c}ᶜ ≤
      k * ENNReal.ofReal (Real.exp (-r)) := by
    calc _ ≤ scoreMeasure n m (⋃ j : Fin k, {s : ScoreMatrix n m |
          ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ}) := measure_mono hsub
      _ ≤ ∑ j : Fin k, scoreMeasure n m {s : ScoreMatrix n m |
          ∀ a, (fun v => s v a) ∈ (colGood n m k r j)ᶜ} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin k, ENNReal.ofReal (Real.exp (-r)) := Finset.sum_le_sum fun j _ => hj j
      _ = k * ENNReal.ofReal (Real.exp (-r)) := by simp
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_natCast]
    at h2

theorem cyclicThresholdCommitteeExists_aux (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℕ → ℝ)
    (hr_lt : ∀ m : ℕ, r m < m) (hr : Tendsto r atTop atTop) :
    Tendsto (fun m : ℕ => scoreProb n m
      {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k (r m) s c}) atTop (𝓝 1) := by
  apply tendsto_scoreProb_one_of_compl_le _ (fun m => k * Real.exp (-r m))
  · have : Tendsto (fun m => Real.exp (-r m)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hr
    simpa using this.const_mul (k : ℝ)
  · filter_upwards [hr.eventually_gt_atTop 0] with m hm
    exact cyclic_compl_le n m k hn hk (r m) hm (hr_lt m)

end WinningLimitAverage

open WinningLimitAverage Filter Topology

theorem solution (n k : ℕ) (hn : 0 < n) (hk : 2 ≤ k) (r : ℕ → ℝ)
    (hr_lt : ∀ m : ℕ, r m < m) (hr : Tendsto r atTop atTop) :
    Tendsto (fun m : ℕ => scoreProb n m
      {s | ∃ c : Fin k → Fin m, IsCyclicThresholdCommittee n m k (r m) s c}) atTop (𝓝 1) :=
  cyclicThresholdCommitteeExists_aux n k hn hk r hr_lt hr
