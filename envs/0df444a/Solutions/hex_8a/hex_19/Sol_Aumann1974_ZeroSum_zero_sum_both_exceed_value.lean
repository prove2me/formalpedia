-- Prove2me | solution 1 for Aumann1974.ZeroSum.zero_sum_both_exceed_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:04.226552+00:00
-- url     : https://prove2.me/submissions/0c936e07-24de-4974-ae8f-9f33cc3fe1cf

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_78.hex_85.Def_Aumann1974_ZeroSum_RandomizingStructure
import Definitions.hex_c5.hex_60.Def_Aumann1974_ZeroSum_Payoffs
import Theorems.hex_8e.hex_62.Thm_RiskFunctionals_Kusuoka_law_realization

open MeasureTheory


namespace Aumann1974.ZeroSum.AuxLyap

theorem greedy_round {ι κ : Type*} [DecidableEq ι] (a : ι → κ → ℝ) (K : Finset κ) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (s : Finset ι) :
    ∃ I ⊆ s, ∑ k ∈ K, (∑ i ∈ I, a i k - lam * ∑ i ∈ s, a i k) ^ 2 ≤
      ∑ i ∈ s, ∑ k ∈ K, (a i k) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨I, hIs, hI⟩ := ih
    set e : κ → ℝ := fun k => ∑ i ∈ I, a i k - lam * ∑ i ∈ s, a i k with he
    have hjI : j ∉ I := fun h => hj (hIs h)
    have hA : 0 ≤ ∑ k ∈ K, (a j k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have key : ∀ c : ℝ, ∑ k ∈ K, (e k + c * a j k) ^ 2 =
        ∑ k ∈ K, (e k) ^ 2 + 2 * c * ∑ k ∈ K, e k * a j k + c ^ 2 * ∑ k ∈ K, (a j k) ^ 2 := by
      intro c
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [Finset.sum_insert hj]
    by_cases hdot : ∑ k ∈ K, e k * a j k ≤ 0
    · refine ⟨insert j I, Finset.insert_subset_insert _ hIs, ?_⟩
      have h' : ∀ k, ∑ i ∈ insert j I, a i k - lam * ∑ i ∈ insert j s, a i k =
          e k + (1 - lam) * a j k := by
        intro k; rw [Finset.sum_insert hjI, Finset.sum_insert hj]; simp only [he]; ring
      simp_rw [h', key]
      have : (1 - lam) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · push Not at hdot
      refine ⟨I, hIs.trans (Finset.subset_insert _ _), ?_⟩
      have h' : ∀ k, ∑ i ∈ I, a i k - lam * ∑ i ∈ insert j s, a i k =
          e k + (-lam) * a j k := by
        intro k; rw [Finset.sum_insert hj]; simp only [he]; ring
      simp_rw [h', key]
      have : (-lam) ^ 2 ≤ 1 := by nlinarith
      nlinarith

theorem nonAtomicOn_add {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (μ ν : Measure[mΩ] Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : NonAtomicOn μ m) (hν : NonAtomicOn ν m) : NonAtomicOn (μ + ν) m := by
  intro A hA hpos
  rw [Measure.add_apply] at hpos
  rcases (show 0 < μ A ∨ 0 < ν A by
    by_contra h; push Not at h; simp_all) with h | h
  · obtain ⟨B, hB, hBA, h1, h2⟩ := hμ A hA h
    refine ⟨B, hB, hBA, ?_, ?_⟩
    · rw [Measure.add_apply]; exact lt_of_lt_of_le h1 le_self_add
    · rw [Measure.add_apply, Measure.add_apply]
      exact ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) h2 (measure_mono hBA)
  · obtain ⟨B, hB, hBA, h1, h2⟩ := hν A hA h
    refine ⟨B, hB, hBA, ?_, ?_⟩
    · rw [Measure.add_apply]; exact lt_of_lt_of_le h1 le_add_self
    · rw [Measure.add_apply, Measure.add_apply]
      exact ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) (measure_mono hBA) h2

theorem exists_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (hm : m ≤ mΩ) (ν : Measure[mΩ] Ω) [IsFiniteMeasure ν] (hν : NonAtomicOn ν m)
    (hν0 : ν Set.univ ≠ 0) :
    ∃ Y : Ω → ℝ, Measurable[m] Y ∧ ∀ S : Set ℝ, MeasurableSet S →
      ν (Y ⁻¹' S) = ν Set.univ * volume (S ∩ Set.Ico 0 1) := by
  set c : ENNReal := (ν Set.univ)⁻¹ with hc
  have hc0 : c ≠ 0 := by simp [hc, measure_ne_top]
  have hctop : c ≠ ⊤ := by simp [hc, hν0]
  let P : Measure[m] Ω := c • ν.trim hm
  have hPA : ∀ A, MeasurableSet[m] A → P A = c * ν A := by
    intro A hA
    simp only [P, Measure.smul_apply, smul_eq_mul]
    rw [trim_measurableSet_eq hm hA]
  haveI hPprob : @IsProbabilityMeasure Ω m P := by
    constructor
    rw [hPA _ (@MeasurableSet.univ Ω m), hc]
    exact ENNReal.inv_mul_cancel hν0 (measure_ne_top _ _)
  have hPna : @RiskFunctionals.Kusuoka.IsNonAtomic Ω m P := by
    rintro A ⟨hA, hpos, hall⟩
    rw [hPA A hA] at hpos
    have hνA : 0 < ν A := by
      rcases eq_or_ne (ν A) 0 with h | h
      · simp [h] at hpos
      · exact pos_iff_ne_zero.2 h
    obtain ⟨B, hB, hBA, h1, h2⟩ := hν A hA hνA
    rcases hall B hBA hB with h | h
    · rw [hPA A hA, hPA B hB] at h
      have := (ENNReal.mul_right_inj hc0 hctop).1 h
      exact (ne_of_lt h2) this
    · rw [hPA B hB] at h
      rcases mul_eq_zero.1 h with h | h
      · exact hc0 h
      · exact (ne_of_gt h1) h
  haveI : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩
  obtain ⟨Y, hY, hmap⟩ := @RiskFunctionals.Kusuoka.law_realization ℝ _ _ _ _ _
    (volume.restrict (Set.Ico (0:ℝ) 1)) _ Ω m P hPprob hPna
  refine ⟨Y, hY, fun S hS => ?_⟩
  have h1 : P (Y ⁻¹' S) = volume (S ∩ Set.Ico 0 1) := by
    rw [← Measure.restrict_apply hS, ← hmap, Measure.map_apply hY hS]
  rw [hPA _ (hY hS)] at h1
  rw [← h1, ← mul_assoc, hc, ENNReal.mul_inv_cancel hν0 (measure_ne_top _ _), one_mul]

theorem approx_scaling {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : MeasurableSpace Ω)
    (hm : m ≤ mΩ) (ν : Measure[mΩ] Ω) [IsFiniteMeasure ν] (hν : NonAtomicOn ν m) {n : ℕ}
    (μ : Fin n → Measure[mΩ] Ω) (hμ : ∀ k s, μ k s ≤ ν s) (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : Set Ω, MeasurableSet[m] A ∧
      ∀ k, |(μ k A).toReal - lam * (μ k Set.univ).toReal| ≤ ε := by
  have hμt : ∀ k s, μ k s ≠ ⊤ := fun k s => ne_top_of_le_ne_top (measure_ne_top ν s) (hμ k s)
  rcases eq_or_ne (ν Set.univ) 0 with hz | hz
  · refine ⟨∅, @MeasurableSet.empty Ω m, fun k => ?_⟩
    have : μ k Set.univ = 0 := le_antisymm (hz ▸ hμ k _) (zero_le)
    simp [this, hε.le]
  obtain ⟨Y, hY, hYS⟩ := exists_uniform m hm ν hν hz
  set V := (ν Set.univ).toReal with hVdef
  have hV : 0 < V := ENNReal.toReal_pos hz (measure_ne_top _ _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (n:ℝ) * V ^ 2 / ε ^ 2 < N := exists_nat_gt _
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set S : ℕ → Set ℝ := fun i => {y | y ∈ Set.Ico (0:ℝ) 1 ∧ ⌊y * N⌋₊ = i} with hSdef
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    measurableSet_Ico.inter ((measurable_id.mul_const _).nat_floor (measurableSet_singleton i))
  set piece : ℕ → Set Ω := fun i => Y ⁻¹' (S i) with hpdef
  have hpm : ∀ i, MeasurableSet[m] (piece i) := fun i => hY (hSm i)
  have hpm' : ∀ i, MeasurableSet[mΩ] (piece i) := fun i => hm _ (hpm i)
  have hdisj : ∀ i j, i ≠ j → Disjoint (piece i) (piece j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro ω ⟨-, hi⟩ ⟨-, hj⟩
    exact hij (hi.symm.trans hj)
  -- each piece is small
  have hsmall : ∀ i, ν (piece i) ≤ ν Set.univ * ENNReal.ofReal (1 / N) := by
    intro i
    rw [hYS _ (hSm i)]
    gcongr
    calc volume (S i ∩ Set.Ico 0 1) ≤ volume (Set.Icc ((i:ℝ) / N) ((i + 1) / N)) := by
          apply measure_mono
          rintro y ⟨⟨⟨hy0, hy1⟩, hfl⟩, -⟩
          have hyN : 0 ≤ y * N := by positivity
          have a1 : (i:ℝ) ≤ y * N := by rw [← hfl]; exact Nat.floor_le hyN
          have a2 : y * N < i + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one _
          constructor
          · rw [div_le_iff₀ hNpos]; exact a1
          · rw [le_div_iff₀ hNpos]; exact a2.le
      _ = ENNReal.ofReal (1 / N) := by
          rw [Real.volume_Icc]; congr 1; field_simp; ring
  -- the remainder is null
  have hZ : ν (Y ⁻¹' (Set.Ico (0:ℝ) 1)ᶜ) = 0 := by
    rw [hYS _ measurableSet_Ico.compl]; simp
  have hcover : Set.univ ⊆ (⋃ i ∈ Finset.range N, piece i) ∪ Y ⁻¹' (Set.Ico (0:ℝ) 1)ᶜ := by
    intro ω _
    by_cases h : Y ω ∈ Set.Ico (0:ℝ) 1
    · left
      refine Set.mem_biUnion (x := ⌊Y ω * N⌋₊) ?_ ⟨h, rfl⟩
      rw [Finset.coe_range, Set.mem_Iio]
      have : Y ω * N < N := by nlinarith [h.2]
      exact (Nat.floor_lt (by nlinarith [h.1])).2 (by exact_mod_cast this)
    · right; exact h
  have hpd : ∀ T : Finset ℕ, Set.PairwiseDisjoint (↑T) piece := fun T i _ j _ hij => hdisj i j hij
  have hsum : ∀ k (T : Finset ℕ), (μ k (⋃ i ∈ T, piece i)).toReal =
      ∑ i ∈ T, (μ k (piece i)).toReal := by
    intro k T
    rw [measure_biUnion_finset (hpd T) (fun i _ => hpm' i), ENNReal.toReal_sum]
    intro i _; exact hμt k _
  have huniv : ∀ k, (μ k Set.univ).toReal = ∑ i ∈ Finset.range N, (μ k (piece i)).toReal := by
    intro k
    rw [← hsum]
    congr 1
    apply le_antisymm _ (measure_mono (Set.subset_univ _))
    calc μ k Set.univ ≤ μ k ((⋃ i ∈ Finset.range N, piece i) ∪ Y ⁻¹' (Set.Ico (0:ℝ) 1)ᶜ) :=
          measure_mono hcover
      _ ≤ μ k (⋃ i ∈ Finset.range N, piece i) + μ k (Y ⁻¹' (Set.Ico (0:ℝ) 1)ᶜ) :=
          measure_union_le _ _
      _ = μ k (⋃ i ∈ Finset.range N, piece i) := by
          rw [le_antisymm ((hμ k _).trans hZ.le) (zero_le), add_zero]
  set a : ℕ → Fin n → ℝ := fun i k => (μ k (piece i)).toReal with hadef
  have ha0 : ∀ i k, 0 ≤ a i k := fun i k => ENNReal.toReal_nonneg
  have haδ : ∀ i k, a i k ≤ V * (1 / N) := by
    intro i k
    have := (hμ k (piece i)).trans (hsmall i)
    have h2 := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top, measure_ne_top]) this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  obtain ⟨I, hIs, hI⟩ := greedy_round a Finset.univ lam h0 h1 (Finset.range N)
  refine ⟨⋃ i ∈ I, piece i, Finset.measurableSet_biUnion I (fun i _ => hpm i), fun k => ?_⟩
  rw [hsum, huniv]
  have hbound : ∑ i ∈ Finset.range N, ∑ k : Fin n, (a i k) ^ 2 ≤ n * V ^ 2 / N := by
    calc ∑ i ∈ Finset.range N, ∑ k : Fin n, (a i k) ^ 2
        ≤ ∑ i ∈ Finset.range N, ∑ k : Fin n, (V * (1 / N)) * a i k := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro k _
          rw [sq]; exact mul_le_mul_of_nonneg_right (haδ i k) (ha0 i k)
      _ = (V * (1 / N)) * ∑ k : Fin n, (μ k Set.univ).toReal := by
          rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [huniv, Finset.mul_sum]
      _ ≤ (V * (1 / N)) * ∑ k : Fin n, V := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro k _
          exact ENNReal.toReal_mono (measure_ne_top _ _) (hμ k _)
      _ = n * V ^ 2 / N := by simp; field_simp
  have hlt : (n:ℝ) * V ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ (by positivity)] at hN; linarith
  have hk : (∑ i ∈ I, a i k - lam * ∑ i ∈ Finset.range N, a i k) ^ 2 < ε ^ 2 := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (hI.trans hbound) hlt)
    exact Finset.single_le_sum (f := fun k => (∑ i ∈ I, a i k - lam * ∑ i ∈ Finset.range N, a i k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  exact (abs_lt_of_sq_lt_sq hk hε.le).le

theorem real_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω} (p : Measure Ω) [IsProbabilityMeasure p]
    (A : Set Ω) : (p A).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem real_compl {Ω : Type*} {mΩ : MeasurableSpace Ω} (p : Measure Ω) [IsProbabilityMeasure p]
    (A : Set Ω) (hA : MeasurableSet A) : (p Aᶜ).toReal = 1 - (p A).toReal := by
  rw [prob_compl_eq_one_sub hA, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

theorem restrict_le_add {Ω : Type*} {mΩ : MeasurableSpace Ω} (p0 p1 : Measure Ω) (B : Set Ω) :
    (∀ s, p0.restrict B s ≤ (p0 + p1) s) ∧ (∀ s, p1.restrict B s ≤ (p0 + p1) s) := by
  constructor <;> intro s <;> rw [Measure.add_apply]
  · exact (Measure.le_iff'.1 Measure.restrict_le_self s).trans le_self_add
  · exact (Measure.le_iff'.1 Measure.restrict_le_self s).trans le_add_self

theorem bet_event_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} (m J : MeasurableSpace Ω)
    (hmJ : m ≤ J) (hJ : J ≤ mΩ) (p0 p1 : Measure[mΩ] Ω) [IsProbabilityMeasure p0]
    [IsProbabilityMeasure p1] (h0 : NonAtomicOn p0 m) (h1 : NonAtomicOn p1 m) (B : Set Ω)
    (hB : MeasurableSet[J] B) (hlt : (p1 B).toReal < (p0 B).toReal) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t < 1) :
    ∃ E : Set Ω, MeasurableSet[J] E ∧ t < (p0 E).toReal ∧ (p1 E).toReal < t := by
  have hm : m ≤ mΩ := hmJ.trans hJ
  have hBm : MeasurableSet[mΩ] B := hJ _ hB
  have hν := nonAtomicOn_add m p0 p1 h0 h1
  set β0 := (p0 B).toReal
  set β1 := (p1 B).toReal
  have hb0 : 0 ≤ β0 := ENNReal.toReal_nonneg
  have hb1 : 0 ≤ β1 := ENNReal.toReal_nonneg
  have hb0' : β0 ≤ 1 := real_le_one p0 B
  have hb1' : β1 ≤ 1 := real_le_one p1 B
  set d := min t (1 - t) with hd
  have hdpos : 0 < d := lt_min ht0 (by linarith)
  have hdt : d ≤ t := min_le_left _ _
  have hdt' : d ≤ 1 - t := min_le_right _ _
  set α' := t - d * (β0 + β1) / 2 with hα'
  set α := α' + d with hα
  set γ := d * (β0 - β1) / 2 with hγ
  have hγpos : 0 < γ := by rw [hγ]; nlinarith
  have hα'0 : 0 ≤ α' := by rw [hα']; nlinarith
  have hα'1 : α' ≤ 1 := by rw [hα']; nlinarith
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hα1 : α ≤ 1 := by rw [hα, hα']; nlinarith
  obtain ⟨hr0, hr1⟩ := restrict_le_add p0 p1 B
  obtain ⟨hs0, hs1⟩ := restrict_le_add p0 p1 Bᶜ
  obtain ⟨A, hA, hAe⟩ := approx_scaling m hm (p0 + p1) hν ![p0.restrict B, p1.restrict B]
    (by intro k s; fin_cases k; exacts [hr0 s, hr1 s]) α hα0 hα1 (γ / 3) (by linarith)
  obtain ⟨A', hA', hA'e⟩ := approx_scaling m hm (p0 + p1) hν ![p0.restrict Bᶜ, p1.restrict Bᶜ]
    (by intro k s; fin_cases k; exacts [hs0 s, hs1 s]) α' hα'0 hα'1 (γ / 3) (by linarith)
  have e0 := hAe 0
  have e1 := hAe 1
  have e0' := hA'e 0
  have e1' := hA'e 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Measure.restrict_apply_univ,
    Measure.restrict_apply (hm _ hA), Measure.restrict_apply (hm _ hA')] at e0 e1 e0' e1'
  rw [real_compl p0 B hBm] at e0'
  rw [real_compl p1 B hBm] at e1'
  refine ⟨(A ∩ B) ∪ (A' ∩ Bᶜ), ((hmJ _ hA).inter hB).union ((hmJ _ hA').inter hB.compl), ?_⟩
  have hdisj : Disjoint (A ∩ B) (A' ∩ Bᶜ) :=
    Set.disjoint_left.2 (fun ω h1 h2 => h2.2 h1.2)
  have hsplit : ∀ p : Measure[mΩ] Ω, [IsFiniteMeasure p] →
      (p ((A ∩ B) ∪ (A' ∩ Bᶜ))).toReal = (p (A ∩ B)).toReal + (p (A' ∩ Bᶜ)).toReal := by
    intro p _
    rw [measure_union hdisj ((hm _ hA').inter hBm.compl), ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [hsplit p0, hsplit p1]
  rw [abs_le] at e0 e1 e0' e1'
  constructor <;> nlinarith [e0.1, e0.2, e1.1, e1.2, e0'.1, e0'.2, e1'.1, e1'.2]

theorem bet_event {Ω : Type*} {mΩ : MeasurableSpace Ω} (m J : MeasurableSpace Ω)
    (hmJ : m ≤ J) (hJ : J ≤ mΩ) (p0 p1 : Measure[mΩ] Ω) [IsProbabilityMeasure p0]
    [IsProbabilityMeasure p1] (h0 : NonAtomicOn p0 m) (h1 : NonAtomicOn p1 m) (B : Set Ω)
    (hB : MeasurableSet[J] B) (hne : p0 B ≠ p1 B) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ E : Set Ω, MeasurableSet[J] E ∧ t < (p0 E).toReal ∧ (p1 E).toReal < t := by
  rcases lt_or_ge (p1 B).toReal (p0 B).toReal with h | h
  · exact bet_event_aux m J hmJ hJ p0 p1 h0 h1 B hB h t ht0 ht1
  · have h' : (p0 B).toReal < (p1 B).toReal := by
      rcases h.lt_or_eq with h | h
      · exact h
      · exact absurd ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
          (measure_ne_top _ _)).1 h) hne
    apply bet_event_aux m J hmJ hJ p0 p1 h0 h1 Bᶜ hB.compl _ t ht0 ht1
    rw [real_compl p0 B (hJ _ hB), real_compl p1 B (hJ _ hB)]; linarith

theorem mix_event {Ω : Type*} {mΩ : MeasurableSpace Ω} (m J : MeasurableSpace Ω)
    (hmJ : m ≤ J) (hJ : J ≤ mΩ) (p0 p1 : Measure[mΩ] Ω) [IsProbabilityMeasure p0]
    [IsProbabilityMeasure p1] (h0 : NonAtomicOn p0 m) (h1 : NonAtomicOn p1 m) (E : Set Ω)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set Ω, MeasurableSet[J] C ∧
      |(p0 (C ∩ E)).toReal - q * (p0 E).toReal| ≤ ε ∧
      |(p1 (C ∩ E)).toReal - q * (p1 E).toReal| ≤ ε ∧
      |(p0 (C ∩ Eᶜ)).toReal - q * (p0 Eᶜ).toReal| ≤ ε ∧
      |(p1 (C ∩ Eᶜ)).toReal - q * (p1 Eᶜ).toReal| ≤ ε := by
  have hm : m ≤ mΩ := hmJ.trans hJ
  have hν := nonAtomicOn_add m p0 p1 h0 h1
  obtain ⟨hr0, hr1⟩ := restrict_le_add p0 p1 E
  obtain ⟨hs0, hs1⟩ := restrict_le_add p0 p1 Eᶜ
  obtain ⟨C, hC, hCe⟩ := approx_scaling m hm (p0 + p1) hν
    ![p0.restrict E, p1.restrict E, p0.restrict Eᶜ, p1.restrict Eᶜ]
    (by intro k s; fin_cases k; exacts [hr0 s, hr1 s, hs0 s, hs1 s]) q hq0 hq1 ε hε
  have e0 := hCe 0
  have e1 := hCe 1
  have e2 := hCe 2
  have e3 := hCe 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Measure.restrict_apply_univ,
    Measure.restrict_apply (hm _ hC)] at e0 e1 e2 e3
  exact ⟨C, hmJ _ hC, e0, e1, e2, e3⟩

end Aumann1974.ZeroSum.AuxLyap


namespace Aumann1974.ZeroSum.AuxLyap

open Classical in
theorem isStrategy_ite {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*}
    (R : RandomizingStructure ι Ω mΩ) (i : ι) {T : Type*} (x y : T) (D : Set Ω)
    (hD : MeasurableSet[R.J i] D) :
    IsStrategy R i (fun ω => if ω ∈ D then x else y) := by
  intro a
  have : {ω | (if ω ∈ D then x else y) = a} =
      (D ∩ {_ω | x = a}) ∪ (Dᶜ ∩ {_ω | y = a}) := by
    ext ω; by_cases h : ω ∈ D <;> simp [h]
  rw [this]
  exact (hD.inter (MeasurableSet.const _)).union (hD.compl.inter (MeasurableSet.const _))

open Classical in
theorem integral_cells {Ω : Type*} {mΩ : MeasurableSpace Ω} (p : Measure Ω) [IsFiniteMeasure p]
    {S : Fin 2 → Type*} (f : (∀ i, S i) → ℝ) (ax ay : ∀ i, S i) (D : Fin 2 → Set Ω)
    (h0 : MeasurableSet (D 0)) (h1 : MeasurableSet (D 1)) :
    ∫ ω, f (fun j => if ω ∈ D j then ax j else ay j) ∂p =
      (p (D 0 ∩ D 1)).toReal * f ax +
      (p (D 0 ∩ (D 1)ᶜ)).toReal * f (fun j => if j = 0 then ax j else ay j) +
      (p ((D 0)ᶜ ∩ D 1)).toReal * f (fun j => if j = 0 then ay j else ax j) +
      (p ((D 0)ᶜ ∩ (D 1)ᶜ)).toReal * f ay := by
  have hpt : (fun ω => f (fun j => if ω ∈ D j then ax j else ay j)) =
      fun ω => (D 0 ∩ D 1).indicator (fun _ => f ax) ω +
        (D 0 ∩ (D 1)ᶜ).indicator (fun _ => f (fun j => if j = 0 then ax j else ay j)) ω +
        ((D 0)ᶜ ∩ D 1).indicator (fun _ => f (fun j => if j = 0 then ay j else ax j)) ω +
        ((D 0)ᶜ ∩ (D 1)ᶜ).indicator (fun _ => f ay) ω := by
    funext ω
    by_cases a0 : ω ∈ D 0 <;> by_cases a1 : ω ∈ D 1
    · simp only [Set.indicator, Set.mem_inter_iff, Set.mem_compl_iff, a0, a1]
      simp only [not_true, and_false, and_true, if_true, if_false, add_zero]
      congr 1; funext j; fin_cases j <;> simp [a0, a1]
    · simp only [Set.indicator, Set.mem_inter_iff, Set.mem_compl_iff, a0, a1]
      simp only [not_true, not_false_eq_true, and_false, and_true, if_true, if_false, add_zero, zero_add]
      congr 1; funext j; fin_cases j <;> simp [a0, a1]
    · simp only [Set.indicator, Set.mem_inter_iff, Set.mem_compl_iff, a0, a1]
      simp only [not_true, not_false_eq_true, and_false, and_true, if_true, if_false, add_zero, zero_add]
      congr 1; funext j; fin_cases j <;> simp [a0, a1]
    · simp only [Set.indicator, Set.mem_inter_iff, Set.mem_compl_iff, a0, a1]
      simp only [not_true, not_false_eq_true, and_false, and_true, if_true, if_false, add_zero, zero_add]
      congr 1; funext j; fin_cases j <;> simp [a0, a1]
  rw [hpt]
  have m1 := h0.inter h1
  have m2 := h0.inter h1.compl
  have m3 := h0.compl.inter h1
  have m4 := h0.compl.inter h1.compl
  rw [integral_add, integral_add, integral_add]
  · simp only [integral_indicator_const _ m1, integral_indicator_const _ m2,
      integral_indicator_const _ m3, integral_indicator_const _ m4, smul_eq_mul, measureReal_def]
  all_goals first
    | exact (integrable_const _).indicator (by assumption)
    | exact ((integrable_const _).indicator m1).add ((integrable_const _).indicator m2)
    | exact (((integrable_const _).indicator m1).add ((integrable_const _).indicator m2)).add
        ((integrable_const _).indicator m3)

end Aumann1974.ZeroSum.AuxLyap
namespace Aumann1974.ZeroSum.AuxLyap

theorem split_real {Ω : Type*} {mΩ : MeasurableSpace Ω} (p : Measure Ω) [IsFiniteMeasure p]
    (A B : Set Ω) (hB : MeasurableSet B) :
    (p (A ∩ Bᶜ)).toReal = (p A).toReal - (p (A ∩ B)).toReal := by
  have h := measure_inter_add_sdiff (μ := p) A hB
  rw [Set.sdiff_eq] at h
  rw [← h, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; ring

theorem cells_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} (p : Measure Ω) [IsProbabilityMeasure p]
    (D0 D1 : Set Ω) (h0 : MeasurableSet D0) (h1 : MeasurableSet D1) :
    (p (D0 ∩ D1)).toReal + (p (D0 ∩ D1ᶜ)).toReal + (p (D0ᶜ ∩ D1)).toReal +
      (p (D0ᶜ ∩ D1ᶜ)).toReal = 1 := by
  rw [split_real p D0 D1 h1, split_real p D0ᶜ D1 h1, real_compl p D0 h0]; ring

open Classical in
theorem H_cells {Ω X : Type*} {mΩ : MeasurableSpace Ω} {S : Fin 2 → Type*}
    (R : RandomizingStructure (Fin 2) Ω mΩ) (g : (∀ i, S i) → X) (u : Fin 2 → X → ℝ)
    (hzs : IsZeroSum u) (v : ℝ) (ax ay : ∀ i, S i) (D : Fin 2 → Set Ω)
    (h0 : MeasurableSet (D 0)) (h1 : MeasurableSet (D 1)) (k : Fin 2) :
    (if k = 0 then 1 else -1) * (H R u g (fun i ω => if ω ∈ D i then ax i else ay i) k - (if k = 0 then v else -v)) =
      (R.p k (D 0 ∩ D 1)).toReal * (u 0 (g ax) - v) +
      (R.p k (D 0 ∩ (D 1)ᶜ)).toReal * (u 0 (g (fun j => if j = 0 then ax j else ay j)) - v) +
      (R.p k ((D 0)ᶜ ∩ D 1)).toReal * (u 0 (g (fun j => if j = 0 then ay j else ax j)) - v) +
      (R.p k ((D 0)ᶜ ∩ (D 1)ᶜ)).toReal * (u 0 (g ay) - v) := by
  unfold H payoffFn
  rw [integral_cells (R.p k) (fun a => u k (g a)) ax ay D h0 h1]
  fin_cases k
  · have hsum := cells_sum (R.p 0) (D 0) (D 1) h0 h1
    simp only [Fin.zero_eta, Fin.isValue, if_true, one_mul]
    linear_combination v * hsum
  · have hsum := cells_sum (R.p 1) (D 0) (D 1) h0 h1
    have hu : ∀ x, u 1 x = - u 0 x := fun x => by linarith [hzs x]
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false, hu]
    linear_combination v * hsum

theorem num_bet (P w1 w3 q ε M1 M2 M3 M4 : ℝ) (hw1 : |w1 - q * P| ≤ ε)
    (hw3 : |w3 - q * (1 - P)| ≤ ε) :
    |(w1 * M1 + (P - w1) * M2 + w3 * M3 + ((1 - P) - w3) * M4) -
      (P * (q * M1 + (1 - q) * M2) + (1 - P) * (q * M3 + (1 - q) * M4))| ≤
      ε * (|M1 - M2| + |M3 - M4|) := by
  have : (w1 * M1 + (P - w1) * M2 + w3 * M3 + ((1 - P) - w3) * M4) -
      (P * (q * M1 + (1 - q) * M2) + (1 - P) * (q * M3 + (1 - q) * M4)) =
      (w1 - q * P) * (M1 - M2) + (w3 - q * (1 - P)) * (M3 - M4) := by ring
  rw [this]
  calc |(w1 - q * P) * (M1 - M2) + (w3 - q * (1 - P)) * (M3 - M4)|
      ≤ |(w1 - q * P) * (M1 - M2)| + |(w3 - q * (1 - P)) * (M3 - M4)| := abs_add_le _ _
    _ = |w1 - q * P| * |M1 - M2| + |w3 - q * (1 - P)| * |M3 - M4| := by rw [abs_mul, abs_mul]
    _ ≤ ε * |M1 - M2| + ε * |M3 - M4| := by gcongr
    _ = ε * (|M1 - M2| + |M3 - M4|) := by ring

end Aumann1974.ZeroSum.AuxLyap
open Aumann1974.ZeroSum Aumann1974.ZeroSum.AuxLyap in
theorem solution {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {S : Fin 2 → Type*} [∀ i, Fintype (S i)] [Fintype X]
    (R : RandomizingStructure (Fin 2) Ω mΩ) (hII : AssumptionII R)
    (g : (∀ i, S i) → X) (hg : Function.Surjective g) (u : Fin 2 → X → ℝ)
    (hzs : IsZeroSum u) (v : ℝ) (hv : IsValue u g v)
    (h62 : ∃ x y : X, u 0 x > v ∧ v > u 0 y)
    (h63 : ∀ i, ∃ B : Set Ω, MeasurableSet[R.J i] B ∧ IsSubjective R B) :
    ∃ s : ∀ i, Ω → S i, (∀ i, IsStrategy R i (s i)) ∧
      H R u g s 0 > v ∧ H R u g s 1 > -v := by
  classical
  obtain ⟨m0, hm0s, hm0n⟩ := hII 0
  obtain ⟨m1, hm1s, hm1n⟩ := hII 1
  have hm0J : m0 ≤ R.J 0 := fun A hA => (hm0s A hA).1
  have hm1J : m1 ≤ R.J 1 := fun A hA => (hm1s A hA).1
  have hsubj : ∀ B : Set Ω, IsSubjective R B → R.p 0 B ≠ R.p 1 B := by
    intro B hB h
    apply hB
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h]
  obtain ⟨B0, hB0, hB0s⟩ := h63 0
  obtain ⟨B1, hB1, hB1s⟩ := h63 1
  obtain ⟨x, y, hx, hy⟩ := h62
  obtain ⟨ax, rfl⟩ := hg x
  obtain ⟨ay, rfl⟩ := hg y
  set M1 := u 0 (g ax) - v with hM1
  set M4 := u 0 (g ay) - v with hM4
  set b := u 0 (g (fun j => if j = 0 then ax j else ay j)) - v with hb
  set c := u 0 (g (fun j => if j = 0 then ay j else ax j)) - v with hc
  have hM1p : 0 < M1 := by rw [hM1]; linarith
  have hM4n : M4 < 0 := by rw [hM4]; linarith
  -- generic conclusion from the cell expansions
  have conclude : ∀ D : Fin 2 → Set Ω, MeasurableSet[R.J 0] (D 0) → MeasurableSet[R.J 1] (D 1) →
      0 < (R.p 0 (D 0 ∩ D 1)).toReal * M1 + (R.p 0 (D 0 ∩ (D 1)ᶜ)).toReal * b +
        (R.p 0 ((D 0)ᶜ ∩ D 1)).toReal * c + (R.p 0 ((D 0)ᶜ ∩ (D 1)ᶜ)).toReal * M4 →
      (R.p 1 (D 0 ∩ D 1)).toReal * M1 + (R.p 1 (D 0 ∩ (D 1)ᶜ)).toReal * b +
        (R.p 1 ((D 0)ᶜ ∩ D 1)).toReal * c + (R.p 1 ((D 0)ᶜ ∩ (D 1)ᶜ)).toReal * M4 < 0 →
      ∃ s : ∀ i, Ω → S i, (∀ i, IsStrategy R i (s i)) ∧
        H R u g s 0 > v ∧ H R u g s 1 > -v := by
    intro D hD0 hD1 hpos hneg
    refine ⟨fun i ω => if ω ∈ D i then ax i else ay i, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact isStrategy_ite R 0 (ax 0) (ay 0) (D 0) hD0
      · exact isStrategy_ite R 1 (ax 1) (ay 1) (D 1) hD1
    · have h := H_cells R g u hzs v ax ay D (R.J_le 0 _ hD0) (R.J_le 1 _ hD1) 0
      simp only [if_true, one_mul] at h
      rw [← hM1, ← hM4, ← hb, ← hc] at h
      linarith
    · have h := H_cells R g u hzs v ax ay D (R.J_le 0 _ hD0) (R.J_le 1 _ hD1) 1
      simp only [Fin.isValue, one_ne_zero, if_false] at h
      rw [← hM1, ← hM4, ← hb, ← hc] at h
      linarith
  -- the betting argument, for a bettor `i` and a mixing partner
  have bet : ∀ (i j : Fin 2) (mi mj : MeasurableSpace Ω), mi ≤ R.J i → mj ≤ R.J j →
      NonAtomicOn (R.p 0) mi → NonAtomicOn (R.p 1) mi →
      NonAtomicOn (R.p 0) mj → NonAtomicOn (R.p 1) mj →
      ∀ B : Set Ω, MeasurableSet[R.J i] B → R.p 0 B ≠ R.p 1 B →
      ∀ (q N1 N2 N3 N4 : ℝ), 0 ≤ q → q ≤ 1 → 0 < q * N1 + (1 - q) * N2 →
        q * N3 + (1 - q) * N4 < 0 →
      ∃ E C : Set Ω, MeasurableSet[R.J i] E ∧ MeasurableSet[R.J j] C ∧
        (∀ k : Fin 2, (k = 0 → 0 < ((R.p k (C ∩ E)).toReal * N1 +
            ((R.p k E).toReal - (R.p k (C ∩ E)).toReal) * N2 + (R.p k (C ∩ Eᶜ)).toReal * N3 +
            ((1 - (R.p k E).toReal) - (R.p k (C ∩ Eᶜ)).toReal) * N4)) ∧
          (k = 1 → ((R.p k (C ∩ E)).toReal * N1 +
            ((R.p k E).toReal - (R.p k (C ∩ E)).toReal) * N2 + (R.p k (C ∩ Eᶜ)).toReal * N3 +
            ((1 - (R.p k E).toReal) - (R.p k (C ∩ Eᶜ)).toReal) * N4) < 0)) := by
    intro i j mi mj hmi hmj hn0 hn1 hn0' hn1' B hB hne q N1 N2 N3 N4 hq0 hq1 hX hY
    set Xv := q * N1 + (1 - q) * N2
    set Yv := q * N3 + (1 - q) * N4
    set t := -Yv / (Xv - Yv) with ht
    have hXY : 0 < Xv - Yv := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hXY
    have ht1 : t < 1 := by rw [ht, div_lt_one hXY]; linarith
    have htXY : t * (Xv - Yv) = -Yv := by rw [ht]; field_simp
    obtain ⟨E, hE, hE0, hE1⟩ := bet_event mi (R.J i) hmi (R.J_le i) (R.p 0) (R.p 1) hn0 hn1 B hB
      hne t ht0 ht1
    set P0 := (R.p 0 E).toReal
    set P1 := (R.p 1 E).toReal
    set π0 := P0 * Xv + (1 - P0) * Yv
    set π1 := P1 * Xv + (1 - P1) * Yv
    have hπ0 : 0 < π0 := by
      have : π0 = Yv + P0 * (Xv - Yv) := by ring
      rw [this]; nlinarith
    have hπ1 : π1 < 0 := by
      have : π1 = Yv + P1 * (Xv - Yv) := by ring
      rw [this]; nlinarith
    set K := |N1 - N2| + |N3 - N4| + 1
    have hK : 0 < K := by positivity
    set ε := min π0 (-π1) / (2 * K)
    have hε : 0 < ε := div_pos (lt_min hπ0 (by linarith)) (by positivity)
    have hεK : ε * (|N1 - N2| + |N3 - N4|) < min π0 (-π1) := by
      have h1 : ε * (|N1 - N2| + |N3 - N4|) ≤ ε * K := by
        apply mul_le_mul_of_nonneg_left _ hε.le; linarith
      have h2 : ε * K = min π0 (-π1) / 2 := by
        simp only [ε]; field_simp
      have h3 : 0 < min π0 (-π1) := lt_min hπ0 (by linarith)
      linarith
    obtain ⟨C, hC, e0, e1, e0', e1'⟩ := mix_event mj (R.J j) hmj (R.J_le j) (R.p 0) (R.p 1)
      hn0' hn1' E q hq0 hq1 ε hε
    have hEm : MeasurableSet[mΩ] E := R.J_le i _ hE
    rw [real_compl _ E hEm] at e0' e1'
    refine ⟨E, C, hE, hC, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · subst hk
      have := num_bet P0 _ _ q ε N1 N2 N3 N4 e0 e0'
      have hm : min π0 (-π1) ≤ π0 := min_le_left _ _
      rw [abs_le] at this
      linarith [this.1]
    · subst hk
      have := num_bet P1 _ _ q ε N1 N2 N3 N4 e1 e1'
      have hm : min π0 (-π1) ≤ -π1 := min_le_right _ _
      rw [abs_le] at this
      linarith [this.2]
  have hm0n0 := hm0n 0
  have hm0n1 := hm0n 1
  have hm1n0 := hm1n 0
  have hm1n1 := hm1n 1
  -- player 0 bets
  have case0 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → 0 < q * M1 + (1 - q) * b → q * c + (1 - q) * M4 < 0 →
      ∃ s : ∀ i, Ω → S i, (∀ i, IsStrategy R i (s i)) ∧
        H R u g s 0 > v ∧ H R u g s 1 > -v := by
    intro q hq0 hq1 hX hY
    obtain ⟨E, C, hE, hC, hk⟩ := bet 0 1 m0 m1 hm0J hm1J hm0n0 hm0n1 hm1n0 hm1n1 B0 hB0
      (hsubj B0 hB0s) q M1 b c M4 hq0 hq1 hX hY
    have hEm : MeasurableSet[mΩ] E := R.J_le 0 _ hE
    have hCm : MeasurableSet[mΩ] C := R.J_le 1 _ hC
    apply conclude ![E, C] hE hC
    · have h := (hk 0).1 rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [split_real _ E C hCm, split_real _ Eᶜ C hCm, real_compl _ E hEm,
        Set.inter_comm E C, Set.inter_comm Eᶜ C]
      linarith
    · have h := (hk 1).2 rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [split_real _ E C hCm, split_real _ Eᶜ C hCm, real_compl _ E hEm,
        Set.inter_comm E C, Set.inter_comm Eᶜ C]
      linarith
  -- player 1 bets
  have case1 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → 0 < q * M1 + (1 - q) * c → q * b + (1 - q) * M4 < 0 →
      ∃ s : ∀ i, Ω → S i, (∀ i, IsStrategy R i (s i)) ∧
        H R u g s 0 > v ∧ H R u g s 1 > -v := by
    intro q hq0 hq1 hX hY
    obtain ⟨E, C, hE, hC, hk⟩ := bet 1 0 m1 m0 hm1J hm0J hm1n0 hm1n1 hm0n0 hm0n1 B1 hB1
      (hsubj B1 hB1s) q M1 c b M4 hq0 hq1 hX hY
    have hEm : MeasurableSet[mΩ] E := R.J_le 1 _ hE
    have hCm : MeasurableSet[mΩ] C := R.J_le 0 _ hC
    apply conclude ![C, E] hC hE
    · have h := (hk 0).1 rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Set.inter_comm Cᶜ E, Set.inter_comm Cᶜ Eᶜ, split_real _ E C hCm, split_real _ Eᶜ C hCm,
        real_compl _ E hEm, Set.inter_comm E C, Set.inter_comm Eᶜ C]
      linarith
    · have h := (hk 1).2 rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Set.inter_comm Cᶜ E, Set.inter_comm Cᶜ Eᶜ, split_real _ E C hCm, split_real _ Eᶜ C hCm,
        real_compl _ E hEm, Set.inter_comm E C, Set.inter_comm Eᶜ C]
      linarith
  -- case analysis on the off-diagonal entries `b` and `c`
  rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
  · exact case1 1 zero_le_one le_rfl (by linarith) (by linarith)
  · rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · exact case0 1 zero_le_one le_rfl (by linarith) (by linarith)
    · exact case0 (1 / 2) (by norm_num) (by norm_num) (by rw [hb0]; linarith)
        (by rw [hc0]; linarith)
    · exact case1 0 le_rfl zero_le_one (by linarith) (by linarith)
  · exact case0 0 le_rfl zero_le_one (by linarith) (by linarith)
