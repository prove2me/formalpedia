-- Prove2me | solution 1 for MeasurableSelection.exists_measurable_argmax_usc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:35:32.158897+00:00
-- url     : https://prove2.me/submissions/3afde06a-55d9-49a0-9b8c-e3b45581687e

import Mathlib
open MeasureTheory Filter Topology
namespace BauerleRiederMDP.PDMDP.PD
namespace Sel
theorem usc_iSup_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X × Y → EReal} (hg : UpperSemicontinuous g) {C : Set Y} (hC : IsCompact C) :
    UpperSemicontinuous fun x => ⨆ y ∈ C, g (x, y) := by
  intro x0 c hc
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have hP : ∀ y ∈ C, ∀ᶠ z : X × Y in 𝓝 (x0, y), g (z.1, z.2) < c' := by
    intro y hy
    have : g (x0, y) < c' := lt_of_le_of_lt (le_iSup₂ (f := fun y _ => g (x0, y)) y hy) h1
    exact hg (x0, y) c' this
  filter_upwards [hC.eventually_forall_of_forall_eventually (P := fun x y => g (x, y) < c') hP]
    with x hx
  exact lt_of_le_of_lt (iSup₂_le fun y hy => (hx y hy).le) h2
theorem measurable_sInf_nat {X : Type*} [MeasurableSpace X] (P : X → ℕ → Prop)
    (hP : ∀ k, MeasurableSet {x | P x k}) : Measurable fun x => sInf {k | P x k} := by
  classical
  let p : X → ℕ → Prop := fun x k => P x k ∨ ∀ j, ¬ P x j
  have hp : ∀ x, ∃ N, p x N := by
    intro x
    by_cases h : ∃ j, P x j
    · obtain ⟨j, hj⟩ := h; exact ⟨j, Or.inl hj⟩
    · push Not at h; exact ⟨0, Or.inr h⟩
  have hm : ∀ k, MeasurableSet {x | p x k} := by
    intro k
    have e2 : {x | ∀ j, ¬ P x j} = ⋂ j, {x | P x j}ᶜ := by ext x; simp
    have h2 : MeasurableSet {x | ∀ j, ¬ P x j} := by
      rw [e2]; exact MeasurableSet.iInter fun j => (hP j).compl
    exact (hP k).union h2
  have heq : (fun x => sInf {k | P x k}) = fun x => Nat.find (hp x) := by
    funext x
    by_cases h : ∃ j, P x j
    · have e : {k | p x k} = {k | P x k} := by
        ext k; simp only [Set.mem_ofPred_eq, p]
        constructor
        · rintro (h1 | h1)
          · exact h1
          · obtain ⟨j, hj⟩ := h; exact absurd hj (h1 j)
        · exact Or.inl
      rw [← e]
      exact (Nat.sInf_def (hp x)).trans (by congr)
    · push Not at h
      have e1 : {k | P x k} = ∅ := by ext k; simp [h k]
      rw [e1, Nat.sInf_empty]
      symm
      rw [Nat.find_eq_zero]
      exact Or.inr h
  rw [heq]
  exact measurable_find hp hm
noncomputable def digits {X : Type*} (Good : List ℕ → X → Prop) : ℕ → X → List ℕ
  | 0, _ => []
  | n + 1, x => digits Good n x ++ [sInf {i | Good (digits Good n x ++ [i]) x}]
theorem digits_length {X : Type*} (Good : List ℕ → X → Prop) :
    ∀ n x, (digits Good n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [digits, digits_length Good n x]
theorem digits_prefix {X : Type*} (Good : List ℕ → X → Prop) (n : ℕ) :
    ∀ k x, ∃ t, digits Good (n + k) x = digits Good n x ++ t
  | 0, x => ⟨[], by simp⟩
  | k + 1, x => by
    obtain ⟨t, ht⟩ := digits_prefix Good n k x
    refine ⟨t ++ [sInf {i | Good (digits Good (n + k) x ++ [i]) x}], ?_⟩
    rw [← Nat.add_assoc, digits, ht, List.append_assoc]
theorem measurableSet_digits_eq {X : Type*} [MeasurableSpace X] (Good : List ℕ → X → Prop)
    (hG : ∀ s, MeasurableSet {x | Good s x}) :
    ∀ n (s : List ℕ), MeasurableSet {x | digits Good n x = s}
  | 0, s => by
    by_cases h : ([] : List ℕ) = s
    · simp [digits, h]
    · simp [digits, h]
  | n + 1, t => by
    have e : {x | digits Good (n + 1) x = t} =
        ⋃ s : List ℕ, ⋃ i : ℕ, ⋃ (_ : s ++ [i] = t),
          {x | digits Good n x = s} ∩
            (fun x => sInf {k | Good (s ++ [k]) x}) ⁻¹' {i} := by
      ext x
      simp only [digits, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro h
        exact ⟨_, _, h, rfl, rfl⟩
      · rintro ⟨s, i, hst, hs, hi⟩
        rw [hs, hi, hst]
    rw [e]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => (measurableSet_digits_eq Good hG n s).inter ?_
    exact measurable_sInf_nat (fun x k => Good (s ++ [k]) x) (fun k => hG _)
      (measurableSet_singleton i)
end Sel
open Sel in
theorem exists_measurable_argmax {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : X × Y → EReal) (hg : UpperSemicontinuous g) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, g (x, f x) = ⨆ y, g (x, y) := by
  classical
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Y
  set r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  set m : X → EReal := fun x => ⨆ y, g (x, y) with hm
  have hmu : UpperSemicontinuous m := by
    have := usc_iSup_mem hg (isCompact_univ (X := Y))
    simpa [iSup_univ] using this
  have hgx : ∀ x, UpperSemicontinuous fun y => g (x, y) := fun x =>
    hg.comp (f := g) (g := fun y : Y => (x, y)) (continuous_const.prodMk continuous_id)
  set K : List ℕ → Set Y := fun s =>
    {y | ∀ j < s.length, dist y (u (s.getD j 0)) ≤ r (j + 1)} with hK
  have hKclosed : ∀ s, IsClosed (K s) := by
    intro s
    have : K s = ⋂ j, ⋂ (_ : j < s.length), Metric.closedBall (u (s.getD j 0)) (r (j + 1)) := by
      ext y
      simp only [hK, Set.mem_iInter, Metric.mem_closedBall]
      rfl
    rw [this]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isClosed_closedBall
  have hKmono : ∀ s t, K (s ++ t) ⊆ K s := by
    intro s t y hy j hj
    have := hy j (by simp; omega)
    rwa [List.getD_append _ _ _ _ hj] at this
  have hKsnoc : ∀ s i y, y ∈ K s → dist y (u i) ≤ r (s.length + 1) → y ∈ K (s ++ [i]) := by
    intro s i y hy hi j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj]; exact hy j hj
    · subst hj
      simpa using hi
  set Good : List ℕ → X → Prop := fun s x => ∃ y ∈ K s, g (x, y) = m x with hGood
  have hGmeas : ∀ s, MeasurableSet {x | Good s x} := by
    intro s
    by_cases hne : (K s).Nonempty
    · have hc : IsCompact (K s) := (hKclosed s).isCompact
      have e : {x | Good s x} = {x | m x ≤ ⨆ y ∈ K s, g (x, y)} := by
        ext x
        simp only [Set.mem_ofPred_eq, hGood]
        constructor
        · rintro ⟨y, hy, hgy⟩
          rw [← hgy]
          exact le_iSup₂ (f := fun y _ => g (x, y)) y hy
        · intro h
          obtain ⟨a, ha, hmax⟩ := ((hgx x).upperSemicontinuousOn (K s)).exists_isMaxOn hne hc
          refine ⟨a, ha, le_antisymm (le_iSup (fun y => g (x, y)) a) ?_⟩
          exact h.trans (iSup₂_le fun y hy => hmax hy)
      rw [e]
      exact measurableSet_le hmu.measurable (usc_iSup_mem hg hc).measurable
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have e : {x | Good s x} = ∅ := by
        ext x; simp [hGood, hne]
      rw [e]; exact MeasurableSet.empty
  set D := digits Good with hD
  have hGoodD : ∀ n x, Good (D n x) x := by
    intro n x
    induction n with
    | zero =>
      obtain ⟨a, -, hmax⟩ := ((hgx x).upperSemicontinuousOn Set.univ).exists_isMaxOn
        Set.univ_nonempty isCompact_univ
      refine ⟨a, ?_, le_antisymm (le_iSup (fun y => g (x, y)) a) (iSup_le fun y => hmax trivial)⟩
      intro j hj
      simp [hD, digits] at hj
    | succ n ih =>
      obtain ⟨y, hy, hgy⟩ := ih
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu y (r ((D n x).length + 1)) (hrpos _)
      have hmem : i ∈ {i | Good (D n x ++ [i]) x} :=
        ⟨y, hKsnoc _ i y hy hi.le, hgy⟩
      have := Nat.sInf_mem ⟨i, hmem⟩
      simpa [hD, digits] using this
  set c : ℕ → X → Y := fun n x => u ((D (n + 1) x).getD n 0) with hc
  have hcmeas : ∀ n, Measurable (c n) := by
    intro n B _
    have e : c n ⁻¹' B = ⋃ s ∈ {s : List ℕ | u (s.getD n 0) ∈ B}, {x | D (n + 1) x = s} := by
      ext x; simp [hc]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s _ =>
      measurableSet_digits_eq Good hGmeas (n + 1) s
  choose y hyK hyg using fun n x => hGoodD (n + 1) x
  have hdist1 : ∀ n x, dist (y n x) (c n x) ≤ r (n + 1) := by
    intro n x
    exact hyK n x n (by rw [digits_length]; omega)
  have hdist2 : ∀ n k x, dist (y (n + k) x) (c n x) ≤ r (n + 1) := by
    intro n k x
    obtain ⟨t, ht⟩ := digits_prefix Good (n + 1) k x
    have h1 : y (n + k) x ∈ K (D (n + 1) x) := by
      apply hKmono _ t
      have := hyK (n + k) x
      have ht' : D (n + 1 + k) x = D (n + 1) x ++ t := ht
      rwa [show n + k + 1 = n + 1 + k by omega, ht'] at this
    exact h1 n (by rw [digits_length]; omega)
  have hr_succ : ∀ n, r (n + 1) = r n / 2 := fun n => by simp [hr, pow_succ]; ring
  have hcc : ∀ n k x, dist (c (n + k) x) (c n x) ≤ r n := by
    intro n k x
    calc dist (c (n + k) x) (c n x) ≤ dist (c (n + k) x) (y (n + k) x) + dist (y (n + k) x) (c n x) :=
          dist_triangle _ _ _
      _ ≤ r (n + k + 1) + r (n + 1) := by
          rw [dist_comm]; exact add_le_add (hdist1 _ _) (hdist2 _ _ _)
      _ ≤ r (n + 1) + r (n + 1) := by
          have : r (n + k + 1) ≤ r (n + 1) := by
            simp only [hr]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
      _ = r n := by rw [hr_succ]; ring
  have hcauchy : ∀ x, CauchySeq fun n => c n x := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact lt_of_le_of_lt (hcc N k x) hN
  have hlim : ∀ x, Tendsto (fun n => c n x) atTop (𝓝 (limUnder atTop fun n => c n x)) :=
    fun x => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x))
  refine ⟨fun x => limUnder atTop fun n => c n x,
    measurable_of_tendsto_metrizable hcmeas (tendsto_pi_nhds.mpr hlim), fun x => ?_⟩
  have hylim : Tendsto (fun n => y n x) atTop (𝓝 (limUnder atTop fun n => c n x)) := by
    refine tendsto_of_tendsto_of_dist (hlim x) ?_
    have hb : Tendsto (fun n => r (n + 1)) atTop (𝓝 0) := by
      simp only [hr]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [dist_comm]; exact hdist1 n x) hb
  have hclosed := (hgx x).isClosed_preimage (m x)
  have hmem := hclosed.mem_of_tendsto hylim (Eventually.of_forall fun n => (hyg n x).ge)
  exact le_antisymm (le_iSup (fun y => g (x, y)) _) hmem
end BauerleRiederMDP.PDMDP.PD


open MeasureTheory

theorem solution {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : X × Y → EReal) (hg : UpperSemicontinuous g) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, g (x, f x) = ⨆ y, g (x, y) :=
  BauerleRiederMDP.PDMDP.PD.exists_measurable_argmax g hg
