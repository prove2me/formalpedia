-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_neg_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:50.002152+00:00
-- url     : https://prove2.me/submissions/01389450-2221-4603-8b23-1eb485857224

import Definitions.hex_b1.hex_25.Def_MLAMaxDelay_RandomizedTimer_Timer
import Theorems.hex_b6.hex_49.Thm_MLAMaxDelay_RandomizedTimer_offline_correct

open MLAMaxDelay.RandomizedTimer

namespace RC_MSN

variable {V : Type} [Fintype V] [DecidableEq V]

lemma sw_mono (T : WeightedTree V) {S S' : Finset V} (h : S ⊆ S') :
    spatialWeight T S ≤ spatialWeight T S' := by
  unfold spatialWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ h)
  intro v hv _
  exact T.nonneg v (Finset.ne_of_mem_erase hv)

lemma mem_footprint (T : WeightedTree V) (I : Input V) (A : Finset ℕ) (v : V) :
    v ∈ footprint T I A ↔ v = T.root ∨ ∃ r ∈ A,
      HarelTarjan.Compressed.IsAncestor T.toRootedTree v (I.location r) := by
  classical
  unfold footprint
  simp

lemma loc_mem_footprint (T : WeightedTree V) (I : Input V) (A : Finset ℕ) (r : ℕ) (hr : r ∈ A) :
    I.location r ∈ footprint T I A :=
  (mem_footprint T I A _).2 (Or.inr ⟨r, hr, 0, rfl⟩)

lemma footprint_rooted (T : WeightedTree V) (I : Input V) (A : Finset ℕ) :
    RootedService T.toRootedTree (footprint T I A) := by
  refine ⟨(mem_footprint T I A _).2 (Or.inl rfl), fun v hv => ?_⟩
  rcases (mem_footprint T I A _).1 hv with h | ⟨r, hr, i, hi⟩
  · subst h; exact (mem_footprint T I A _).2 (Or.inl T.parent_root)
  · refine (mem_footprint T I A _).2 (Or.inr ⟨r, hr, i+1, ?_⟩)
    rw [Function.iterate_succ_apply', hi]

/-- positive-location requests are not in zero footprints -/
lemma pos_not_in_zero_fp (T : WeightedTree V) (I : Input V) (A : Finset ℕ)
    (hA : ∀ r' ∈ A, kappa T I {r'} = 0) (r : ℕ) (hr : 0 < kappa T I {r}) :
    I.location r ∉ footprint T I A := by
  intro hmem
  rcases (mem_footprint T I A _).1 hmem with h | ⟨r', hr', i, hi⟩
  · -- location is root
    have : footprint T I {r} ⊆ {T.root} := by
      intro v hv
      rcases (mem_footprint T I _ _).1 hv with h2 | ⟨r'', hr'', k, hk⟩
      · simp [h2]
      · simp only [Finset.mem_singleton] at hr''
        subst hr''
        rw [h] at hk
        have : T.parent^[k] T.root = T.root := Function.iterate_fixed T.parent_root k
        simp [← hk, this]
    have h0 := sw_mono T this
    unfold kappa at hr
    have : spatialWeight T {T.root} = 0 := by unfold spatialWeight; simp
    linarith
  · have hsub : footprint T I {r} ⊆ footprint T I {r'} := by
      intro v hv
      rcases (mem_footprint T I _ _).1 hv with h2 | ⟨r'', hr'', k, hk⟩
      · exact (mem_footprint T I _ _).2 (Or.inl h2)
      · simp only [Finset.mem_singleton] at hr''
        subst hr''
        refine (mem_footprint T I _ _).2 (Or.inr ⟨r', Finset.mem_singleton_self _, k + i, ?_⟩)
        rw [Function.iterate_add_apply, hi, hk]
    have := sw_mono T hsub
    have h0 := hA r' hr'
    unfold kappa at hr h0
    linarith

lemma not_cleared_remaining (I : Input V) (r : ℕ) :
    ∀ (S : Schedule V) (R : Finset ℕ), r ∈ R →
      (∀ s ∈ S, ¬ (I.arrival r ≤ s.1 ∧ I.location r ∈ s.2)) → r ∈ remainingAfter I R S := by
  classical
  intro S
  induction S with
  | nil => intro R hr _; exact hr
  | cons s rest ih =>
    intro R hr hS
    simp only [remainingAfter]
    apply ih
    · rw [Finset.mem_sdiff]
      refine ⟨hr, fun hc => hS s (List.mem_cons_self) ?_⟩
      unfold cleared at hc
      exact (Finset.mem_filter.1 hc).2
    · intro s' hs'; exact hS s' (List.mem_cons_of_mem _ hs')

/-- single-service upper bound for the optimum -/
lemma opt_single (T : WeightedTree V) (J : Input V) (B : Finset ℕ) (hB : B.Nonempty)
    (hBJ : B ⊆ J.requests) :
    optimumReal T (restrictInput J B) ≤ kappa T J B + lastArrival J B - firstArrival J B := by
  classical
  set K := restrictInput J B with hK
  have hKr : K.requests = B := by
    simp only [hK, restrictInput]; exact Finset.inter_eq_right.2 hBJ
  set s : Service V := (lastArrival J B, footprint T J B) with hs
  have hlast : ∀ r ∈ B, J.arrival r ≤ lastArrival J B := by
    intro r hr
    unfold lastArrival
    rw [dif_pos hB]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hr)
  have hfirst : ∀ r ∈ B, firstArrival J B ≤ J.arrival r := by
    intro r hr
    unfold firstArrival
    rw [dif_pos hB]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)
  have hcl : cleared K K.requests s = B := by
    unfold cleared
    rw [hKr]
    apply Finset.filter_true_of_mem
    intro r hr
    exact ⟨hlast r hr, loc_mem_footprint T J B r hr⟩
  have hfeas : Feasible T K [s] := by
    refine ⟨List.pairwise_singleton _ _, ?_, ?_⟩
    · intro s' hs'
      simp only [List.mem_singleton] at hs'
      subst hs'
      obtain ⟨r, hr⟩ := hB
      exact ⟨le_trans (J.nonneg r (hBJ hr)) (hlast r hr), footprint_rooted T J B⟩
    · simp only [remainingAfter]; rw [hcl, hKr, Finset.sdiff_self]
  have hraw : rawCost T K [s] = kappa T J B + lastArrival J B - firstArrival J B := by
    unfold rawCost trace
    simp only [traceFrom, hcl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    unfold serviceCharge
    rw [if_neg (Finset.nonempty_iff_ne_empty.1 hB)]
    simp only [hs]
    unfold kappa
    have : firstArrival K B = firstArrival J B := rfl
    rw [this]; ring
  have hle : optimum T K ≤ ENNReal.ofReal (kappa T J B + lastArrival J B - firstArrival J B) := by
    unfold optimum
    refine le_trans (iInf_le _ [s]) ?_
    unfold cost
    rw [if_pos hfeas, hraw]
  unfold optimumReal
  apply ENNReal.toReal_le_of_le_ofReal _ hle
  obtain ⟨r, hr⟩ := hB
  have h1 := hlast r hr
  have h2 := hfirst r hr
  have h3 : 0 ≤ kappa T J B := by
    unfold kappa spatialWeight
    exact Finset.sum_nonneg (fun v hv => T.nonneg v (Finset.ne_of_mem_erase hv))
  linarith

def GoodB (T : WeightedTree V) (J : Input V) (θ : ℝ) (b : TimedBatch) : Prop :=
  b.batch.Nonempty ∧ b.batch ⊆ J.requests ∧ b.time = deadline T J θ b.batch

def GoodS (T : WeightedTree V) (J : Input V) (θ : ℝ) (st : TimerState) : Prop :=
  (∀ B, st.active = some B → B.Nonempty ∧ B ⊆ J.requests) ∧
    ∀ b ∈ st.completed, GoodB T J θ b

lemma epoch_batch (J : Input V) (a : ℝ) (ha : a ∈ epochs J) :
    (J.requests.filter (fun r => J.arrival r = a)).Nonempty := by
  unfold epochs at ha
  rw [Finset.mem_sort] at ha
  obtain ⟨r, hr, hra⟩ := Finset.mem_image.1 ha
  exact ⟨r, Finset.mem_filter.2 ⟨hr, hra⟩⟩

lemma step_good (T : WeightedTree V) (J : Input V) (θ : ℝ) (st : TimerState) (a : ℝ)
    (ha : a ∈ epochs J) (hst : GoodS T J θ st) : GoodS T J θ (timerStep T J θ st a) := by
  classical
  have hR := epoch_batch J a ha
  have hRs : J.requests.filter (fun r => J.arrival r = a) ⊆ J.requests := Finset.filter_subset _ _
  obtain ⟨hact, hcomp⟩ := hst
  unfold timerStep
  rcases h : st.active with _ | B
  · simp only
    refine ⟨fun B' hB' => ?_, hcomp⟩
    simp only [Option.some.injEq] at hB'
    subst hB'
    convert And.intro hR hRs
  · obtain ⟨hBn, hBs⟩ := hact B h
    simp only
    split_ifs
    · refine ⟨fun B' hB' => ?_, hcomp⟩
      simp only [Option.some.injEq] at hB'
      subst hB'
      refine ⟨hBn.mono Finset.subset_union_left, Finset.union_subset hBs ?_⟩
      convert hRs
    · refine ⟨fun B' hB' => ?_, ?_⟩
      · simp only [Option.some.injEq] at hB'
        subst hB'
        convert And.intro hR hRs
      · intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hcomp b hb
        · simp only [List.mem_singleton] at hb
          subst hb
          exact ⟨hBn, hBs, rfl⟩

lemma fold_good (T : WeightedTree V) (J : Input V) (θ : ℝ) :
    ∀ (l : List ℝ) (st : TimerState), (∀ a ∈ l, a ∈ epochs J) → GoodS T J θ st →
      GoodS T J θ (l.foldl (timerStep T J θ) st) := by
  intro l
  induction l with
  | nil => intro st _ h; exact h
  | cons a l ih =>
    intro st hl hst
    simp only [List.foldl_cons]
    exact ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (step_good T J θ st a (hl a List.mem_cons_self) hst)

lemma blocks_good (T : WeightedTree V) (J : Input V) (θ : ℝ) :
    ∀ b ∈ timerBlocks T J θ, GoodB T J θ b := by
  have hg := fold_good T J θ (epochs J) ⟨none, []⟩ (fun a ha => ha)
    ⟨fun B h => by simp at h, fun b hb => by simp at hb⟩
  unfold timerBlocks
  generalize (epochs J).foldl (timerStep T J θ) ⟨none, []⟩ = st at hg
  obtain ⟨hact, hcomp⟩ := hg
  rcases h : st.active with _ | B
  · simpa [h] using hcomp
  · simp only [h]
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hcomp b hb
    · simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨h1, h2⟩ := hact B h
      exact ⟨h1, h2, rfl⟩

lemma pos_mem (T : WeightedTree V) (I : Input V) (r : ℕ) (hr : r ∈ (positiveInput T I).requests) :
    r ∈ I.requests ∧ 0 < kappa T I {r} := by
  classical
  unfold positiveInput restrictInput at hr
  simp only [Finset.mem_inter, Finset.mem_filter] at hr
  exact ⟨hr.1, hr.2.2⟩

lemma deadline_lt (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ : θ < 0)
    (B : Finset ℕ) (hB : B.Nonempty) (hBJ : B ⊆ (positiveInput T I).requests) :
    deadline T (positiveInput T I) θ B < lastArrival (positiveInput T I) B := by
  set J := positiveInput T I
  have hv := (offline_correct T (restrictInput J B)).1
  have hopt := opt_single T J B hB hBJ
  obtain ⟨r, hr⟩ := hB
  have hk : 0 < kappa T J B := by
    have h1 := (pos_mem T I r (hBJ hr)).2
    have hsub : footprint T J {r} ⊆ footprint T J B := by
      intro v hv
      rcases (mem_footprint T J _ _).1 hv with h2 | ⟨r'', hr'', k, hk⟩
      · exact (mem_footprint T J _ _).2 (Or.inl h2)
      · simp only [Finset.mem_singleton] at hr''
        rw [hr''] at hk
        exact (mem_footprint T J _ _).2 (Or.inr ⟨r, hr, k, hk⟩)
    have := sw_mono T hsub
    have h1' : 0 < kappa T J {r} := h1
    unfold kappa at h1' ⊢
    linarith
  unfold deadline
  rw [hv]
  nlinarith

lemma not_feasible (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ : θ < 0)
    (hJ : (positiveInput T I).requests.Nonempty) : ¬ Feasible T I (optTimer T I θ) := by
  classical
  set J := positiveInput T I with hJdef
  intro hF
  set amax := lastArrival J J.requests
  obtain ⟨r, hrJ, hra⟩ : ∃ r ∈ J.requests, J.arrival r = amax := by
    have := Finset.max'_mem (J.requests.image J.arrival) (hJ.image _)
    obtain ⟨r, hr, h⟩ := Finset.mem_image.1 this
    refine ⟨r, hr, ?_⟩
    simp only [amax, lastArrival, dif_pos hJ, h]
  obtain ⟨hrI, hrpos⟩ := pos_mem T I r hrJ
  have hrem : r ∈ remainingAfter I I.requests (optTimer T I θ) := by
    apply not_cleared_remaining I r _ _ hrI
    intro s hs ⟨harr, hloc⟩
    unfold optTimer at hs
    simp only [List.mem_mergeSort, List.mem_append, List.mem_filter] at hs
    rcases hs with ⟨hsz, -⟩ | hst
    · unfold zeroServices at hsz
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hsz
      refine pos_not_in_zero_fp T I _ ?_ r hrpos hloc
      intro r' hr'
      exact (Finset.mem_filter.1 hr').2.2
    · unfold timerServices at hst
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hst
      obtain ⟨hbn, hbs, hbt⟩ := blocks_good T J θ b hb
      have h1 := deadline_lt T I θ hθ b.batch hbn hbs
      have h2 : lastArrival J b.batch ≤ amax := by
        simp only [amax, lastArrival, dif_pos hbn, dif_pos hJ]
        apply Finset.max'_le
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (hbs hx))
      have harr' : J.arrival r ≤ b.time := harr
      rw [hra, hbt] at harr'
      linarith
  rw [hF.2.2] at hrem
  simp at hrem

end RC_MSN

open RC_MSN in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ : θ < 0) :
    cost T I (optTimer T I θ) = cost T I (optTimer T I (-1)) := by
  classical
  by_cases hJ : (positiveInput T I).requests.Nonempty
  · unfold cost
    rw [if_neg (not_feasible T I θ hθ hJ), if_neg (not_feasible T I (-1) (by norm_num) hJ)]
  · have h0 : (positiveInput T I).requests = ∅ := Finset.not_nonempty_iff_eq_empty.1 hJ
    have hts : ∀ θ', timerServices T (positiveInput T I) θ' = [] := by
      intro θ'
      have he : epochs (positiveInput T I) = [] := by
        unfold epochs; rw [h0]; simp
      unfold timerServices timerBlocks
      rw [he]
      simp
    unfold optTimer
    rw [hts θ, hts (-1)]
