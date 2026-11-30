-- Prove2me | solution 1 for MetricTesting.Characterization.simulated_rejection_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:53.721518+00:00
-- url     : https://prove2.me/submissions/78b323b0-1824-44ad-b71a-1810aa69c387

import Theorems.hex_6c.hex_44.Thm_MetricTesting_Characterization_lazy_permutation_coupling

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace MetricTesting.Characterization.SIM

attribute [local instance] Classical.propDecidable Classical.decEq

variable {Λ : Set NNReal} {n : ℕ}

/-- One step of `run`, as a function of the current state and the action chosen. -/
def step (O : History Λ n → Edge n → Λ) (s : RunState Λ n) (a : Action n) : RunState Λ n :=
  match s.decision with
  | some _ => s
  | none => match a with
    | .inl b => ⟨s.history, some b⟩
    | .inr e => ⟨s.history ++ [(e, O s.history e)], none⟩

theorem run_succ (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (t : ℕ) :
    run T O (t+1) = step O (run T O t) (T (run T O t).history) := rfl

theorem len_succ (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (t : ℕ) :
    (run T O t).history.length ≤ (run T O (t+1)).history.length := by
  rw [run_succ]
  unfold step
  rcases (run T O t).decision with _ | b
  · rcases T (run T O t).history with b | e
    · exact le_rfl
    · simp
  · exact le_rfl

theorem len_mono (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) {t t' : ℕ}
    (h : t ≤ t') : (run T O t).history.length ≤ (run T O t').history.length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (len_succ T O _)

theorem run_stable (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (t₀ : ℕ)
    (hd : (run T O t₀).decision.isSome) : ∀ t, t₀ ≤ t → run T O t = run T O t₀ := by
  intro t ht
  induction ht with
  | refl => rfl
  | step _ ih =>
    rw [run_succ, ih]
    unfold step
    rcases h : (run T O t₀).decision with _ | b
    · simp [h] at hd
    · rfl

theorem len_le_of_stops (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (q : ℕ)
    (h1 : (run T O (q+1)).decision.isSome) (h2 : (run T O (q+1)).history.length ≤ q) :
    ∀ t, (run T O t).history.length ≤ q := by
  intro t
  rcases le_total t (q+1) with h | h
  · exact (len_mono T O h).trans h2
  · rw [run_stable T O (q+1) h1 t h]; exact h2

theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (m : ℕ) (l : List α), l.length ≤ m → l.eraseDups.length ≤ l.length := by
  intro m
  induction m with
  | zero => intro l hl; rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]; simp
  | succ m ih =>
    intro l hl
    rcases l with _ | ⟨a, as⟩
    · simp
    · rw [List.eraseDups_cons]
      have hf : (as.filter fun b => !b == a).length ≤ as.length := List.length_filter_le _ _
      have := ih (as.filter fun b => !b == a) (by simp at hl; omega)
      simp only [List.length_cons]
      omega

theorem touched_len (h : History Λ n) : (touched h).length ≤ 2 * h.length := by
  unfold touched
  refine (length_eraseDups_le _ _ le_rfl).trans ?_
  induction h with
  | nil => simp
  | cons p h ih =>
    rw [List.flatMap_cons, List.length_append, Finset.length_sort, p.1.2]
    simp only [List.length_cons]
    omega

theorem touches_of_stops (T : DecisionTree Λ n) (q r : ℕ) (hr : 2*q ≤ r)
    (hT : ∀ D : Array Λ n, (run T (fun _ => D) (q+1)).decision.isSome ∧
      (run T (fun _ => D) (q+1)).history.length ≤ q) : TouchesAtMost T r := by
  intro D t
  refine (touched_len _).trans ?_
  have := len_le_of_stops T (fun _ => D) q (hT D).1 (hT D).2 t
  omega

/-- Every subset of the action space is measurable. -/
theorem action_meas (s : Set (Action n)) : MeasurableSet s := by
  rw [measurableSet_sum_iff]
  exact ⟨MeasurableSpace.measurableSet_top, (Set.toFinite _).measurableSet⟩

/-- Codes of run states whose answers lie in a set `V`. -/
def code (V : Set Λ) (c : List (Edge n × V) × Option Bool) : RunState Λ n :=
  ⟨c.1.map (fun p => (p.1, (p.2 : Λ))), c.2⟩

theorem run_mem_range (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (V : Set Λ)
    (hO : ∀ h e, O h e ∈ V) : ∀ t, run T O t ∈ Set.range (code V) := by
  intro t
  induction t with
  | zero => exact ⟨([], none), rfl⟩
  | succ t ih =>
    obtain ⟨⟨l, d⟩, hc⟩ := ih
    rw [run_succ, ← hc]
    unfold step
    rcases d with _ | b
    · rcases T (code V (l, none)).history with b | e
      · exact ⟨(l, some b), rfl⟩
      · refine ⟨(l ++ [(e, ⟨O (code V (l, none)).history e, hO _ _⟩)], none), ?_⟩
        simp [code]
    · exact ⟨(l, some b), rfl⟩

theorem meas_run_eq (A : RandomTree Λ n) (O : History Λ n → Edge n → Λ) (V : Set Λ)
    (hV : V.Countable) (hO : ∀ h e, O h e ∈ V) :
    ∀ t (c : List (Edge n × V) × Option Bool),
      MeasurableSet {ω : A.Seed | run (A.rule ω) O t = code V c} := by
  have : Countable V := hV.to_subtype
  have hrule : ∀ h : History Λ n, Measurable fun ω : A.Seed => A.rule ω h := fun h =>
    A.rule_measurable.comp measurable_prodMk_right
  intro t
  induction t with
  | zero =>
    intro c
    exact MeasurableSet.const ((⟨[], none⟩ : RunState Λ n) = code V c)
  | succ t ih =>
    intro c
    have hset : {ω : A.Seed | run (A.rule ω) O (t+1) = code V c} =
        ⋃ c₀ : List (Edge n × V) × Option Bool,
          ({ω : A.Seed | run (A.rule ω) O t = code V c₀} ∩
            (fun ω => A.rule ω (code V c₀).history) ⁻¹'
              {a | step O (code V c₀) a = code V c}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        obtain ⟨c₀, hc₀⟩ := run_mem_range (A.rule ω) O V hO t
        refine ⟨c₀, hc₀.symm, ?_⟩
        rw [run_succ, ← hc₀] at h
        exact h
      · rintro ⟨c₀, h1, h2⟩
        rw [run_succ, h1]
        exact h2
    rw [hset]
    exact MeasurableSet.iUnion fun c₀ => (ih c₀).inter ((hrule _) (action_meas _))

theorem meas_run (A : RandomTree Λ n) (O : History Λ n → Edge n → Λ) (V : Set Λ)
    (hV : V.Countable) (hO : ∀ h e, O h e ∈ V) (t : ℕ) (P : RunState Λ n → Prop) :
    MeasurableSet {ω : A.Seed | P (run (A.rule ω) O t)} := by
  have : Countable V := hV.to_subtype
  have hset : {ω : A.Seed | P (run (A.rule ω) O t)} =
      ⋃ c : List (Edge n × V) × Option Bool,
        ({ω : A.Seed | run (A.rule ω) O t = code V c} ∩ {_ω | P (code V c)}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := run_mem_range (A.rule ω) O V hO t
      exact ⟨c, hc.symm, hc ▸ h⟩
    · rintro ⟨c, h1, h2⟩
      rw [h1]; exact h2
  rw [hset]
  exact MeasurableSet.iUnion fun c => (meas_run_eq A O V hV hO t c).inter (MeasurableSet.const _)

theorem lazy_mem (hΛ : Λ.Nonempty) {r : ℕ} (D : Array Λ n) (f : Fin r ↪ Fin n)
    (h : History Λ n) (e : Edge n) :
    lazyOracle hΛ D f h e ∈ Set.range D ∪ {defaultValue Λ hΛ} := by
  unfold lazyOracle
  dsimp only
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem uniformImage_apply {α β : Type} [Fintype α] [MeasurableSpace β] (f : α → β)
    {s : Set β} (hs : MeasurableSet s) :
    uniformImage f s = ∑ a : α, (Fintype.card α : ENNReal)⁻¹ * s.indicator 1 (f a) := by
  unfold uniformImage
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

/-- The per-seed counting identity from the lazy permutation coupling. -/
theorem count_eq (hΛ : Λ.Nonempty) (r q : ℕ) (hn : 1 ≤ n) (hr : r ≤ n)
    (T : DecisionTree Λ n) (hT : TouchesAtMost T r) (D : Array Λ n) :
    ∑ σ : Equiv.Perm (Fin n), (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹ *
        (if (run T (fun _ => restrictArray D σ.toEmbedding) (q+1)).decision = some false
          then 1 else 0) =
      ∑ f : Fin r ↪ Fin n, (Fintype.card (Fin r ↪ Fin n) : ENNReal)⁻¹ *
        (if (run T (lazyOracle hΛ D f) (q+1)).decision = some false then 1 else 0) := by
  have h := congrArg (fun μ => μ {τ : ℕ → History Λ n × Option Bool | (τ (q+1)).2 = some false})
    (lazy_permutation_coupling Λ hΛ n r hn hr T hT D).1
  have hE : MeasurableSet {τ : ℕ → History Λ n × Option Bool | (τ (q+1)).2 = some false} :=
    (measurable_snd.comp (measurable_pi_apply (q+1)) :
      Measurable fun τ : ℕ → History Λ n × Option Bool => (τ (q+1)).2)
      (MeasurableSpace.measurableSet_top (s := {some false}))
  rw [uniformImage_apply _ hE, uniformImage_apply _ hE] at h
  convert h using 3 with σ _ f _
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, permutationTrace, trace]
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply, lazyTrace, trace]

end MetricTesting.Characterization.SIM

open MetricTesting.Characterization

theorem solution (F : LocalData) (ε : ℝ) (q n : ℕ)
    (hn : max F.k (2*q) ≤ n) (A : RandomTree F.values n)
    (hA : IsTester F ε q A) (D : Array F.values n) :
    simulatedRejection F A q (max F.k (2*q)) D = symmetrizedRejection F A q D := by
  classical
  set r := max F.k (2*q) with hr_def
  have hn1 : 1 ≤ n := le_trans (by have := F.arity; omega) (le_trans (le_max_left _ _) hn)
  have hTouch : ∀ ω, TouchesAtMost (A.rule ω) r := fun ω =>
    SIM.touches_of_stops (A.rule ω) q r (le_max_right _ _) (fun D' => hA.1 D' ω)
  set Lz : (Fin r ↪ Fin n) → Set A.Seed := fun f =>
    {ω | (run (A.rule ω) (lazyOracle F.values_nonempty D f) (q+1)).decision = some false}
  set R : Equiv.Perm (Fin n) → Set A.Seed := fun σ =>
    rejectEvent A q (restrictArray D σ.toEmbedding)
  have hLz : ∀ f, MeasurableSet (Lz f) := fun f =>
    SIM.meas_run A (lazyOracle F.values_nonempty D f) _
      ((Set.countable_range D).union (Set.countable_singleton _))
      (SIM.lazy_mem F.values_nonempty D f) (q+1) (fun s => s.decision = some false)
  have hR : ∀ σ, MeasurableSet (R σ) := fun σ => (hA.2.1 _).2
  have key : ∀ {ι : Type} [Fintype ι] (S : ι → Set A.Seed), (∀ i, MeasurableSet (S i)) →
      (∑ i, A.law (S i)) / (Fintype.card ι : ENNReal) =
        ∫⁻ ω, ∑ i, (Fintype.card ι : ENNReal)⁻¹ * (S i).indicator 1 ω ∂A.law := by
    intro ι _ S hS
    rw [lintegral_finsetSum _ (fun i _ => (measurable_one.indicator (hS i)).const_mul _),
      ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hS i)), lintegral_indicator_one (hS i)]
  unfold simulatedRejection symmetrizedRejection uniformAverage
  change (∑ f, A.law (Lz f)) / _ = (∑ σ, A.law (R σ)) / _
  rw [key Lz hLz, key R hR]
  refine lintegral_congr fun ω => ?_
  have h := SIM.count_eq F.values_nonempty r q hn1 hn (A.rule ω) (hTouch ω) D
  simp only [Set.indicator_apply, Pi.one_apply]
  convert h.symm using 3
  all_goals exact if_congr Iff.rfl rfl rfl
