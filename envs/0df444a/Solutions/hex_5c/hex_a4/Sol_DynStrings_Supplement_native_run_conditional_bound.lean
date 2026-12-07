-- Prove2me | solution 1 for DynStrings.Supplement.native_run_conditional_bound
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-07T16:56:37.902874+00:00
-- url     : https://prove2.me/submissions/24d7385a-aa63-4301-8692-ec156c3741ae

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open DynStrings.Supplement MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DynStrings.Supplement.ConditionalRunProof

set_option maxHeartbeats 1000000

private structure DiscreteLaw {α : Type} (f : Coins → α) : Prop where
  countable : (Set.range f).Countable
  fibers : ∀ a, MeasurableSet {ω | f ω = a}

private theorem DiscreteLaw.of_measurable {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Coins → α} (hf : Measurable f) : DiscreteLaw f :=
  ⟨Set.to_countable _, fun a => (measurableSet_singleton a).preimage hf⟩

private theorem DiscreteLaw.measurable {α : Type} [MeasurableSpace α] {f : Coins → α}
    (hf : DiscreteLaw f) : Measurable f := by
  intro S _
  have he : f ⁻¹' S = ⋃ a ∈ Set.range f, ⋃ _ : a ∈ S, {ω | f ω = a} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro h
      exact ⟨f ω, ⟨ω, rfl⟩, h, rfl⟩
    · rintro ⟨_, _, h, rfl⟩
      exact h
  rw [he]
  exact MeasurableSet.biUnion hf.countable fun a _ => MeasurableSet.iUnion fun _ => hf.fibers a

private theorem DiscreteLaw.const {α : Type} (a : α) : DiscreteLaw (fun _ => a) :=
  ⟨Set.countable_singleton a |>.mono (by simp), fun b => by
    by_cases h : a = b <;> simp [h]⟩

private theorem DiscreteLaw.bind {α β : Type} {f : Coins → α} {g : α → Coins → β}
    (hf : DiscreteLaw f) (hg : ∀ a, DiscreteLaw (g a)) : DiscreteLaw (fun ω => g (f ω) ω) := by
  constructor
  · refine (hf.countable.biUnion (fun a _ => (hg a).countable)).mono ?_
    rintro b ⟨ω, rfl⟩
    exact Set.mem_iUnion.mpr ⟨f ω, Set.mem_iUnion.mpr ⟨⟨ω, rfl⟩, ⟨ω, rfl⟩⟩⟩
  · intro b
    have he : {ω | g (f ω) ω = b} = ⋃ a ∈ Set.range f,
        {ω | f ω = a} ∩ {ω | g a ω = b} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range]
      constructor
      · intro h
        exact ⟨f ω, ⟨ω, rfl⟩, rfl, h⟩
      · rintro ⟨_, _, rfl, h⟩
        exact h
    rw [he]
    exact MeasurableSet.biUnion hf.countable fun a _ => (hf.fibers a).inter ((hg a).fibers b)

private theorem DiscreteLaw.map {α β : Type} {f : Coins → α} (hf : DiscreteLaw f) (g : α → β) :
    DiscreteLaw (fun ω => g (f ω)) :=
  hf.bind fun a => DiscreteLaw.const (g a)

private theorem DiscreteLaw.ite {α : Type} {p : Coins → Prop} [DecidablePred p]
    (hp : MeasurableSet {ω | p ω}) {f g : Coins → α} (hf : DiscreteLaw f) (hg : DiscreteLaw g) :
    DiscreteLaw (fun ω => if p ω then f ω else g ω) := by
  constructor
  · refine (hf.countable.union hg.countable).mono ?_
    rintro a ⟨ω, rfl⟩
    by_cases h : p ω
    · exact Or.inl ⟨ω, by simp [h]⟩
    · exact Or.inr ⟨ω, by simp [h]⟩
  · intro a
    have he : {ω | (if p ω then f ω else g ω) = a} =
        ({ω | p ω} ∩ {ω | f ω = a}) ∪ ({ω | p ω}ᶜ ∩ {ω | g ω = a}) := by
      ext ω
      by_cases h : p ω <;> simp [h]
    rw [he]
    exact (hp.inter (hf.fibers a)).union (hp.compl.inter (hg.fibers a))

private theorem draw_discrete (k r : ℕ) : DiscreteLaw (fun ω => draw (ω k) r) := by
  have h : Measurable (fun ω : Coins => ((ω k : unitInterval) : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply k)
  apply DiscreteLaw.of_measurable
  unfold draw
  exact (h.mul_const (r : ℝ)).nat_floor.min measurable_const

private theorem step_discrete {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (P : Program) (c : Config w) : DiscreteLaw (fun ω => step junk P ω c) := by
  by_cases hs : c.status = .running
  · unfold step
    simp only [hs, ne_eq, not_true_eq_false, if_false]
    cases hi : P[c.pc]? with
    | none => dsimp only; exact DiscreteLaw.const _
    | some i =>
      cases i <;> dsimp only <;> try exact DiscreteLaw.const _
      case unif i j =>
        cases hj : c.mem.regs j with
        | ptr b => dsimp only; exact DiscreteLaw.const _
        | word x =>
          by_cases hx : x.toNat = 0
          · simp only [hx, if_true]; exact DiscreteLaw.const _
          · simp only [hx, if_false]
            exact (draw_discrete c.mem.coin x.toNat).map (β := Config w) fun d =>
              ⟨c.pc + 1, ⟨Function.update c.mem.regs i (.word (BitVec.ofNat w d)),
                c.mem.heap, c.mem.next, c.mem.coin + 1⟩, .running⟩
  · unfold step
    simp only [ne_eq, hs, not_false_eq_true, if_true]
    exact DiscreteLaw.const _

private theorem run_discrete {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (P : Program) (c : Config w) (n : ℕ) : DiscreteLaw (fun ω => run junk P ω c n) := by
  induction n with
  | zero => exact DiscreteLaw.const _
  | succ n ih =>
    simpa only [run, Function.iterate_succ_apply'] using ih.bind (step_discrete junk P)

theorem step_coin_mono {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) : c.mem.coin ≤ (step junk P ω c).mem.coin := by
  unfold step
  split
  · exact le_rfl
  · cases he : P[c.pc]? with
    | none => dsimp only; exact le_rfl
    | some ins =>
      cases ins <;> dsimp only <;> repeat first | split | exact le_rfl | exact Nat.le_succ _

private theorem step_coin_prefix_eq {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω ω' : Coins) (c : Config w)
    (h : ∀ j < (step junk P ω c).mem.coin, ω j = ω' j) :
    step junk P ω c = step junk P ω' c := by
  by_cases hc : c.status = .running
  · cases he : P[c.pc]? with
    | none => simp [step, hc, he]
    | some ins =>
      cases ins <;> try (simp [step, hc, he]; done)
      case unif dst bound =>
        cases hw : c.mem.regs bound with
        | ptr b => simp [step, hc, he, hw]
        | word x =>
          by_cases hx : x.toNat = 0
          · simp [step, hc, he, hw, hx]
          · have hj : c.mem.coin < (step junk P ω c).mem.coin := by
              simp [step, hc, he, hw, hx]
            simp [step, hc, he, hw, hx, h _ hj]
  · simp [step, hc]

/-- Any finite execution prefix is determined by exactly the coins it reads.
The number of inspected coins, and the result, can both depend on their values. -/
theorem run_coin_prefix_eq {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω ω' : Coins) (c : Config w) (k : ℕ)
    (h : ∀ j < (run junk P ω c k).mem.coin, ω j = ω' j) :
    run junk P ω c k = run junk P ω' c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, Function.iterate_succ_apply'] at h ⊢
    have hpre : run junk P ω c k = run junk P ω' c k :=
      ih (fun j hj => h j (lt_of_lt_of_le hj (step_coin_mono junk P ω _)))
    change step junk P ω (run junk P ω c k) = step junk P ω' (run junk P ω' c k)
    rw [← hpre]
    exact step_coin_prefix_eq junk P ω ω' _ h

/-- A canonical completion of a finite prefix, used only to describe cylinders. -/
def extendCoinPrefix {k : ℕ} (p : Fin k → unitInterval) : Coins :=
  fun i => if hi : i < k then p ⟨i, hi⟩ else 0

theorem measurable_extend_coin_prefix (k : ℕ) :
    Measurable (extendCoinPrefix (k := k)) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i < k
  · simpa [extendCoinPrefix, hi] using
      (@measurable_pi_apply (Fin k) (fun _ => unitInterval) _ ⟨i, hi⟩)
  · simp [extendCoinPrefix, hi]

theorem run_coin_cylinder {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (c : Config w) (n k : ℕ) (test : Config w → Prop) :
    {ω : Coins | (run junk P ω c n).mem.coin = k ∧ test (run junk P ω c n)} =
      (fun ω : Coins => fun i : Fin k => ω i.val) ⁻¹'
        {p : Fin k → unitInterval |
          (run junk P (extendCoinPrefix p) c n).mem.coin = k ∧
            test (run junk P (extendCoinPrefix p) c n)} := by
  ext ω
  let ω' := extendCoinPrefix fun i : Fin k => ω i.val
  change ((run junk P ω c n).mem.coin = k ∧ test (run junk P ω c n)) ↔
    ((run junk P ω' c n).mem.coin = k ∧ test (run junk P ω' c n))
  constructor
  · rintro ⟨hk, hm⟩
    have he := run_coin_prefix_eq junk P ω ω' c n (fun j hj => by
      rw [hk] at hj
      simp [ω', extendCoinPrefix, hj])
    exact he ▸ And.intro hk hm
  · rintro ⟨hk, hm⟩
    have he := run_coin_prefix_eq junk P ω' ω c n (fun j hj => by
      rw [hk] at hj
      simp [ω', extendCoinPrefix, hj])
    exact he ▸ And.intro hk hm

private theorem prefix_segment_independent (k len : ℕ)
    (P : Set ((i : Finset.range k) → unitInterval))
    (F : Set ((i : Finset.Ico k (k + len)) → unitInterval))
    (hP : MeasurableSet P) (hF : MeasurableSet F) :
    coinLaw ({ω : Coins | (fun i : Finset.range k => ω i.val) ∈ P} ∩
      {ω : Coins | (fun i : Finset.Ico k (k + len) => ω i.val) ∈ F}) =
      coinLaw {ω : Coins | (fun i : Finset.range k => ω i.val) ∈ P} *
        coinLaw {ω : Coins | (fun i : Finset.Ico k (k + len) => ω i.val) ∈ F} := by
  have hiid : iIndepFun (fun (i : ℕ) (ω : Coins) => ω i) coinLaw :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hdis : Disjoint (Finset.range k) (Finset.Ico k (k + len)) := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    exact (Nat.not_le_of_lt (Finset.mem_range.mp h₁)) (Finset.mem_Ico.mp h₂).1
  have hi := hiid.indepFun_finset _ _ hdis (fun i => measurable_pi_apply i)
  exact hi.measure_inter_preimage_eq_mul P F hP hF

private def wideGapNativeExtendCoinSegment (S : Finset ℕ) (segment : S → unitInterval) : Coins :=
  fun i => if hi : i ∈ S then segment ⟨i, hi⟩ else 0

private theorem wideGapNativeExtendCoinSegment_measurable (S : Finset ℕ) :
    Measurable (wideGapNativeExtendCoinSegment S) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ S
  · simpa [wideGapNativeExtendCoinSegment, hi] using
      (@measurable_pi_apply (↥S) (fun _ => unitInterval) _ ⟨i, hi⟩)
  · simp [wideGapNativeExtendCoinSegment, hi]

theorem run_coin_measurable_prefix_cylinders {w : ℕ} (junk : ℕ → ℕ → BitVec w) (program : Program)
    (initial : Config w) (time : ℕ) (test : Config w → Prop) :
    ∃ P : (k : ℕ) → Set ((i : Finset.range k) → unitInterval),
      (∀ k, MeasurableSet (P k)) ∧
      ∀ k, {ω | test (run junk program ω initial time)} ∩
          {ω | (run junk program ω initial time).mem.coin = k} =
        {ω | (fun i : Finset.range k => ω i.val) ∈ P k} := by
  classical
  let extend (k : ℕ) (p : Finset.range k → unitInterval) : Coins :=
    extendCoinPrefix fun i : Fin k => p ⟨i.val, Finset.mem_range.mpr i.isLt⟩
  let P (k : ℕ) : Set ((i : Finset.range k) → unitInterval) :=
    {p | (run junk program (extend k p) initial time).mem.coin = k ∧
      test (run junk program (extend k p) initial time)}
  refine ⟨P, ?_, ?_⟩
  · intro k
    have measurableExtension : Measurable (extend k) :=
      (measurable_extend_coin_prefix k).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    let observe (out : Config w) : Bool := decide (out.mem.coin = k ∧ test out)
    have tested : MeasurableSet {ω | observe (run junk program ω initial time) = true} :=
      DiscreteLaw.fibers (DiscreteLaw.map (run_discrete junk program initial time) observe) true
    simpa only [P, observe, Set.preimage_ofPred_eq, decide_eq_true_eq] using tested.preimage measurableExtension
  · intro k
    rw [show {ω | test (run junk program ω initial time)} ∩
        {ω | (run junk program ω initial time).mem.coin = k} =
        {ω | (run junk program ω initial time).mem.coin = k ∧ test (run junk program ω initial time)} by
      ext ω
      exact and_comm]
    exact run_coin_cylinder junk program initial time k test

private theorem step_coin_le_succ {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) : (step junk P ω c).mem.coin ≤ c.mem.coin + 1 := by
  unfold step
  split
  · exact Nat.le_succ _
  · cases h : P[c.pc]? with
    | none => exact Nat.le_succ _
    | some ins =>
      dsimp only
      cases ins <;> repeat first | split | exact Nat.le_succ _ | exact le_rfl

private theorem step_coin_range_eq {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω ω' : Coins)
    (c : Config w) (h : ω c.mem.coin = ω' c.mem.coin) :
    step junk P ω c = step junk P ω' c := by
  let combined : Coins := fun i => if i < c.mem.coin then ω i else ω' i
  have first : step junk P ω c = step junk P combined c := by
    apply step_coin_prefix_eq
    intro j hj
    have fit := step_coin_le_succ junk P ω c
    by_cases prior : j < c.mem.coin
    · simp [combined, prior]
    · have atCoin : j = c.mem.coin := by omega
      simpa [combined, prior, atCoin] using h
  have second : step junk P combined c = step junk P ω' c := by
    by_cases hc : c.status = .running
    · cases instr : P[c.pc]? with
      | none => simp [step, hc, instr]
      | some op =>
        cases op <;> try (simp [step, hc, instr]; done)
        case unif dst bound =>
          have atCoin : combined c.mem.coin = ω' c.mem.coin := by simp [combined]
          simp [step, hc, instr, atCoin]
    · simp [step, hc]
  exact first.trans second

/-- A bounded run only depends on the window of coins starting at its
actual input cursor, with length at most the instruction budget. -/
theorem run_coin_window {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program)
    (ω ω' : Coins) (c : Config w) (k : ℕ)
    (agree : ∀ i, c.mem.coin ≤ i → i < c.mem.coin + k → ω i = ω' i) :
    run junk P ω c k = run junk P ω' c k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have one : step junk P ω c = step junk P ω' c :=
      step_coin_range_eq junk P ω ω' c (agree _ le_rfl (by omega))
    change (step junk P ω)^[k + 1] c = (step junk P ω')^[k + 1] c
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← one]
    apply ih
    intro i lower upper
    have first := step_coin_mono junk P ω c
    have last := step_coin_le_succ junk P ω c
    exact agree i (first.trans lower) (by omega)

/-- A bound valid for each admissible starting configuration of a second
program also holds conditionally on an observable event of a prior native run. -/
theorem nativeRun_conditional_bound {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (before after : Program) (initial : Config w) (first second : ℕ)
    (event : Config w → Prop) (input : Config w → Config w) (test : Config w → Prop)
    (cursor : ∀ c, (input c).mem.coin = c.mem.coin) (p : ENNReal)
    (uniform : ∀ c, event c → coinLaw {ω | test (run junk after ω (input c) second)} ≤ p) :
    let prior (ω : Coins) := run junk before ω initial first
    let E := {ω | event (prior ω)}
    coinLaw (E ∩ {ω | test (run junk after ω (input (prior ω)) second)}) ≤ coinLaw E * p := by
  classical
  intro prior E
  have dis := run_discrete junk before initial first
  let R := Set.range prior
  let _ : Countable R := (DiscreteLaw.countable dis).to_subtype
  let A (c : R) : Set Coins := {ω | event (prior ω) ∧ prior ω = c.val}
  let B (c : R) : Set Coins := {ω | test (run junk after ω (input c.val) second)}
  have beforeSplit (c : R) :
      ∃ P : Set (Finset.range c.val.mem.coin → unitInterval), MeasurableSet P ∧
        A c = {ω | (fun i : Finset.range c.val.mem.coin => ω i.val) ∈ P} := by
    obtain ⟨P, hp, he⟩ := run_coin_measurable_prefix_cylinders junk before initial first
      (fun x => event x ∧ x = c.val)
    refine ⟨P c.val.mem.coin, hp _, ?_⟩
    rw [← he c.val.mem.coin]
    ext ω
    change (event (prior ω) ∧ prior ω = c.val) ↔
      (event (prior ω) ∧ prior ω = c.val) ∧ (prior ω).mem.coin = c.val.mem.coin
    exact ⟨fun h => ⟨h, congrArg (fun x : Config w => x.mem.coin) h.2⟩, And.left⟩
  have afterSplit (c : R) :
      ∃ F : Set (Finset.Ico c.val.mem.coin (c.val.mem.coin + second) → unitInterval), MeasurableSet F ∧
        B c = {ω | (fun i : Finset.Ico c.val.mem.coin (c.val.mem.coin + second) => ω i.val) ∈ F} := by
    let k := c.val.mem.coin
    let S := Finset.Ico k (k + second)
    let extend := wideGapNativeExtendCoinSegment S
    let pred (ω : Coins) := decide (test (run junk after ω (input c.val) second))
    refine ⟨{t | pred (extend t) = true}, ?_, ?_⟩
    · have h := DiscreteLaw.fibers (DiscreteLaw.map (run_discrete junk after (input c.val) second)
        (fun cfg => decide (test cfg))) true
      exact h.preimage (wideGapNativeExtendCoinSegment_measurable _)
    · ext ω
      change test (run junk after ω (input c.val) second) ↔
        decide (test (run junk after (extend fun i => ω i.val) (input c.val) second)) = true
      rw [decide_eq_true_eq]
      have same := run_coin_window junk after ω (extend fun i => ω i.val) (input c.val) second (by
        intro i hi hj
        rw [cursor] at hi hj
        simp [extend, wideGapNativeExtendCoinSegment, show i ∈ S from Finset.mem_Ico.mpr ⟨hi, hj⟩])
      rw [← same]
  have measureA (c : R) : MeasurableSet (A c) := by
    obtain ⟨P, hp, eq⟩ := beforeSplit c
    rw [eq]
    exact hp.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply i.val)
  have measureB (c : R) : MeasurableSet (B c) := by
    obtain ⟨F, hf, eq⟩ := afterSplit c
    rw [eq]
    exact hf.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply i.val)
  have bound (c : R) : coinLaw (A c ∩ B c) ≤ coinLaw (A c) * p := by
    by_cases admissible : event c.val
    · have independent : coinLaw (A c ∩ B c) = coinLaw (A c) * coinLaw (B c) := by
        obtain ⟨P, hp, ap⟩ := beforeSplit c
        obtain ⟨F, hf, bf⟩ := afterSplit c
        rw [ap, bf]
        exact prefix_segment_independent _ _ P F hp hf
      rw [independent]
      gcongr
      exact uniform c.val admissible
    · have empty : A c = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω h
        exact admissible (h.2 ▸ h.1)
      rw [empty, Set.empty_inter, measure_empty, zero_mul]
  have disjointA : Pairwise (Function.onFun Disjoint A) := by
    intro a b distinct
    exact Set.disjoint_left.mpr fun _ ha hb => distinct (Subtype.ext (ha.2.symm.trans hb.2))
  have disjointAB : Pairwise (Function.onFun Disjoint (fun c : R => A c ∩ B c)) :=
    fun _ _ h => (disjointA h).mono Set.inter_subset_left Set.inter_subset_left
  have unionA : (⋃ c, A c) = E := by
    ext ω
    simp only [A, E, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨⟨prior ω, ⟨ω, rfl⟩⟩, h, rfl⟩⟩
  have unionAB : (⋃ c : R, A c ∩ B c) = E ∩ {ω | test (run junk after ω (input (prior ω)) second)} := by
    ext ω
    simp only [A, B, E, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨h, eq⟩, tested⟩ => ⟨h, eq.symm ▸ tested⟩,
      fun ⟨h, tested⟩ => ⟨⟨prior ω, ⟨ω, rfl⟩⟩, ⟨h, rfl⟩, tested⟩⟩
  rw [← unionAB, ← unionA, measure_iUnion disjointAB (fun c => (measureA c).inter (measureB c)),
    measure_iUnion disjointA measureA, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum bound

end DynStrings.Supplement.ConditionalRunProof

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (before after : Program) (initial : Config w) (first second : ℕ)
    (event : Config w → Prop) (input : Config w → Config w) (test : Config w → Prop)
    (cursor : ∀ c, (input c).mem.coin = c.mem.coin) (p : ENNReal)
    (uniform : ∀ c, event c → coinLaw {ω | test (run junk after ω (input c) second)} ≤ p) :
    let prior (ω : Coins) := run junk before ω initial first
    let E := {ω | event (prior ω)}
    coinLaw (E ∩ {ω | test (run junk after ω (input (prior ω)) second)}) ≤ coinLaw E * p := ConditionalRunProof.nativeRun_conditional_bound junk before after initial first second event input test cursor p uniform

#print axioms solution
