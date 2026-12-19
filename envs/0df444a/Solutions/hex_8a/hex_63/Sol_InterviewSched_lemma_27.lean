-- Prove2me | solution 1 for InterviewSched.lemma_27
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:22.229399+00:00
-- url     : https://prove2.me/submissions/e79e165a-6977-4e6d-87c7-7c8d37c1f046

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

open Classical MeasureTheory InterviewSched
open scoped ENNReal

variable {n m : ℕ} {I : Instance n m} {ω : ValueTable n m}

noncomputable section

private def law : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Set.Icc 0 1), ⟨by simp [Real.volume_Icc]⟩⟩

private theorem mean : (∫ x, x ∂(law : Measure ℝ)) = 1 / 2 := by
  change (∫ x in Set.Icc (0 : ℝ) 1, x) = 1 / 2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private theorem median :
    (law : Measure ℝ) {x | (∫ y, y ∂(law : Measure ℝ)) < x} = 1 / 2 := by
  rw [mean]
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioi (1 / 2)) = 1 / 2
  rw [Measure.restrict_apply measurableSet_Ioi,
    show Set.Ioi (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 by
      ext x; simp; intros; linarith,
    Real.volume_Ioc]
  norm_num [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos]

private theorem atomless (x : ℝ) : (law : Measure ℝ) {x} = 0 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) {x} = 0
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

private theorem supp : (law : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc 0 1)ᶜ = 0
  simp [Measure.restrict_apply]

private def market : Instance 8 8 where
  F := fun _ _ => law
  G := fun _ _ => law
  two_le_n := by decide
  two_le_m := by decide
  bound := 1
  F_support := fun _ _ => supp
  G_support := fun _ _ => supp
  F_noAtoms := fun _ _ => atomless
  G_noAtoms := fun _ _ => atomless
  F_median := fun _ _ => median
  G_median := fun _ _ => median

private theorem valV (i j : Fin 8) : market.V i j = 1 / 2 := mean
private theorem valU (i j : Fin 8) : market.U i j = 1 / 2 := mean

private def table : ValueTable 8 8 := (fun _ _ => 1 / 2, fun _ _ => 1 / 2)

private theorem bestSpec (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) {j : Fin m} (hj : (i, j) ∉ s.rej) :
    ∃ b, pickPosition I ω s i = some b ∧ (i, b) ∉ s.rej ∧
      ∀ c, (i, c) ∉ s.rej → vZ I ω s.Z i c ≤ vZ I ω s.Z i b := by
  unfold pickPosition
  generalize hl : List.finRange m = l
  have hmem : ∀ c : Fin m, c ∈ l := by simp [← hl]
  clear hl
  let f := fun (best : Option (Fin m)) (j : Fin m) =>
        if (i, j) ∈ s.rej then best else match best with
        | none => some j
        | some b => if vZ I ω s.Z i b < vZ I ω s.Z i j ∨
            (vZ I ω s.Z i j = vZ I ω s.Z i b ∧ posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b)
          then some j else some b
  suffices h : (l.foldl f none = none ∧ ∀ c ∈ l, (i, c) ∈ s.rej) ∨
      ∃ b, l.foldl f none = some b ∧ (i, b) ∉ s.rej ∧
        ∀ c ∈ l, (i, c) ∉ s.rej → vZ I ω s.Z i c ≤ vZ I ω s.Z i b by
    rcases h with h | ⟨b, hb, hn, hmax⟩
    · exact (hj (h.2 j (hmem j))).elim
    · exact ⟨b, hb, hn, fun c => hmax c (hmem c)⟩
  clear hmem
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [f] at *
    rcases ih with ⟨he, h⟩ | ⟨b, hb, hn, hmax⟩
    · by_cases ha : (i, a) ∈ s.rej
      · left
        rw [if_pos ha, he]
        simp only [List.mem_append, List.mem_singleton]
        exact ⟨trivial, fun c hc => hc.elim (h c) fun heq => heq.symm ▸ ha⟩
      · right
        rw [if_neg ha]
        rw [he]
        refine ⟨a, rfl, ha, ?_⟩
        intro c hc hnr
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact (hnr (h _ hc)).elim
        · exact le_rfl
    · right
      rw [hb]
      by_cases ha : (i, a) ∈ s.rej
      · rw [if_pos ha]
        refine ⟨b, rfl, hn, ?_⟩
        intro c hc hnr
        simp only [List.mem_append, List.mem_singleton] at hc
        exact hmax _ (hc.resolve_right fun h => hnr (h.symm ▸ ha)) hnr
      · rw [if_neg ha]
        dsimp only
        split
        · rename_i h
          have hba : vZ I ω s.Z i b ≤ vZ I ω s.Z i a :=
            h.elim (fun h => h.le) (fun h => h.1.ge)
          refine ⟨a, rfl, ha, ?_⟩
          intro c hc hnr
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact (hmax _ hc hnr).trans hba
          · exact le_rfl
        · rename_i h
          refine ⟨b, rfl, hn, ?_⟩
          intro c hc hnr
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hmax _ hc hnr
          · exact le_of_not_gt fun hlt => h (Or.inl hlt)

private noncomputable def score (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) (j : Fin m) : ℝ ×ₗ ((WithBot ℝ)ᵒᵈ ×ₗ (Fin m)ᵒᵈ) :=
  toLex (vZ I ω s.Z i j, toLex (OrderDual.toDual (posVal I ω s.Z s.μ j), OrderDual.toDual j))

private theorem best {s : State n m} {i : Fin n} {j : Fin m} (hr : s.rej = ∅)
    (hj : pickPosition I ω s i = some j) (c : Fin m) : score I ω s i c ≤ score I ω s i j := by
  let f := fun (best : Option (Fin m)) (j : Fin m) =>
    match best with
    | none => some j
    | some b => if vZ I ω s.Z i b < vZ I ω s.Z i j ∨
          (vZ I ω s.Z i j = vZ I ω s.Z i b ∧ posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b)
        then some j else some b
  have hf : (List.finRange m).foldl f none = some j := by
    simp [pickPosition, hr] at hj
    exact hj
  suffices aux : ∀ l : List (Fin m), l.Pairwise (· < ·) → l.foldl f none = some j →
      j ∈ l ∧ ∀ d ∈ l, score I ω s i d ≤ score I ω s i j by
    exact (aux _ (List.sortedLT_finRange m).pairwise hf).2 c (by simp)
  clear hf hj c
  intro l
  induction l using List.reverseRecOn generalizing j with
  | nil => simp
  | append_singleton l a ih =>
    intro ho he
    obtain ⟨hl, _, hla⟩ := List.pairwise_append.mp ho
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at he
    cases hb : l.foldl f none with
    | none =>
      have hn : l = [] := by
        clear ih ho hl hla he
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton l d _ =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hb
          dsimp only [f] at hb
          split at hb <;> first | contradiction | split at hb <;> contradiction
      rw [hb] at he
      change some a = some j at he
      cases he
      simp [hn]
    | some b =>
      obtain ⟨hm, hx⟩ := ih hl hb
      have hba := hla b hm a (by simp)
      rw [hb] at he
      dsimp only [f] at he
      split at he
      · rename_i h
        cases he
        have hs : score I ω s i b ≤ score I ω s i a := by
          simp only [score, Prod.Lex.toLex_le_toLex]
          exact h.imp id fun h => ⟨h.1.symm, Or.inl h.2⟩
        refine ⟨by simp, fun d hd => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact (hx _ hd).trans hs
        · exact le_rfl
      · rename_i h
        cases he
        refine ⟨by simp [hm], fun d hd => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hx _ hd
        · simp only [score, Prod.Lex.toLex_le_toLex]
          rcases (le_of_not_gt (fun hlt => h (Or.inl hlt))).lt_or_eq with hlt | heq
          · exact Or.inl hlt
          · right
            refine ⟨heq, ?_⟩
            rcases (le_of_not_gt (fun hlt => h (Or.inr ⟨heq, hlt⟩))).lt_or_eq with hlt | heqp
            · exact Or.inl hlt
            · exact Or.inr ⟨congrArg OrderDual.toDual heqp.symm, hba.le⟩

private theorem free_iff {μ : Matching n m} {j : Fin m} :
    partner μ j = none ↔ ∀ i, μ i ≠ some j := by
  simp [partner, List.find?_eq_none]

private theorem stopped {a b : ℕ} (h : step I ω (alg1Trace I ω a) = none) (hab : a ≤ b) :
    step I ω (alg1Trace I ω b) = none := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b _ ih =>
    unfold alg1Trace at ih ⊢
    rw [stateAt, ih]
    exact ih

private def diag (r a : ℕ) : State 8 8 :=
  ⟨fun i => if i.val < r then some i else none,
    Finset.univ.filter fun p => p.1 = p.2 ∧ p.1.val < a, ∅⟩

private theorem freeDiag (r a : ℕ) (i : Fin 8) :
    partner (diag r a).μ i = none ↔ r ≤ i.val := by
  rw [free_iff]
  constructor
  · intro h; simpa [diag] using h i
  · intro h j
    simp only [diag]
    split
    · intro he; obtain rfl := Option.some.inj he; omega
    · simp

private theorem selDiag (i : Fin 8) (a : ℕ) :
    selectApplicant (diag i.val a) = some i := by
  unfold selectApplicant
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨?_, i.val, by simp, by simp, ?_⟩
  · simp [IsActive, diag]
  · intro b hb
    simp [IsActive, diag]
    exact hb

private theorem pickDiag (i : Fin 8) (a : ℕ) :
    pickPosition market table (diag i.val a) i = some i := by
  obtain ⟨b, hb, _, _⟩ := bestSpec market table (diag i.val a) i (j := i) (by simp [diag])
  have hs := best (show (diag i.val a).rej = ∅ from rfl) hb i
  have hv (b : Fin 8) : vZ market table (diag i.val a).Z i b = 1 / 2 := by
    simp [vZ, valV, table]
  have hf := (freeDiag i.val a i).mpr le_rfl
  simp only [score, Prod.Lex.toLex_le_toLex, hv, lt_self_iff_false, false_or, true_and] at hs
  change posVal market table (diag i.val a).Z (diag i.val a).μ b <
      posVal market table (diag i.val a).Z (diag i.val a).μ i ∨
    posVal market table (diag i.val a).Z (diag i.val a).μ i =
      posVal market table (diag i.val a).Z (diag i.val a).μ b ∧ b ≤ i at hs
  cases he : partner (diag i.val a).μ b with
  | none =>
    have hi := (freeDiag i.val a b).mp he
    simp [posVal, hf, he] at hs
    exact hb.trans (congrArg some (le_antisymm hs hi))
  | some j => simp [posVal, hf, he] at hs

private theorem meeting (i : Fin 8) : step market table (diag i.val i.val) =
    some (⟨i, i, Act.interview⟩, diag i.val (i.val + 1)) := by
  have hz : (i,i) ∉ (diag i.val i.val).Z := by simp [diag]
  have hZ : insert (i,i) (diag i.val i.val).Z = (diag i.val (i.val + 1)).Z := by
    ext ⟨a,b⟩; simp [diag, Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.val_inj]; grind
  have hf := (freeDiag i.val i.val i).mpr le_rfl
  simp [step, selDiag, pickDiag, hz, posVal, hf, hZ]
  rfl

private theorem proposal (i : Fin 8) : step market table (diag i.val (i.val + 1)) =
    some (⟨i, i, Act.proposalAccepted⟩, diag (i.val + 1) (i.val + 1)) := by
  have hz : (i,i) ∈ (diag i.val (i.val + 1)).Z := by simp [diag]
  have hf := (freeDiag i.val (i.val + 1) i).mpr le_rfl
  have hm : acceptInto (diag i.val (i.val + 1)).μ i i = (diag (i.val+1) (i.val+1)).μ := by
    funext b
    by_cases h : b = i
    · simp [acceptInto, h, diag]
    · simp [acceptInto, h, diag, Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.val_inj]
  simp [step, selDiag, pickDiag, hz, posVal, hf, hm]
  rfl

private theorem traceEven (r : ℕ) (hr : r ≤ 8) :
    alg1Trace market table (2 * r) = diag r r := by
  induction r with
  | zero => simp [alg1Trace, stateAt, diag, State.empty]; rfl
  | succ r ih =>
    let i : Fin 8 := ⟨r, by omega⟩
    unfold alg1Trace at *
    rw [Nat.mul_succ, stateAt, stateAt, ih (by omega), meeting i]
    dsimp only
    rw [proposal i]

private theorem traceOdd (i : Fin 8) :
    alg1Trace market table (2 * i.val + 1) = diag i.val (i.val + 1) := by
  have h := traceEven i.val i.isLt.le
  unfold alg1Trace at *
  rw [stateAt, h, meeting i]

private theorem diagonal (t : ℕ) : ∀ p ∈ (alg1Trace market table t).Z, p.1 = p.2 := by
  have h (r a : ℕ) : ∀ p ∈ (diag r a).Z, p.1 = p.2 := by
    intro p hp; exact (Finset.mem_filter.mp hp).2.1
  by_cases ht : 16 ≤ t
  · have hs : alg1Trace market table t = diag 8 8 := by
      induction t, ht using Nat.le_induction with
      | base => exact traceEven 8 le_rfl
      | succ t _ ih =>
        have hn : selectApplicant (diag 8 8) = none := by
          simp [selectApplicant, List.find?_eq_none, IsActive, diag]
        unfold alg1Trace at *
        rw [stateAt, ih, step, hn]
    rw [hs]; exact h _ _
  · by_cases he : t = 2 * (t / 2)
    · rw [he, traceEven _ (by omega)]; exact h _ _
    · let i : Fin 8 := ⟨t / 2, by omega⟩
      rw [show t = 2 * i.val + 1 by dsimp [i]; omega, traceOdd]; exact h _ _

private theorem reached : ∃ t, alg1T0 market table 2 = some t ∧ t ≤ 16 := by
  have ht : step market table (alg1Trace market table 14) ≠ none := by
    rw [show 14 = 2 * 7 by decide, traceEven _ (by decide)]
    exact (meeting 7).trans_ne (by simp)
  have hn : 14 ≤ numIters market table State.empty := by
    unfold numIters
    cases h : (List.range (fuel1 8 8 + 1)).find?
        (fun t => (step market table (stateAt market table State.empty t)).isNone) with
    | none => decide
    | some q =>
      have hs := List.find?_some h
      simp only [Option.isNone_iff_eq_none] at hs
      change 14 ≤ q
      exact le_of_not_gt fun hlt => ht (stopped hs hlt.le)
  let p := fun q => decide (unmatchedPositions (alg1Trace market table q).μ = 2 - 1)
  let l := List.range (numIters market table State.empty + 1)
  have hp : p 14 = true := by
    have hc : (Finset.univ.filter (fun j : Fin 8 => 7 ≤ j.val)).card = 1 := by decide
    simp only [p, show 14 = 2 * 7 by decide, traceEven 7 (by decide), unmatchedPositions,
      freeDiag, hc, decide_eq_true_eq]
  cases he : l.find? p with
  | none => exact ((List.find?_eq_none.mp he 14 (List.mem_range.mpr (by omega))) hp).elim
  | some q =>
    refine ⟨q + 1, congrArg (Option.map (· + 1)) he, ?_⟩
    obtain ⟨_, r, hr, heq, hfirst⟩ := List.find?_eq_some_iff_getElem.mp he
    have hrq : r = q := by simpa [l] using heq
    by_contra h
    have hn := hfirst 14 (by omega)
    simp [l, hp] at hn

private theorem good : ¬ Alg1KBad market table 2 := by
  unfold Alg1KBad IsKBad
  apply not_not.mpr
  constructor
  · constructor
    · intro t i hi
      have h : appCount (alg1Trace market table t).Z i ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp q hq
        obtain ⟨hp, hpi⟩ := Finset.mem_filter.mp hp
        obtain ⟨hq, hqi⟩ := Finset.mem_filter.mp hq
        have := diagonal t p hp
        have := diagonal t q hq
        apply Prod.ext <;> grind
      omega
    · intro t i hi
      have h : posCount (alg1Trace market table t).Z i ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp q hq
        obtain ⟨hp, hpi⟩ := Finset.mem_filter.mp hp
        obtain ⟨hq, hqi⟩ := Finset.mem_filter.mp hq
        have := diagonal t p hp
        have := diagonal t q hq
        apply Prod.ext <;> grind
      omega
  · obtain ⟨t, ht, _⟩ := reached
    refine ⟨t, ht, ?_⟩
    simp [LikesPos, table, valU]

theorem solution : ¬ (∀ {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m + 1 < n + k) (ω : ValueTable n m) (hgood : ¬ Alg1KBad I ω k),
    ∀ t (e : StepInfo n m), FromT0 (alg1T0 I ω k) t → alg1Info I ω t = some e →
      alg1Q I ω k t ≤ k * (k - 1) →
      (e.IsProposal → LikesApp I ω (alg1Trace I ω (t - 1)).Z e.app e.pos) ∧
      (e.IsProposal → ((k : ℤ) ^ 3 - (alg1Q I ω k t : ℤ) ≤
        ((Finset.univ.filter fun j : Fin m => ¬ ∃ i, partner (alg1Trace I ω (t - 1)).μ j = some i ∧
          LikesPos I ω (alg1Trace I ω (t - 1)).Z j i).card : ℤ)))) := by
  intro hall
  have hI : market.BilaterallyExAnteEquiv := ⟨⟨_, valV⟩, ⟨_, valU⟩⟩
  have hf : FromT0 (alg1T0 market table 2) 16 := reached
  have he : alg1Info market table 16 = some ⟨7, 7, Act.proposalAccepted⟩ := by
    change (step market table (alg1Trace market table (2 * (7 : Fin 8).val + 1))).map Prod.fst = _
    rw [traceOdd, proposal]
    rfl
  have hq : alg1Q market table 2 16 ≤ 2 * (2 - 1) := by
    simp [alg1Q, LikeEachOther, LikesApp, table, valV]
  have hl := (hall market hI le_rfl 2 (by decide) (by decide) table good 16 _ hf he hq).1 (Or.inr rfl)
  have := hl.2
  simp [valV, table] at this
