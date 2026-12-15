-- Prove2me | solution 1 for ObliviousAdaptive172.Parallel.parallel_repetition_adaptive_framework
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:32:23.719424+00:00
-- url     : https://prove2.me/submissions/8deb91ee-7dbb-45c4-a4ec-3c820d85f015

import Mathlib
import Definitions.hex_67.hex_ab.Def_ObliviousAdaptive172_Parallel_parallelWrapper
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ObliviousAdaptive172.Parallel

open MeasureTheory

section aux
variable {U W R Q : Type}

lemma perform_inv (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U)
    (s : Snapshot Q W) :
    (perform A r i s).config = none → (perform A r i s).work = ⊤ := by
  intro h
  unfold perform at *
  rcases hc : s.config with _ | q
  · simp
  · simp only [hc] at h ⊢
    rcases hr : runToReturn A r i q with _ | z
    · simp
    · simp [hr] at h

lemma perform_work_le (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U)
    (s : Snapshot Q W) : s.work ≤ (perform A r i s).work := by
  unfold perform
  rcases hc : s.config with _ | q
  · simp
  · simp only
    rcases hr : runToReturn A r i q with _ | z
    · simp
    · simp

lemma machineRun_inv (A : PrivateTapeExecution U W R Q) (r : R) (h : List U) :
    (machineRun A r h).config = none → (machineRun A r h).work = ⊤ := by
  unfold machineRun
  have h0 : ∀ s : Snapshot Q W, (s.config = none → s.work = ⊤) →
      ∀ l : List U, ((l.foldl (fun s u => perform A r (some u) s) s).config = none →
        (l.foldl (fun s u => perform A r (some u) s) s).work = ⊤) := by
    intro s hs l
    induction l generalizing s with
    | nil => exact hs
    | cons u l ih => exact ih _ (perform_inv A r _ s)
  exact h0 _ (perform_inv A r _ _) h

lemma machineRun_work_le_append (A : PrivateTapeExecution U W R Q) (r : R) (h e : List U) :
    (machineRun A r h).work ≤ (machineRun A r (h ++ e)).work := by
  unfold machineRun
  rw [List.foldl_append]
  generalize (List.foldl (fun s u => perform A r (some u) s)
    (perform A r none ⟨some ⟨A.boot, fun _ => none⟩, none, 0⟩) h) = s
  induction e generalizing s with
  | nil => exact le_rfl
  | cons u e ih => exact (perform_work_le A r _ s).trans (ih _)

lemma machineRun_take_work_le (A : PrivateTapeExecution U W R Q) (r : R) (h : List U) (t : ℕ) :
    (machineRun A r (h.take t)).work ≤ (machineRun A r h).work := by
  conv_rhs => rw [← List.take_append_drop t h]
  exact machineRun_work_le_append A r _ _

lemma observation_eq_of_work (A : PrivateTapeExecution U W R Q) (r : R) (h : List U) (T : ℕ)
    (hw : (machineRun A r h).work ≤ T) :
    (machineRun A r h).observation = some (machineRun A r h).answer := by
  have : (machineRun A r h).config.isSome = true := by
    by_contra hc
    have hn : (machineRun A r h).config = none := by
      simpa using hc
    have := machineRun_inv A r h hn
    rw [this] at hw
    exact absurd hw (by simp)
  simp [Snapshot.observation, this]

/-! legality -/

lemma legal_nil (M : HistoryModel U) : M.Legal [] := by
  intro i hi; simp at hi

lemma legal_of_append (M : HistoryModel U) {h e : List U} (hl : M.Legal (h ++ e)) : M.Legal h := by
  intro i hi
  have := hl i (by simp; omega)
  simpa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] using this

lemma legal_take (M : HistoryModel U) {h : List U} (hl : M.Legal h) (t : ℕ) :
    M.Legal (h.take t) := by
  apply legal_of_append M (e := h.drop t)
  simpa using hl

lemma legal_append_single (M : HistoryModel U) {h : List U} {u : U} (hl : M.Legal h)
    (hp : M.permitted h u) : M.Legal (h ++ [u]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · have := hl i hlt
    simpa [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using this
  · subst heq
    simpa using hp

/-! interact -/

variable {Ξ : Type}

lemma interact_inv (observe : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (k : ℕ) : (interact observe π η k).history.length ≤ k ∧
      (¬ (interact observe π η k).stopped → (interact observe π η k).history.length = k) := by
  induction k with
  | zero =>
    simp only [interact]
    rcases observe [] with _ | o <;> simp
  | succ k ih =>
    simp only [interact]
    by_cases hs : (interact observe π η k).stopped
    · simp [hs]; omega
    · have hl := ih.2 hs
      simp only [hs, Bool.false_eq_true, if_false]
      rcases π η (interact observe π η k).history (interact observe π η k).observations with _ | u
      · simp; omega
      · simp only
        rcases observe ((interact observe π η k).history ++ [u]) with _ | o <;> simp <;> omega

lemma interact_step (observe : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (k : ℕ) : (interact observe π η (k+1)).history = (interact observe π η k).history ∨
      ∃ u, ¬ (interact observe π η k).stopped ∧
        π η (interact observe π η k).history (interact observe π η k).observations = some u ∧
        (interact observe π η (k+1)).history = (interact observe π η k).history ++ [u] := by
  simp only [interact]
  by_cases hs : (interact observe π η k).stopped
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, if_false]
    rcases hp : π η (interact observe π η k).history (interact observe π η k).observations
      with _ | u
    · left; simp
    · right
      refine ⟨u, by simp, rfl, ?_⟩
      simp only
      rcases observe ((interact observe π η k).history ++ [u]) with _ | o <;> simp

lemma interact_prefix (observe : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (k : ℕ) : ∀ j ≤ k, (interact observe π η j).history =
      (interact observe π η k).history.take j := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [interact]
    rcases observe [] with _ | o <;> simp
  | succ k ih =>
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hlt | heq
    · have hjk : j ≤ k := by omega
      rcases interact_step observe π η k with h | ⟨u, hs, _, h⟩
      · rw [h]; exact ih j hjk
      · rw [h, List.take_append_of_le_length]
        · exact ih j hjk
        · rw [(interact_inv observe π η k).2 hs]; exact hjk
    · subst heq
      rw [List.take_of_length_le]
      exact (interact_inv observe π η _).1

lemma interact_legal (M : HistoryModel U) (observe : List U → Option (Option W))
    (π : OutputPolicy U W Ξ) (hπ : AdmissiblePolicy M π) (η : Ξ) (k : ℕ) :
    M.Legal (interact observe π η k).history := by
  induction k with
  | zero =>
    simp only [interact]
    rcases observe [] with _ | o <;> simpa using legal_nil M
  | succ k ih =>
    rcases interact_step observe π η k with h | ⟨u, hs, hu, h⟩
    · rw [h]; exact ih
    · rw [h]; exact legal_append_single M ih (hπ _ _ _ _ ih hu)

lemma interact_hist_succ (o1 o2 : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (k : ℕ) (h : interact o1 π η k = interact o2 π η k) :
    (interact o1 π η (k+1)).history = (interact o2 π η (k+1)).history := by
  simp only [interact]
  rw [h]
  by_cases hs : (interact o2 π η k).stopped
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, if_false]
    rcases π η (interact o2 π η k).history (interact o2 π η k).observations with _ | u
    · simp
    · simp only
      rcases o1 ((interact o2 π η k).history ++ [u]) with _ | a <;>
      rcases o2 ((interact o2 π η k).history ++ [u]) with _ | b <;> simp

lemma interact_agree (o1 o2 : List U → Option (Option W)) (π : OutputPolicy U W Ξ) (η : Ξ)
    (K : ℕ) (hyp : ∀ j ≤ K, o1 (interact o2 π η j).history = o2 (interact o2 π η j).history) :
    interact o1 π η K = interact o2 π η K := by
  induction K with
  | zero =>
    have := hyp 0 le_rfl
    simp only [interact] at this ⊢
    rcases h2 : o2 [] with _ | b <;> simp [h2] at this ⊢ <;> simp [this]
  | succ K ih =>
    have ih' := ih (fun j hj => hyp j (by omega))
    have hK := hyp (K+1) le_rfl
    simp only [interact]
    rw [ih']
    by_cases hs : (interact o2 π η K).stopped
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, if_false]
      rcases hp : π η (interact o2 π η K).history (interact o2 π η K).observations with _ | u
      · simp
      · simp only
        have hh : (interact o2 π η (K+1)).history = (interact o2 π η K).history ++ [u] := by
          simp only [interact]
          simp only [hs, Bool.false_eq_true, if_false, hp]
          rcases o2 ((interact o2 π η K).history ++ [u]) with _ | b <;> simp
        rw [hh] at hK
        rw [hK]


lemma firstHit_eq_some_iff (P : List U → Prop) (h : List U) (t : ℕ) :
    firstHit P h = some t ↔ t ≤ h.length ∧ P (h.take t) ∧ ∀ s < t, ¬ P (h.take s) := by
  classical
  unfold firstHit
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, i, hi, hit, hlt⟩
    simp only [List.getElem_range, List.length_range] at hit hlt hi
    subst hit
    refine ⟨by omega, by simpa using hp, ?_⟩
    intro s hs
    have := hlt s hs
    simpa using this
  · rintro ⟨hl, hp, hlt⟩
    refine ⟨by simpa using hp, t, by simp; omega, by simp, ?_⟩
    intro j hj
    simpa using hlt j (by simpa using hj)

lemma firstHit_eq_none_iff (P : List U → Prop) (h : List U) :
    firstHit P h = none ↔ ∀ s ≤ h.length, ¬ P (h.take s) := by
  classical
  unfold firstHit
  rw [List.find?_eq_none]
  simp [Nat.lt_succ_iff]

section runfor
variable {U W R Q : Type}

lemma runFor_ticks_le (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U) :
    ∀ (k : ℕ) (s : Configuration Q W), (runFor A r i k s).ticks ≤ k := by
  intro k
  induction k with
  | zero => intro s; simp [runFor]
  | succ k ih =>
    intro s
    unfold runFor
    rcases hi : A.instruction r i s.control with q | ⟨q, a, w⟩ | ⟨q, a⟩ | ⟨q, o⟩
    · have := ih {s with control := q}; simp only [hi]; simp; omega
    · have := ih ⟨q, Function.update s.memory a (some w)⟩; simp only [hi]; simp; omega
    · have := ih ⟨q, Function.update s.memory a none⟩; simp only [hi]; simp; omega
    · simp only [hi]; simp

lemma runFor_answer_none (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U) :
    ∀ (k : ℕ) (s : Configuration Q W), (runFor A r i k s).returned = false →
      (runFor A r i k s).answer = none := by
  intro k
  induction k with
  | zero => intro s _; simp [runFor]
  | succ k ih =>
    intro s hr
    unfold runFor at hr ⊢
    rcases hi : A.instruction r i s.control with q | ⟨q, a, w⟩ | ⟨q, a⟩ | ⟨q, o⟩
    · simp only [hi] at hr ⊢; exact ih _ hr
    · simp only [hi] at hr ⊢; exact ih _ hr
    · simp only [hi] at hr ⊢; exact ih _ hr
    · simp only [hi] at hr; simp at hr

lemma runFor_mono (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U) :
    ∀ (k : ℕ) (s : Configuration Q W), (runFor A r i k s).returned = true →
      ∀ j, k ≤ j → runFor A r i j s = runFor A r i k s := by
  intro k
  induction k with
  | zero => intro s hr; simp [runFor] at hr
  | succ k ih =>
    intro s hr j hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    unfold runFor at hr ⊢
    rcases hi : A.instruction r i s.control with q | ⟨q, a, w⟩ | ⟨q, a⟩ | ⟨q, o⟩
    · simp only [hi] at hr ⊢
      rw [ih _ hr j (by omega)]
    · simp only [hi] at hr ⊢
      rw [ih _ hr j (by omega)]
    · simp only [hi] at hr ⊢
      rw [ih _ hr j (by omega)]
    · simp only [hi]

lemma runFor_min (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U) :
    ∀ (k : ℕ) (s : Configuration Q W), (runFor A r i k s).returned = true →
      ∃ k' ≤ k, (runFor A r i k' s).returned = true ∧ (runFor A r i k' s).ticks = k' ∧
        runFor A r i k s = runFor A r i k' s := by
  intro k
  induction k with
  | zero => intro s hr; simp [runFor] at hr
  | succ k ih =>
    intro s hr
    unfold runFor at hr
    rcases hi : A.instruction r i s.control with q | ⟨q, a, w⟩ | ⟨q, a⟩ | ⟨q, o⟩
    · simp only [hi] at hr
      obtain ⟨k', hk', h1, h2, h3⟩ := ih {s with control := q} hr
      refine ⟨k' + 1, by omega, ?_, ?_, ?_⟩
      · unfold runFor; simp only [hi]; exact h1
      · unfold runFor; simp only [hi]; simp [h2]
      · unfold runFor; simp only [hi]; rw [h3]
    · simp only [hi] at hr
      obtain ⟨k', hk', h1, h2, h3⟩ := ih ⟨q, Function.update s.memory a (some w)⟩ hr
      refine ⟨k' + 1, by omega, ?_, ?_, ?_⟩
      · unfold runFor; simp only [hi]; exact h1
      · unfold runFor; simp only [hi]; simp [h2]
      · unfold runFor; simp only [hi]; rw [h3]
    · simp only [hi] at hr
      obtain ⟨k', hk', h1, h2, h3⟩ := ih ⟨q, Function.update s.memory a none⟩ hr
      refine ⟨k' + 1, by omega, ?_, ?_, ?_⟩
      · unfold runFor; simp only [hi]; exact h1
      · unfold runFor; simp only [hi]; simp [h2]
      · unfold runFor; simp only [hi]; rw [h3]
    · refine ⟨1, by omega, ?_, ?_, ?_⟩
      · unfold runFor; simp only [hi]
      · unfold runFor; simp only [hi]
      · unfold runFor; simp only [hi]

/-- Specification of `runToReturn` against a fuel-bounded run. -/
lemma rtr_spec (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U)
    (s : Configuration Q W) (fuel : ℕ) :
    ((runFor A r i fuel s).returned = true ∧
      runToReturn A r i s = some (runFor A r i fuel s)) ∨
    ((runFor A r i fuel s).returned = false ∧
      (runToReturn A r i s = none ∨
        ∃ z, runToReturn A r i s = some z ∧ fuel < z.ticks)) := by
  classical
  unfold runToReturn
  by_cases hex : ∃ k, (runFor A r i k s).returned = true
  · rw [dif_pos hex]
    have hspec := Nat.find_spec hex
    have hmin : ∀ k, k < Nat.find hex → ¬ (runFor A r i k s).returned = true :=
      fun k hk => Nat.find_min hex hk
    obtain ⟨k', hk', h1, h2, h3⟩ := runFor_min A r i _ s hspec
    have hk'e : k' = Nat.find hex := by
      by_contra hne
      exact hmin k' (by omega) h1
    subst hk'e
    by_cases hf : (runFor A r i fuel s).returned = true
    · left
      refine ⟨hf, ?_⟩
      have hle : Nat.find hex ≤ fuel := Nat.find_min' hex hf
      rw [runFor_mono A r i _ s hspec fuel hle]
    · right
      refine ⟨by simpa using hf, Or.inr ⟨_, rfl, ?_⟩⟩
      rw [h2]
      by_contra hle
      apply hf
      have : Nat.find hex ≤ fuel := by omega
      rw [runFor_mono A r i _ s hspec fuel this]; exact hspec
  · rw [dif_neg hex]
    right
    refine ⟨?_, Or.inl rfl⟩
    by_contra hc
    exact hex ⟨fuel, by simpa using hc⟩
end runfor

section copy
variable {U W R Q : Type}

lemma perform_work_ge (A : PrivateTapeExecution U W R Q) (r : R) (i : Option U)
    (s : Snapshot Q W) : s.work + 1 ≤ (perform A r i s).work := by
  unfold perform
  rcases hc : s.config with _ | q
  · simp
  · simp only
    rcases hr : runToReturn A r i q with _ | z
    · simp
    · simp only
      have : s.work + 1 ≤ s.work + ((1 + z.ticks : ℕ) : ℕ∞) := by
        gcongr
        have : (1 : ℕ∞) ≤ ((1 + z.ticks : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : 1 ≤ 1 + z.ticks)
        exact this
      exact this

def Rel (T : ℕ) (s : CopyState Q W) (snap : Snapshot Q W) (st : Prop) : Prop :=
  (s.done = false → snap.config = some s.config ∧ snap.work = (s.time : ℕ∞) ∧ s.time ≤ T ∧
      snap.answer = none) ∧
  (s.done = true → st ∨ (T : ℕ∞) < snap.work)

lemma Rel_mono {T : ℕ} {s : CopyState Q W} {snap : Snapshot Q W} {st st' : Prop}
    (h : Rel T s snap st) (hs : st → st') : Rel T s snap st' :=
  ⟨h.1, fun hd => (h.2 hd).imp hs id⟩

lemma capped_step (A : PrivateTapeExecution U W R Q) (T : ℕ) (r : R) (input : Option U)
    (s : CopyState Q W) (snap : Snapshot Q W) (st : Prop) (hR : Rel T s snap st) :
    Rel T (cappedAction A T r input s).1 (perform A r input snap)
      (st ∨ (cappedAction A T r input s).2.1.isSome = true) ∧
    ∀ w, (cappedAction A T r input s).2.1 = some w → (perform A r input snap).answer = some w := by
  by_cases hd : s.done = true
  · have hc : cappedAction A T r input s = (s, none, 0) := by simp [cappedAction, hd]
    rw [hc]
    refine ⟨⟨fun h => by simp [hd] at h, fun _ => ?_⟩, by simp⟩
    rcases hR.2 hd with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (lt_of_lt_of_le h (by
        have := perform_work_ge A r input snap
        exact le_trans le_self_add this))
  · have hd' : s.done = false := by simpa using hd
    obtain ⟨hc, hw, ht, ha⟩ := hR.1 hd'
    by_cases hent : s.time + 1 > T
    · have hcc : cappedAction A T r input s = (⟨s.config, s.time + 1, true⟩, none, 1) := by
        simp [cappedAction, hd', hent]
      rw [hcc]
      refine ⟨⟨fun h => by simp at h, fun _ => Or.inr ?_⟩, by simp⟩
      have := perform_work_ge A r input snap
      rw [hw] at this
      refine lt_of_lt_of_le ?_ this
      exact_mod_cast hent
    · have hent' : ¬ (s.time + 1 > T) := hent
      have hcc : cappedAction A T r input s =
          (let z := runFor A r input (T + 1 - (s.time + 1)) s.config
           let time := (s.time + 1) + z.ticks
           let done := z.answer.isSome || !z.returned || decide (time > T)
           (⟨z.config, time, done⟩, z.answer, 1 + z.ticks)) := by
        simp [cappedAction, hd', hent']
      rw [hcc]
      simp only
      set fuel := T + 1 - (s.time + 1) with hfuel
      rcases rtr_spec A r input s.config fuel with ⟨hret, hrtr⟩ | ⟨hret, hrtr⟩
      · have hperf : perform A r input snap =
            ⟨some (runFor A r input fuel s.config).config, (runFor A r input fuel s.config).answer,
              snap.work + ((1 + (runFor A r input fuel s.config).ticks : ℕ) : ℕ∞)⟩ := by
          simp [perform, hc, hrtr]
        rw [hperf]
        set z := runFor A r input fuel s.config with hz
        have hwork : snap.work + ((1 + z.ticks : ℕ) : ℕ∞) = (((s.time + 1) + z.ticks : ℕ) : ℕ∞) := by
          rw [hw]; push_cast; ring
        refine ⟨⟨fun hdn => ?_, fun hdn => ?_⟩, fun w hw' => by simpa using hw'⟩
        · simp only [hret, Bool.not_true, Bool.or_false, Bool.or_eq_false_iff,
            decide_eq_false_iff_not, not_lt] at hdn
          simp only [hwork]
          exact ⟨trivial, trivial, hdn.2, by simpa using hdn.1⟩
        · simp only [hret, Bool.not_true, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_true_eq] at hdn
          rcases hdn with h | h
          · exact Or.inl (Or.inr h)
          · refine Or.inr ?_
            simp only [hwork]
            exact_mod_cast h
      · have hans := runFor_answer_none A r input fuel s.config hret
        rw [hans]
        refine ⟨⟨fun hdn => ?_, fun _ => Or.inr ?_⟩, by simp⟩
        · simp [hret] at hdn
        · rcases hrtr with h | ⟨z, hz, hlt⟩
          · have : perform A r input snap = ⟨none, none, ⊤⟩ := by simp [perform, hc, h]
            rw [this]; simp
          · have hperf : perform A r input snap = ⟨some z.config, z.answer,
                snap.work + ((1 + z.ticks : ℕ) : ℕ∞)⟩ := by simp [perform, hc, hz]
            rw [hperf]
            simp only
            rw [hw]
            have : T < s.time + (1 + z.ticks) := by omega
            exact_mod_cast this
end copy

section sweep
variable {U W R Q : Type}

def TimeInv (T : ℕ) (s : CopyState Q W) : Prop :=
  s.time ≤ T + 1 ∧ (s.done = false → s.time ≤ T)

lemma capped_time (A : PrivateTapeExecution U W R Q) (T : ℕ) (r : R) (input : Option U)
    (s : CopyState Q W) (hI : TimeInv T s) :
    TimeInv T (cappedAction A T r input s).1 ∧
    s.time + (cappedAction A T r input s).2.2 = (cappedAction A T r input s).1.time ∧
    (s.done = true → (cappedAction A T r input s).1.done = true) := by
  by_cases hd : s.done = true
  · have hc : cappedAction A T r input s = (s, none, 0) := by simp [cappedAction, hd]
    rw [hc]; exact ⟨hI, by simp, fun _ => hd⟩
  · have hd' : s.done = false := by simpa using hd
    have ht := hI.2 hd'
    by_cases hent : s.time + 1 > T
    · have hcc : cappedAction A T r input s = (⟨s.config, s.time + 1, true⟩, none, 1) := by
        simp [cappedAction, hd', hent]
      rw [hcc]
      refine ⟨⟨by simp; omega, by simp⟩, by simp, by simp⟩
    · have hcc : cappedAction A T r input s =
          (let z := runFor A r input (T + 1 - (s.time + 1)) s.config
           let time := (s.time + 1) + z.ticks
           let done := z.answer.isSome || !z.returned || decide (time > T)
           (⟨z.config, time, done⟩, z.answer, 1 + z.ticks)) := by
        simp [cappedAction, hd', hent]
      rw [hcc]
      simp only
      have hk := runFor_ticks_le A r input (T + 1 - (s.time + 1)) s.config
      refine ⟨⟨?_, ?_⟩, by omega, by simp [hd]⟩
      · simp only; omega
      · intro hdn
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hdn
        simpa using hdn.2

def tot (cs : List (R × CopyState Q W)) : ℕ := (cs.map (fun c => c.2.time)).sum
def ndone (cs : List (R × CopyState Q W)) : ℕ :=
  (cs.map (fun c => if c.2.done then 1 else 0)).sum

lemma sw_copies (A : PrivateTapeExecution U W R Q) (T : ℕ) (inp : Option U) :
    ∀ (cs : List (R × CopyState Q W)) (st : Option W),
    (sweepCopies A T inp cs st).copies =
      cs.map (fun c => (c.1, (cappedAction A T c.1 inp c.2).1)) := by
  intro cs
  induction cs with
  | nil => intro st; simp [sweepCopies]
  | cons c cs ih =>
    intro st
    simp only [sweepCopies, List.map_cons, ih]

lemma sw_work (A : PrivateTapeExecution U W R Q) (T : ℕ) (inp : Option U) :
    ∀ (cs : List (R × CopyState Q W)) (st : Option W), (∀ c ∈ cs, TimeInv T c.2) →
    (sweepCopies A T inp cs st).work + tot cs =
      10 * cs.length + tot (sweepCopies A T inp cs st).copies := by
  intro cs
  induction cs with
  | nil => intro st _; simp [sweepCopies, tot]
  | cons c cs ih =>
    intro st hI
    have h1 := ih (st.or (cappedAction A T c.1 inp c.2).2.1)
      (fun c' hc' => hI c' (List.mem_cons_of_mem _ hc'))
    have h2 := capped_time A T c.1 inp c.2 (hI c (List.mem_cons_self))
    simp only [sweepCopies, tot, List.map_cons, List.sum_cons, List.length_cons] at h1 h2 ⊢
    obtain ⟨_, h2, _⟩ := h2
    omega

lemma sw_done (A : PrivateTapeExecution U W R Q) (T : ℕ) (inp : Option U) :
    ∀ (cs : List (R × CopyState Q W)) (st : Option W), (∀ c ∈ cs, TimeInv T c.2) →
    ndone (sweepCopies A T inp cs st).copies = ndone cs + (sweepCopies A T inp cs st).newlyDone := by
  intro cs
  induction cs with
  | nil => intro st _; simp [sweepCopies, ndone]
  | cons c cs ih =>
    intro st hI
    have h1 := ih (st.or (cappedAction A T c.1 inp c.2).2.1)
      (fun c' hc' => hI c' (List.mem_cons_of_mem _ hc'))
    have h2 := (capped_time A T c.1 inp c.2 (hI c (List.mem_cons_self))).2.2
    simp only [sweepCopies, ndone, List.map_cons, List.sum_cons] at h1 ⊢
    by_cases hd : c.2.done = true
    · have := h2 hd
      simp [hd, this]; omega
    · have hd' : c.2.done = false := by simpa using hd
      by_cases hn : (cappedAction A T c.1 inp c.2).1.done = true
      · simp [hd', hn]; omega
      · have hn' : (cappedAction A T c.1 inp c.2).1.done = false := by simpa using hn
        simp [hd', hn']; omega

lemma sw_stored (A : PrivateTapeExecution U W R Q) (T : ℕ) (inp : Option U) :
    ∀ (cs : List (R × CopyState Q W)) (st : Option W),
    (st.isSome = true → (sweepCopies A T inp cs st).stored.isSome = true) ∧
    (∀ c ∈ cs, (cappedAction A T c.1 inp c.2).2.1.isSome = true →
      (sweepCopies A T inp cs st).stored.isSome = true) ∧
    (∀ w, (sweepCopies A T inp cs st).stored = some w → st = some w ∨
      ∃ c ∈ cs, (cappedAction A T c.1 inp c.2).2.1 = some w) := by
  intro cs
  induction cs with
  | nil => intro st; simp [sweepCopies]
  | cons c cs ih =>
    intro st
    obtain ⟨i1, i2, i3⟩ := ih (st.or (cappedAction A T c.1 inp c.2).2.1)
    simp only [sweepCopies]
    refine ⟨fun h => i1 (by simp [h]), ?_, ?_⟩
    · intro c' hc' h
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact i1 (by simp [h])
      · exact i2 c' hc' h
    · intro w hw
      rcases i3 w hw with h | ⟨c', hc', h⟩
      · rcases hq : st with _ | a
        · rw [hq] at h
          simp at h
          right; exact ⟨c, List.mem_cons_self, h⟩
        · left; rw [hq] at h; simpa using h
      · right; exact ⟨c', List.mem_cons_of_mem _ hc', h⟩
end sweep

section wstepsec
variable {U W R Q : Type}

lemma ndone_ofFn {L : ℕ} (g : Fin L → R × CopyState Q W) :
    ndone (List.ofFn g) = ∑ i, (if (g i).2.done then 1 else 0) := by
  unfold ndone
  rw [List.map_ofFn, List.sum_ofFn]; rfl

lemma wstep (A : PrivateTapeExecution U W R Q) (T L : ℕ) (inp : Option U)
    (tapes : Fin L → R) (snapOf : R → Snapshot Q W) (s : WrapperState R Q W)
    (f : Fin L → CopyState Q W)
    (hc : s.copies = List.ofFn (fun i => (tapes i, f i)))
    (hTI : ∀ i, TimeInv T (f i))
    (hdc : s.doneCount = ∑ i, (if (f i).done then 1 else 0))
    (hR : s.triggered = false → ∀ i, Rel T (f i) (snapOf (tapes i)) (s.stored.isSome = true)) :
    ∃ f' : Fin L → CopyState Q W,
      (wrapperAction A L T inp s).copies = List.ofFn (fun i => (tapes i, f' i)) ∧
      (∀ i, TimeInv T (f' i)) ∧
      (wrapperAction A L T inp s).doneCount = ∑ i, (if (f' i).done then 1 else 0) ∧
      ((wrapperAction A L T inp s).triggered = false → ∀ i,
        Rel T (f' i) (perform A (tapes i) inp (snapOf (tapes i)))
          ((wrapperAction A L T inp s).stored.isSome = true)) ∧
      ((wrapperAction A L T inp s).triggered = false →
        ¬ (L ≤ 4 * (wrapperAction A L T inp s).doneCount ∧
          (wrapperAction A L T inp s).stored.isSome = true)) ∧
      (∀ w, (wrapperAction A L T inp s).stored = some w → s.stored = some w ∨
        (s.triggered = false ∧ ∃ i, (perform A (tapes i) inp (snapOf (tapes i))).answer = some w)) ∧
      (s.triggered = true → (wrapperAction A L T inp s).triggered = true) := by
  by_cases ht : s.triggered = true
  · refine ⟨f, ?_, hTI, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wrapperAction, ht, hc, hdc]
  · have ht' : s.triggered = false := by simpa using ht
    have hRs := hR ht'
    have hmemf : ∀ c ∈ s.copies, ∃ i, c = (tapes i, f i) := by
      intro c hcm; rw [hc] at hcm
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hcm
      exact ⟨i, hi.symm⟩
    have hTIs : ∀ c ∈ s.copies, TimeInv T c.2 := by
      intro c hcm; obtain ⟨i, rfl⟩ := hmemf c hcm; exact hTI i
    set z := sweepCopies A T inp s.copies s.stored with hz
    have hzc : z.copies = List.ofFn (fun i => (tapes i, (cappedAction A T (tapes i) inp (f i)).1)) := by
      rw [hz, sw_copies, hc, List.map_ofFn]; rfl
    have hnd := sw_done A T inp s.copies s.stored hTIs
    have hdc' : s.doneCount + z.newlyDone =
        ∑ i, (if (cappedAction A T (tapes i) inp (f i)).1.done then 1 else 0) := by
      have e2 : ndone z.copies = ∑ i, (if (cappedAction A T (tapes i) inp (f i)).1.done then 1 else 0) := by
        rw [hzc, ndone_ofFn]
      have e3 : ndone s.copies = ∑ i, (if (f i).done then 1 else 0) := by
        rw [hc, ndone_ofFn]
      have e1 : ndone z.copies = ndone s.copies + z.newlyDone := hnd
      omega
    obtain ⟨st1, st2, st3⟩ := sw_stored A T inp s.copies s.stored
    have hact : wrapperAction A L T inp s =
        ⟨z.copies, z.stored, s.doneCount + z.newlyDone,
          decide (L ≤ 4 * (s.doneCount + z.newlyDone)) && z.stored.isSome, s.work + z.work + 10⟩ := by
      simp [wrapperAction, ht', hz]
    refine ⟨fun i => (cappedAction A T (tapes i) inp (f i)).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hact]; exact hzc
    · intro i; exact (capped_time A T (tapes i) inp (f i) (hTI i)).1
    · rw [hact]; exact hdc'
    · intro _ i
      rw [hact]
      simp only
      have := (capped_step A T (tapes i) inp (f i) (snapOf (tapes i)) _ (hRs i)).1
      refine Rel_mono this ?_
      rintro (h | h)
      · exact st1 h
      · exact st2 (tapes i, f i) (by rw [hc]; exact List.mem_ofFn.mpr ⟨i, rfl⟩) h
    · intro hf
      rw [hact] at hf ⊢
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
      simp only
      rintro ⟨h1, h2⟩
      rcases hf with h | h
      · exact h h1
      · simp [h2] at h
    · intro w hw
      rw [hact] at hw
      simp only at hw
      rcases st3 w hw with h | ⟨c, hcm, h⟩
      · exact Or.inl h
      · obtain ⟨i, rfl⟩ := hmemf c hcm
        right
        exact ⟨ht', i, (capped_step A T (tapes i) inp (f i) (snapOf (tapes i)) _ (hRs i)).2 w h⟩
    · intro h; exact absurd h ht
end wstepsec

section winv
variable {U W R Q : Type}

lemma parallelWrapper_concat (A : PrivateTapeExecution U W R Q) (L T : ℕ) (tapes : Fin L → R)
    (h : List U) (u : U) :
    parallelWrapper A L T tapes (h ++ [u]) =
      wrapperAction A L T (some u) (parallelWrapper A L T tapes h) := by
  unfold parallelWrapper
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma machineRun_concat (A : PrivateTapeExecution U W R Q) (r : R) (h : List U) (u : U) :
    machineRun A r (h ++ [u]) = perform A r (some u) (machineRun A r h) := by
  unfold machineRun
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma machineRun_nil (A : PrivateTapeExecution U W R Q) (r : R) :
    machineRun A r [] = perform A r none ⟨some ⟨A.boot, fun _ => none⟩, none, 0⟩ := by
  unfold machineRun; rfl

def WInv (A : PrivateTapeExecution U W R Q) (T L : ℕ) (tapes : Fin L → R) (h : List U)
    (s : WrapperState R Q W) : Prop :=
  ∃ f : Fin L → CopyState Q W,
    s.copies = List.ofFn (fun i => (tapes i, f i)) ∧
    (∀ i, TimeInv T (f i)) ∧
    s.doneCount = ∑ i, (if (f i).done then 1 else 0) ∧
    (s.triggered = false → ∀ i, Rel T (f i) (machineRun A (tapes i) h) (s.stored.isSome = true)) ∧
    (s.triggered = false → ¬ (L ≤ 4 * s.doneCount ∧ s.stored.isSome = true)) ∧
    (∀ w, s.stored = some w → ∃ i, ∃ h', h' <+: h ∧ (machineRun A (tapes i) h').answer = some w)

lemma winv_all (A : PrivateTapeExecution U W R Q) (T L : ℕ) (tapes : Fin L → R) :
    ∀ h : List U, WInv A T L tapes h (parallelWrapper A L T tapes h) := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    have hp : parallelWrapper A L T tapes [] =
        wrapperAction A L T none ⟨List.ofFn (fun i : Fin L => (tapes i,
          (⟨⟨A.boot, fun _ => none⟩, 0, false⟩ : CopyState Q W))), none, 0, false, L + 1⟩ := by
      unfold parallelWrapper; simp
    rw [hp]
    obtain ⟨f', h1, h2, h3, h4, h5, h6, _⟩ := wstep A T L none tapes
      (fun _ => ⟨some ⟨A.boot, fun _ => none⟩, none, 0⟩)
      ⟨List.ofFn (fun i : Fin L => (tapes i,
          (⟨⟨A.boot, fun _ => none⟩, 0, false⟩ : CopyState Q W))), none, 0, false, L + 1⟩
      (fun _ => ⟨⟨A.boot, fun _ => none⟩, 0, false⟩) rfl
      (fun i => ⟨by simp, by simp⟩) (by simp)
      (fun _ i => ⟨fun _ => ⟨rfl, by simp, by simp, rfl⟩, fun h => by simp at h⟩)
    refine ⟨f', h1, h2, h3, ?_, h5, ?_⟩
    · intro ht i
      rw [machineRun_nil]; exact h4 ht i
    · intro w hw
      rcases h6 w hw with h | ⟨_, i, hi⟩
      · simp at h
      · exact ⟨i, [], List.prefix_refl _, by rw [machineRun_nil]; exact hi⟩
  | append_singleton h u ih =>
    rw [parallelWrapper_concat]
    obtain ⟨f, hc, hTI, hdc, hR, hTr, hSt⟩ := ih
    obtain ⟨f', h1, h2, h3, h4, h5, h6, _⟩ := wstep A T L (some u) tapes
      (fun r => machineRun A r h) _ f hc hTI hdc hR
    refine ⟨f', h1, h2, h3, ?_, h5, ?_⟩
    · intro ht i
      rw [machineRun_concat]; exact h4 ht i
    · intro w hw
      rcases h6 w hw with h' | ⟨_, i, hi⟩
      · obtain ⟨i, h'', hp, ha⟩ := hSt w h'
        exact ⟨i, h'', hp.trans (List.prefix_append _ _), ha⟩
      · exact ⟨i, h ++ [u], List.prefix_refl _, by rw [machineRun_concat]; exact hi⟩
end winv

section wcons
variable {U W R Q : Type}

lemma wact_triggered (A : PrivateTapeExecution U W R Q) (L T : ℕ) (inp : Option U)
    (s : WrapperState R Q W) (ht : s.triggered = true) :
    (wrapperAction A L T inp s).triggered = true ∧ (wrapperAction A L T inp s).stored = s.stored := by
  simp [wrapperAction, ht]

lemma wrapper_fixed (A : PrivateTapeExecution U W R Q) (L T : ℕ) (tapes : Fin L → R)
    (h e : List U) (w : W)
    (hw : (parallelWrapper A L T tapes h).answer = some w) :
    (parallelWrapper A L T tapes (h ++ e)).answer = some w := by
  induction e using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton e u ih =>
    rw [← List.append_assoc, parallelWrapper_concat]
    unfold WrapperState.answer at ih ⊢
    by_cases ht : (parallelWrapper A L T tapes (h ++ e)).triggered = true
    · obtain ⟨h1, h2⟩ := wact_triggered A L T (some u) _ ht
      simp only [h1, h2, if_true]
      simpa [ht] using ih
    · simp [ht] at ih

lemma wrapper_trig_stored (A : PrivateTapeExecution U W R Q) (L T : ℕ) (tapes : Fin L → R) :
    ∀ h : List U, (parallelWrapper A L T tapes h).triggered = true →
      (parallelWrapper A L T tapes h).stored.isSome = true := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    intro ht
    have hp : parallelWrapper A L T tapes [] =
        wrapperAction A L T none ⟨List.ofFn (fun i : Fin L => (tapes i,
          (⟨⟨A.boot, fun _ => none⟩, 0, false⟩ : CopyState Q W))), none, 0, false, L + 1⟩ := by
      unfold parallelWrapper; simp
    rw [hp] at ht ⊢
    simp only [wrapperAction] at ht ⊢
    simp at ht
    simpa using ht.2
  | append_singleton h u ih =>
    rw [parallelWrapper_concat]
    intro ht
    by_cases hp : (parallelWrapper A L T tapes h).triggered = true
    · obtain ⟨h1, h2⟩ := wact_triggered A L T (some u) _ hp
      rw [h2]; exact ih hp
    · have hp' : (parallelWrapper A L T tapes h).triggered = false := by simpa using hp
      simp only [wrapperAction, hp', Bool.false_eq_true, if_false] at ht ⊢
      simp at ht
      simp [ht.2]

lemma wrapper_sound (M : HistoryModel U) (valid : List U → W → Prop)
    (A : PrivateTapeExecution U W R Q) (L T : ℕ) (tapes : Fin L → R) (m : ℕ) 
    (hsound : ∀ r h w, M.Legal h → h.length ≤ m → (machineRun A r h).answer = some w →
      valid h w ∧ M.Stable valid h w)
    (h : List U) (hl : M.Legal h) (hlen : h.length ≤ m) (w : W)
    (hw : (parallelWrapper A L T tapes h).answer = some w) : valid h w ∧ M.Stable valid h w := by
  have hst : (parallelWrapper A L T tapes h).stored = some w := by
    unfold WrapperState.answer at hw
    by_cases ht : (parallelWrapper A L T tapes h).triggered = true
    · simpa [ht] using hw
    · simp [ht] at hw
  obtain ⟨f, _, _, _, _, _, hS⟩ := winv_all A T L tapes h
  obtain ⟨i, h', ⟨e, he⟩, ha⟩ := hS w hst
  subst he
  have hl' : M.Legal h' := legal_of_append M hl
  have hlen' : h'.length ≤ m := by
    have := List.length_append (as := h') (bs := e); omega
  have hs := (hsound _ _ _ hl' hlen' ha).2
  refine ⟨hs e hl, ?_⟩
  intro e2 hl2
  have := hs (e ++ e2) (by simpa [List.append_assoc] using hl2)
  simpa [List.append_assoc] using this

lemma wrapper_complete (A : PrivateTapeExecution U W R Q) (L T : ℕ) (tapes : Fin L → R)
    (hh : List U) (hL : 1 ≤ L)
    (hG : L ≤ 4 * (Finset.univ.filter (fun i : Fin L =>
      (machineRun A (tapes i) hh).work ≤ T ∧
        (machineRun A (tapes i) hh).answer.isSome = true)).card) :
    ∃ w, (parallelWrapper A L T tapes hh).answer = some w := by
  by_cases ht : (parallelWrapper A L T tapes hh).triggered = true
  · have := wrapper_trig_stored A L T tapes hh ht
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp this
    exact ⟨w, by simp [WrapperState.answer, ht, hw]⟩
  · exfalso
    have ht' : (parallelWrapper A L T tapes hh).triggered = false := by simpa using ht
    obtain ⟨f, _, _, hdc, hR, hTr, _⟩ := winv_all A T L tapes hh
    have hR := hR ht'
    have hTr := hTr ht'
    set s := parallelWrapper A L T tapes hh
    have hdone : ∀ i, ((machineRun A (tapes i) hh).work ≤ T ∧
        (machineRun A (tapes i) hh).answer.isSome = true) →
        (f i).done = true ∧ s.stored.isSome = true := by
      rintro i ⟨hw, hans⟩
      have hd : (f i).done = true := by
        by_contra hd
        have hd' : (f i).done = false := by simpa using hd
        have := (hR i).1 hd' |>.2.2.2
        rw [this] at hans; simp at hans
      refine ⟨hd, ?_⟩
      rcases (hR i).2 hd with h | h
      · exact h
      · exfalso
        have : ((machineRun A (tapes i) hh).work) ≤ (T : ℕ∞) := by exact_mod_cast hw
        exact absurd h (not_lt.mpr this)
    have hpos : 0 < (Finset.univ.filter (fun i : Fin L =>
      (machineRun A (tapes i) hh).work ≤ T ∧
        (machineRun A (tapes i) hh).answer.isSome = true)).card := by omega
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos
    have hst := (hdone i0 (Finset.mem_filter.mp hi0).2).2
    apply hTr
    refine ⟨?_, hst⟩
    rw [hdc]
    refine le_trans hG ?_
    rw [Finset.card_filter]
    have : ∑ i : Fin L, (if ((machineRun A (tapes i) hh).work ≤ T ∧
        (machineRun A (tapes i) hh).answer.isSome = true) then 1 else 0) ≤
        ∑ i : Fin L, (if (f i).done then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hg : ((machineRun A (tapes i) hh).work ≤ T ∧
        (machineRun A (tapes i) hh).answer.isSome = true)
      · simp [hg, (hdone i hg).1]
      · simp [hg]
    omega
end wcons

section wwork
variable {U W R Q : Type}

lemma tot_ofFn {L : ℕ} (g : Fin L → R × CopyState Q W) :
    tot (List.ofFn g) = ∑ i, (g i).2.time := by
  unfold tot
  rw [List.map_ofFn, List.sum_ofFn]; rfl

lemma wwork_step (A : PrivateTapeExecution U W R Q) (T L : ℕ) (inp : Option U)
    (tapes : Fin L → R) (s : WrapperState R Q W) (f : Fin L → CopyState Q W)
    (hc : s.copies = List.ofFn (fun i => (tapes i, f i)))
    (hTI : ∀ i, TimeInv T (f i)) :
    (wrapperAction A L T inp s).work + tot s.copies ≤
      s.work + tot (wrapperAction A L T inp s).copies + (10 * L + 10) := by
  by_cases ht : s.triggered = true
  · simp only [wrapperAction, ht, if_true]; omega
  · have ht' : s.triggered = false := by simpa using ht
    have hTIs : ∀ c ∈ s.copies, TimeInv T c.2 := by
      intro c hcm; rw [hc] at hcm
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hcm
      rw [← hi]; exact hTI i
    have := sw_work A T inp s.copies s.stored hTIs
    have hlen : s.copies.length = L := by rw [hc]; simp
    simp only [wrapperAction, ht', Bool.false_eq_true, if_false]
    rw [hlen] at this
    omega

lemma wwork_all (A : PrivateTapeExecution U W R Q) (T L : ℕ) (tapes : Fin L → R) :
    ∀ h : List U, (parallelWrapper A L T tapes h).work ≤
      tot (parallelWrapper A L T tapes h).copies + (L + 1) + (h.length + 1) * (10 * L + 10) := by
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    have hp : parallelWrapper A L T tapes [] =
        wrapperAction A L T none ⟨List.ofFn (fun i : Fin L => (tapes i,
          (⟨⟨A.boot, fun _ => none⟩, 0, false⟩ : CopyState Q W))), none, 0, false, L + 1⟩ := by
      unfold parallelWrapper; simp
    rw [hp]
    have := wwork_step A T L none tapes
      ⟨List.ofFn (fun i : Fin L => (tapes i,
          (⟨⟨A.boot, fun _ => none⟩, 0, false⟩ : CopyState Q W))), none, 0, false, L + 1⟩
      (fun _ => ⟨⟨A.boot, fun _ => none⟩, 0, false⟩) rfl (fun i => ⟨by simp, by simp⟩)
    simp only [tot_ofFn] at this
    simp at this ⊢
    omega
  | append_singleton h u ih =>
    rw [parallelWrapper_concat]
    obtain ⟨f, hc, hTI, _⟩ := winv_all A T L tapes h
    have := wwork_step A T L (some u) tapes _ f hc hTI
    simp only [List.length_append, List.length_singleton]
    have e : (h.length + 1 + 1) * (10 * L + 10) = (h.length + 1) * (10 * L + 10) + (10 * L + 10) := by ring
    rw [e]
    omega

lemma wrapper_work_le (A : PrivateTapeExecution U W R Q) (T L : ℕ) (tapes : Fin L → R)
    (h : List U) (hL : 1 ≤ L) (hlen : h.length + 1 ≤ T) :
    (parallelWrapper A L T tapes h).work ≤ 24 * L * T := by
  have h1 := wwork_all A T L tapes h
  obtain ⟨f, hc, hTI, _⟩ := winv_all A T L tapes h
  have h2 : tot (parallelWrapper A L T tapes h).copies ≤ L * (T + 1) := by
    rw [hc, tot_ofFn]
    calc ∑ i, (f i).time ≤ ∑ _i : Fin L, (T + 1) := Finset.sum_le_sum (fun i _ => (hTI i).1)
      _ = L * (T + 1) := by simp
  have hT : 1 ≤ T := by omega
  have h3 : (h.length + 1) * (10 * L + 10) ≤ T * (20 * L) := by
    apply Nat.mul_le_mul hlen; omega
  have h4 : L * (T + 1) ≤ 2 * L * T := by nlinarith
  have h5 : L + 1 ≤ 2 * L * T := by nlinarith
  nlinarith
end wwork

section chernoff
variable {R : Type} [MeasurableSpace R]

lemma exp_num_ineq (L : ℕ) :
    (11 / 5 : ℝ) ^ L ≤ Real.exp (-(L : ℝ) / 32) * Real.exp ((3 * (L : ℝ) / 4) * Real.log 3) := by
  have h1 : Real.exp (1 / 8) ≤ 8 / 7 := by
    have := Real.add_one_le_exp (-(1 / 8 : ℝ))
    have h2 : Real.exp (1 / 8) * Real.exp (-(1 / 8)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos (1 / 8 : ℝ)
    nlinarith
  have h4 : 4 * Real.log (11 / 5) + 1 / 8 ≤ 3 * Real.log 3 := by
    have e1 : Real.exp (4 * Real.log (11 / 5) + 1 / 8) = (11 / 5 : ℝ) ^ 4 * Real.exp (1 / 8) := by
      rw [Real.exp_add]
      have := Real.exp_nat_mul (Real.log (11 / 5)) 4
      push_cast at this
      rw [this, Real.exp_log (by norm_num)]
    have e2 : Real.exp (3 * Real.log 3) = 27 := by
      have := Real.exp_nat_mul (Real.log 3) 3
      push_cast at this
      rw [this, Real.exp_log (by norm_num)]; norm_num
    have : Real.exp (4 * Real.log (11 / 5) + 1 / 8) ≤ Real.exp (3 * Real.log 3) := by
      rw [e1, e2]
      calc (11 / 5 : ℝ) ^ 4 * Real.exp (1 / 8) ≤ (11 / 5 : ℝ) ^ 4 * (8 / 7) := by
            gcongr
        _ ≤ 27 := by norm_num
    exact Real.exp_le_exp.mp this
  have h5 : (11 / 5 : ℝ) ^ L = Real.exp ((L : ℝ) * Real.log (11 / 5)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h5, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith

end chernoff

section chernoff2
variable {R : Type} [MeasurableSpace R]

open Classical in
lemma chernoff (μ : Measure R) [IsProbabilityMeasure μ] (G : Set R) (hG : MeasurableSet G)
    (hμ : μ Gᶜ ≤ ENNReal.ofReal (3 / 5)) (L : ℕ) :
    (Measure.pi (fun _ : Fin L => μ))
      {x | 4 * (Finset.univ.filter (fun i : Fin L => x i ∈ G)).card < L} ≤
      ENNReal.ofReal (Real.exp (-(L : ℝ) / 32)) := by
  classical
  set g : R → ℝ := fun r => if r ∈ G then 1 else 3 with hg
  have hgm : Measurable g := Measurable.ite hG measurable_const measurable_const
  have hgc : MeasurableSet Gᶜ := hG.compl
  have hgeq : g = fun r => 1 + 2 * Gᶜ.indicator (fun _ => (1 : ℝ)) r := by
    ext r
    by_cases h : r ∈ G <;> simp [hg, Set.indicator, h] <;> norm_num
  have hrealc : μ.real Gᶜ ≤ 3 / 5 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
    simpa [measureReal_def, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3 / 5)] using this
  have hint : ∫ r, g r ∂μ ≤ 11 / 5 := by
    have hind : Integrable (Gᶜ.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_indicator_iff hgc).2 (integrable_const 1).integrableOn
    rw [hgeq]
    rw [integral_add (integrable_const 1) (hind.const_mul 2)]
    rw [integral_const_mul, integral_indicator_const _ hgc]
    simp
    linarith
  have hint0 : 0 ≤ ∫ r, g r ∂μ := by
    apply integral_nonneg; intro r; simp only [hg]; split_ifs <;> norm_num
  set Y : (Fin L → R) → ℝ := fun x => ∏ i, g (x i) with hY
  have hYm : Measurable Y := Finset.measurable_prod _ (fun i _ => hgm.comp (measurable_pi_apply i))
  have hY0 : ∀ x, 0 ≤ Y x := fun x => Finset.prod_nonneg (fun i _ => by
    simp only [hg]; split_ifs <;> norm_num)
  have hYint : Integrable Y (Measure.pi (fun _ : Fin L => μ)) := by
    refine Integrable.of_bound hYm.aestronglyMeasurable (3 ^ L) (Filter.Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hY0 x)]
    calc Y x ≤ ∏ _i : Fin L, (3 : ℝ) := Finset.prod_le_prod (fun i _ => by
          simp only [hg]; split_ifs <;> norm_num) (fun i _ => by simp only [hg]; split_ifs <;> norm_num)
      _ = 3 ^ L := by simp
  have hEY : ∫ x, Y x ∂(Measure.pi (fun _ : Fin L => μ)) ≤ (11 / 5) ^ L := by
    have := integral_fintype_prod_eq_prod (μ := fun _ : Fin L => μ) (fun _ r => g r)
    simp only [hY]
    rw [this]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ hint0 hint L
  set s : ℝ := Real.exp ((3 * (L : ℝ) / 4) * Real.log 3) with hs
  have hspos : 0 < s := Real.exp_pos _
  have hsub : {x : Fin L → R | 4 * (Finset.univ.filter (fun i : Fin L => x i ∈ G)).card < L} ⊆
      {x | s ≤ Y x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
      (fun i => x i ∈ G)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hYx : Y x = (3 : ℝ) ^ (Finset.univ.filter (fun i : Fin L => ¬ x i ∈ G)).card := by
      simp only [hY, hg]
      rw [Finset.prod_ite]
      simp
    rw [hYx]
    set X := (Finset.univ.filter (fun i : Fin L => ¬ x i ∈ G)).card
    have hX : (3 * (L : ℝ) / 4) ≤ X := by
      have : 3 * L ≤ 4 * X := by omega
      have : (3 * L : ℝ) ≤ 4 * X := by exact_mod_cast this
      linarith
    have h3 : (3 : ℝ) ^ X = Real.exp ((X : ℝ) * Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h3, hs]
    apply Real.exp_le_exp.mpr
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    nlinarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi (fun _ : Fin L => μ))
    (Filter.Eventually.of_forall hY0) hYint s
  have hfin : (Measure.pi (fun _ : Fin L => μ))
      {x : Fin L → R | 4 * (Finset.univ.filter (fun i : Fin L => x i ∈ G)).card < L} ≠ ⊤ :=
    measure_ne_top _ _
  have hreal : (Measure.pi (fun _ : Fin L => μ)).real
      {x : Fin L → R | 4 * (Finset.univ.filter (fun i : Fin L => x i ∈ G)).card < L} ≤
      Real.exp (-(L : ℝ) / 32) := by
    have h1 := measureReal_mono (μ := Measure.pi (fun _ : Fin L => μ)) hsub (measure_ne_top _ _)
    have h2 := exp_num_ineq L
    have h3 : s * (Measure.pi (fun _ : Fin L => μ)).real
      {x : Fin L → R | 4 * (Finset.univ.filter (fun i : Fin L => x i ∈ G)).card < L} ≤ (11 / 5) ^ L := by
      calc _ ≤ s * (Measure.pi (fun _ : Fin L => μ)).real {x | s ≤ Y x} :=
            mul_le_mul_of_nonneg_left h1 hspos.le
        _ ≤ _ := hmk
        _ ≤ _ := hEY
    by_contra hcon
    push_neg at hcon
    have := mul_lt_mul_of_pos_left hcon hspos
    nlinarith [mul_comm s (Real.exp (-(L : ℝ) / 32))]
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal
end chernoff2

section fiber
variable {U W R Q : Type}

lemma machineRun_work_ge_len (A : PrivateTapeExecution U W R Q) (r : R) (h : List U) :
    ((h.length + 1 : ℕ) : ℕ∞) ≤ (machineRun A r h).work := by
  induction h using List.reverseRecOn with
  | nil =>
    rw [machineRun_nil]
    have := perform_work_ge A r none (⟨some ⟨A.boot, fun _ => none⟩, none, 0⟩ : Snapshot Q W)
    simpa using this
  | append_singleton h u ih =>
    rw [machineRun_concat]
    have := perform_work_ge A r (some u) (machineRun A r h)
    calc ((((h ++ [u]).length + 1 : ℕ)) : ℕ∞) = ((h.length + 1 : ℕ) : ℕ∞) + 1 := by
          simp [Nat.add_assoc]; push_cast; ring
      _ ≤ (machineRun A r h).work + 1 := by gcongr
      _ ≤ _ := this

variable {Ξ : Type}

/-- prefix agreement between the true interaction and the all-`none` interaction -/
lemma agree_pref (A : PrivateTapeExecution U W R Q) (L T m : ℕ) (π : OutputPolicy U W Ξ) (ξ : Ξ)
    (x : Fin L → R) :
    let o1 : List U → Option (Option W) := fun h => some (parallelWrapper A L T x h).answer
    let o0 : List U → Option (Option W) := fun _ => some none
    ∀ t, t ≤ (interact o1 π ξ m).history.length →
      (parallelWrapper A L T x ((interact o1 π ξ m).history.take t)).answer = none →
      ∀ j ≤ t, (interact o1 π ξ m).history.take j = (interact o0 π ξ m).history.take j := by
  intro o1 o0 t ht hans
  set H := (interact o1 π ξ m).history with hH
  set h0 := (interact o0 π ξ m).history with hh0
  have hlenm : H.length ≤ m := (interact_inv o1 π ξ m).1
  have hnone : ∀ i ≤ t, (parallelWrapper A L T x (H.take i)).answer = none := by
    intro i hi
    by_contra hne
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
    have := wrapper_fixed A L T x (H.take i) ((H.take t).drop i) w hw
    have hsplit : H.take i ++ (H.take t).drop i = H.take t := by
      have := List.take_append_drop i (H.take t)
      rw [List.take_take, Nat.min_eq_left hi] at this
      exact this
    rw [hsplit, hans] at this
    simp at this
  have key : ∀ j, j ≤ t → ∀ i ≤ j, H.take i = h0.take i := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      simp
    | succ j ih =>
      intro hj i hi
      have ih' := ih (by omega)
      by_cases hij : i ≤ j
      · exact ih' i hij
      · obtain rfl : i = j + 1 := by omega
        have hjm : j + 1 ≤ m := by omega
        have hag : interact o1 π ξ j = interact o0 π ξ j := by
          apply interact_agree
          intro i' hi'
          rw [interact_prefix o0 π ξ m i' (by omega)]
          rw [← ih' i' hi']
          simp only [o1, o0]
          rw [hnone i' (by omega)]
        have h1 := interact_hist_succ o1 o0 π ξ j hag
        rw [interact_prefix o1 π ξ m (j + 1) hjm, interact_prefix o0 π ξ m (j + 1) hjm] at h1
        exact h1
  intro j hj
  exact key t le_rfl j hj

end fiber

section fiber2
variable {U W R Q : Type} {Ξ : Type}

lemma compl_real_le [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ] (E : Set R)
    (hE : MeasurableSet E) (p : ℝ) (hp : ENNReal.ofReal p ≤ μ E) : μ.real Eᶜ ≤ 1 - p := by
  rw [probReal_compl_eq_one_sub hE]
  have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hp
  simp only [measureReal_def]
  linarith

lemma exp_le_rpow (n : ℕ) (c : ℝ) (hn : 2 ≤ n) (hc : 0 < c) (L : ℕ)
    (hL : 64 * (c + 1) * Real.log n ≤ L) :
    Real.exp (-(L : ℝ) / 32) ≤ (n : ℝ) ^ (-c) := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [Real.rpow_def_of_pos hn']
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  nlinarith

lemma fiber_bound [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
    (M : HistoryModel U) (exactP : List U → Prop) (valid : List U → W → Prop)
    (A : PrivateTapeExecution U W R Q) (n : ℕ) (b c : ℝ) (T m L : ℕ)
    (hn : 2 ≤ n) (hc : 0 < c) (hb10 : (n : ℝ) ^ (-b) ≤ 1 / 10)
    (hLge : 64 * (c + 1) * Real.log n ≤ L) (hL1 : 1 ≤ L)
    (hweak : WeakStableCertifying M exactP valid μ A n b T m)
    (π : OutputPolicy U W Ξ) (hπ : AdmissiblePolicy M π) (ξ : Ξ) :
    (Measure.pi (fun _ : Fin L => μ))
      {x | ∃ t, exactP ((interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take t) ∧
        (parallelWrapper A L T x
          ((interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take t)).answer = none}
      ≤ ENNReal.ofReal ((n : ℝ) ^ (-c)) := by
  classical
  obtain ⟨hmE, hmV, himpl, hwork, hsound, hcomp⟩ := hweak
  set o0 : List U → Option (Option W) := fun _ => some none with ho0
  set h0 := (interact o0 π ξ m).history with hh0
  have hleg0 : M.Legal h0 := interact_legal M o0 π hπ ξ m
  have hlen0 : h0.length ≤ m := (interact_inv o0 π ξ m).1
  -- reduce a bad time to a time within the length
  have hred : ∀ x : Fin L → R, ∀ t,
      exactP ((interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take t) →
      (parallelWrapper A L T x
        ((interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take t)).answer
          = none →
      ∃ t', t' ≤ (interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.length ∧
        exactP ((interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take t') ∧
        (parallelWrapper A L T x
          ((interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take t')).answer
            = none ∧
        ∀ j ≤ t', (interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take j
            = h0.take j := by
    intro x t hP hans
    set H := (interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history with hH
    have e : H.take t = H.take (min t H.length) := List.take_eq_take_min
    refine ⟨min t H.length, min_le_right _ _, by rw [← e]; exact hP, by rw [← e]; exact hans, ?_⟩
    exact agree_pref A L T m π ξ x (min t H.length) (min_le_right _ _) (by rw [← e]; exact hans)
  by_cases hfh : firstHit exactP h0 = none
  · have hempty : {x : Fin L → R | ∃ t, exactP ((interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take t) ∧
        (parallelWrapper A L T x
          ((interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history.take t)).answer = none}
        = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, hP, hans⟩
      obtain ⟨t', ht', hP', _, hag⟩ := hred x t hP hans
      have h1 := hag t' le_rfl
      rw [h1] at hP'
      have := (firstHit_eq_none_iff exactP h0).mp hfh t' (by
        have hl := congrArg List.length h1
        simp only [List.length_take] at hl
        omega)
      exact this hP'
    rw [hempty]; simp
  · obtain ⟨t1, ht1⟩ := Option.ne_none_iff_exists'.mp hfh
    obtain ⟨ht1len, ht1P, ht1min⟩ := (firstHit_eq_some_iff exactP h0 t1).mp ht1
    set hh := h0.take t1 with hhh
    have hlegh : M.Legal hh := legal_take M hleg0 t1
    have hlenh : hh.length ≤ m := by simp [hhh]; omega
    obtain ⟨Ew, hEwm, hEwp, hEwg⟩ := hwork hh hlegh hlenh
    obtain ⟨Ec, hEcm, hEcp, hEcg⟩ := hcomp hh hlegh hlenh ht1P
    set G := Ew ∩ Ec with hG
    have hGm : MeasurableSet G := hEwm.inter hEcm
    have hGc : μ.real Gᶜ ≤ 3 / 5 := by
      have h1 := compl_real_le μ Ew hEwm _ hEwp
      have h2 := compl_real_le μ Ec hEcm _ hEcp
      have h3 : μ.real Gᶜ ≤ μ.real Ewᶜ + μ.real Ecᶜ := by
        rw [hG, Set.compl_inter]; exact measureReal_union_le _ _
      linarith
    have hGc' : μ Gᶜ ≤ ENNReal.ofReal (3 / 5) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Gᶜ)]
      exact ENNReal.ofReal_le_ofReal hGc
    refine le_trans (measure_mono ?_) ((chernoff μ G hGm hGc' L).trans
      (ENNReal.ofReal_le_ofReal (exp_le_rpow n c hn hc L hLge)))
    intro x hx
    rcases hx with ⟨t, hP, hans⟩
    simp only [Set.mem_setOf_eq]
    by_contra hcon
    push Not at hcon
    obtain ⟨t', ht', hP', hans', hag⟩ := hred x t hP hans
    set H := (interact (fun h => some (parallelWrapper A L T x h).answer) π ξ m).history with hH
    have h1 := hag t' le_rfl
    rw [h1] at hP'
    have ht1t : t1 ≤ t' := by
      by_contra hlt
      exact ht1min t' (by omega) hP'
    have hHt1 : H.take t1 = hh := hag t1 ht1t
    have hcard : L ≤ 4 * (Finset.univ.filter (fun i : Fin L =>
        (machineRun A (x i) hh).work ≤ T ∧ (machineRun A (x i) hh).answer.isSome = true)).card := by
      have hcon' : L ≤ 4 * (Finset.univ.filter (fun i : Fin L => x i ∈ G)).card := by
        convert hcon
        rfl
      refine le_trans hcon' ?_
      have : (Finset.univ.filter (fun i : Fin L => x i ∈ G)).card ≤ (Finset.univ.filter (fun i : Fin L =>
        (machineRun A (x i) hh).work ≤ T ∧ (machineRun A (x i) hh).answer.isSome = true)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨hEwg _ hi.1, ?_⟩
        obtain ⟨w, hw, _⟩ := hEcg _ hi.2
        simp [hw]
      omega
    obtain ⟨w, hw⟩ := wrapper_complete A L T x hh hL1 hcard
    rw [← hHt1] at hw
    have := wrapper_fixed A L T x (H.take t1) ((H.take t').drop t1) w hw
    have hsplit : H.take t1 ++ (H.take t').drop t1 = H.take t' := by
      have := List.take_append_drop t1 (H.take t')
      rw [List.take_take, Nat.min_eq_left ht1t] at this
      exact this
    rw [hsplit, hans'] at this
    simp at this
end fiber2

lemma imp_meas {Ω : Type} [MeasurableSpace Ω] {p q : Ω → Prop}
    (hp : MeasurableSet {z | p z}) (hq : MeasurableSet {z | q z}) :
    MeasurableSet {z | p z → q z} := by
  have : {z | p z → q z} = {z | p z}ᶜ ∪ {z | q z} := by
    ext z; simp [imp_iff_not_or]
  rw [this]; exact hp.compl.union hq

lemma n_facts (c b : ℝ) (hb : 0 < b) (n : ℕ) (hn : ⌈(10 : ℝ) ^ (1 / b)⌉₊ + 3 ≤ n) :
    3 ≤ n ∧ (n : ℝ) ^ (-b) ≤ 1 / 10 := by
  refine ⟨by omega, ?_⟩
  have h1 : (10 : ℝ) ^ (1 / b) ≤ n := by
    have := Nat.le_ceil ((10 : ℝ) ^ (1 / b))
    have h2 : ((⌈(10 : ℝ) ^ (1 / b)⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (by omega : ⌈(10 : ℝ) ^ (1 / b)⌉₊ ≤ n)
    linarith
  have h3 : (10 : ℝ) ≤ (n : ℝ) ^ b := by
    have := Real.rpow_le_rpow (by positivity) h1 hb.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hb.ne', Real.rpow_one] at this
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have : ((n : ℝ) ^ b)⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
  simpa using this

end aux
end ObliviousAdaptive172.Parallel

open ObliviousAdaptive172.Parallel MeasureTheory

theorem solution :
    ∀ (c b : ℝ), 0 < c → 0 < b →
    ∃ Ccopies Cwork : ℝ, 0 < Ccopies ∧ 0 < Cwork ∧
    ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n →
    ∀ (U W R Q : Type)
      [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
      (M : HistoryModel U) (exactProperty : List U → Prop) (valid : List U → W → Prop)
      (A : PrivateTapeExecution U W R Q) (T m : ℕ),
      WeakStableCertifying M exactProperty valid μ A n b T m →
      let L := repetitions c n
      (L : ℝ) ≤ Ccopies * Real.log (n : ℝ) ∧
      (∀ (tapes : Fin L → R) (h e : List U) (w : W),
        (parallelWrapper A L T tapes h).answer = some w →
        (parallelWrapper A L T tapes (h ++ e)).answer = some w) ∧
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
        (π : OutputPolicy U W Ξ), AdmissiblePolicy M π →
        let H := fun z : (Fin L → R) × Ξ =>
          (interact (fun h => some (parallelWrapper A L T z.1 h).answer) π z.2 m).history
        ExecutionEventsMeasurable H
          (fun z h => (parallelWrapper A L T z.1 h).answer)
          (fun z h => ((parallelWrapper A L T z.1 h).work : ℕ∞)) exactProperty
          (fun z h => ∃ w, (parallelWrapper A L T z.1 h).answer = some w ∧ valid h w) →
        WithProbability ((Measure.pi (fun _ : Fin L => μ)).prod ν)
          (1 - (n : ℝ) ^ (-c)) (fun z =>
            let h := H z
            ((parallelWrapper A L T z.1 h).work : ℝ) ≤ Cwork * T * Real.log (n : ℝ) ∧
            ∀ t ≤ h.length,
              let hist := h.take t
              let out := (parallelWrapper A L T z.1 hist).answer
              (¬ (∃ w, valid hist w) → out = none) ∧
              (exactProperty hist → ∃ w, out = some w ∧ valid hist w) ∧
              (∀ w, out = some w → valid hist w ∧ M.Stable valid hist w)) := by
  intro c b hc hb
  refine ⟨64 * (c + 1) + 1, 24 * (64 * (c + 1) + 1), by positivity, by positivity,
    ⌈(10 : ℝ) ^ (1 / b)⌉₊ + 3, by omega, ?_⟩
  intro n hn U W R Q _ μ _ M exactProperty valid A T m hweak
  intro L
  obtain ⟨hn3, hb10⟩ := n_facts c b hb n hn
  have hn2 : 2 ≤ n := by omega
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have : Real.exp 1 ≤ n := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := by simp
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this
  have hLge : 64 * (c + 1) * Real.log (n : ℝ) ≤ L := Nat.le_ceil _
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  have hLle : (L : ℝ) ≤ (64 * (c + 1) + 1) * Real.log (n : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 64 * (c + 1) * Real.log (n : ℝ) by positivity)
    have h2 : (L : ℝ) < 64 * (c + 1) * Real.log (n : ℝ) + 1 := this
    nlinarith
  refine ⟨hLle, fun tapes h e w hw => wrapper_fixed A L T tapes h e w hw, ?_⟩
  intro Ξ _ ν _ π hπ H hmeas
  obtain ⟨hmlen, hmP, hmans, hmcost, hmready⟩ := hmeas
  have hweak' := hweak
  obtain ⟨hmE, hmV, himpl, hwork, hsound, hcomp⟩ := hweak
  have hleg : ∀ z : (Fin L → R) × Ξ, M.Legal (H z) := fun z =>
    interact_legal M _ π hπ z.2 m
  have hlenm : ∀ z : (Fin L → R) × Ξ, (H z).length ≤ m := fun z =>
    (interact_inv _ π z.2 m).1
  have hT : ∀ z : (Fin L → R) × Ξ, (H z).length + 1 ≤ T := by
    intro z
    obtain ⟨Ew, _, hp, hg⟩ := hwork (H z) (hleg z) (hlenm z)
    have hpos : 0 < ENNReal.ofReal (1 - (n : ℝ) ^ (-b)) := ENNReal.ofReal_pos.mpr (by linarith)
    obtain ⟨r, hr⟩ := nonempty_of_measure_ne_zero (ne_of_gt (lt_of_lt_of_le hpos hp))
    have h1 := machineRun_work_ge_len A r (H z)
    have h2 := hg r hr
    have := h1.trans h2
    exact_mod_cast this
  set E : Set ((Fin L → R) × Ξ) := {z | ∀ t, exactProperty ((H z).take t) →
      (parallelWrapper A L T z.1 ((H z).take t)).answer ≠ none} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ t : ℕ, {z | exactProperty ((H z).take t) →
        (parallelWrapper A L T z.1 ((H z).take t)).answer ≠ none} := by
      ext z; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun t => imp_meas (hmP t) (hmans t).compl
  refine ⟨E, hEm, ?_, ?_⟩
  · have hfib : ∀ ξ : Ξ, (Measure.pi (fun _ : Fin L => μ)) ((fun x => (x, ξ)) ⁻¹' Eᶜ) ≤
        ENNReal.ofReal ((n : ℝ) ^ (-c)) := by
      intro ξ
      refine le_trans (measure_mono ?_) (fiber_bound μ M exactProperty valid A n b c T m L hn2 hc hb10
        hLge hL1 hweak' π hπ ξ)
      intro x hx
      simp only [Set.mem_preimage, Set.mem_compl_iff, hE, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨t, hP, hne⟩ := hx
      exact ⟨t, hP, by simpa using hne⟩
    have hcm : MeasurableSet Eᶜ := hEm.compl
    have hbad : ((Measure.pi (fun _ : Fin L => μ)).prod ν) Eᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-c)) := by
      rw [Measure.prod_apply_symm hcm]
      calc ∫⁻ y, (Measure.pi (fun _ : Fin L => μ)) ((fun x => (x, y)) ⁻¹' Eᶜ) ∂ν
          ≤ ∫⁻ _y, ENNReal.ofReal ((n : ℝ) ^ (-c)) ∂ν := lintegral_mono hfib
        _ = _ := by simp
    rw [prob_compl_eq_one_sub hEm] at hbad
    have hcn : ENNReal.ofReal ((n : ℝ) ^ (-c)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have : (n : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      exact this
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-c) := by positivity
    rw [ENNReal.ofReal_sub _ hnn, ENNReal.ofReal_one]
    have h1 := tsub_le_iff_right.mp hbad
    exact tsub_le_iff_right.mpr (by rwa [add_comm] at h1)
  · intro z hz
    have hzE : ∀ t, exactProperty ((H z).take t) →
        (parallelWrapper A L T z.1 ((H z).take t)).answer ≠ none := hz
    refine ⟨?_, ?_⟩
    · have h1 := wrapper_work_le A T L z.1 (H z) hL1 (hT z)
      have h2 : ((parallelWrapper A L T z.1 (H z)).work : ℝ) ≤ 24 * (L : ℝ) * T := by
        exact_mod_cast h1
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      calc _ ≤ 24 * (L : ℝ) * T := h2
        _ ≤ 24 * ((64 * (c + 1) + 1) * Real.log (n : ℝ)) * T := by gcongr
        _ = _ := by ring
    · intro t ht
      have hl : M.Legal ((H z).take t) := legal_take M (hleg z) t
      have hlen : ((H z).take t).length ≤ m := by
        have := hlenm z
        simp only [List.length_take]; omega
      have hsd : ∀ w, (parallelWrapper A L T z.1 ((H z).take t)).answer = some w →
          valid ((H z).take t) w ∧ M.Stable valid ((H z).take t) w :=
        fun w hw => wrapper_sound M valid A L T z.1 m hsound _ hl hlen w hw
      refine ⟨?_, ?_, hsd⟩
      · intro hnv
        by_contra hne
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
        exact hnv ⟨w, (hsd w hw).1⟩
      · intro hP
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (hzE t hP)
        exact ⟨w, hw, (hsd w hw).1⟩
