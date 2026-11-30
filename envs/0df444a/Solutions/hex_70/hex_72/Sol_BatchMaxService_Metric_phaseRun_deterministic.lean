-- Prove2me | solution 1 for BatchMaxService.Metric.phaseRun_deterministic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:05:46.706379+00:00
-- url     : https://prove2.me/submissions/abd07a9e-75dd-42d5-a3c5-4898a3edd6fa

import Definitions.hex_3a.hex_2e.Def_BatchMaxService_Metric_PhaseAlgorithm

namespace BatchMaxService.Metric.DetD
open BatchMaxService.Metric

variable {n : ℕ} [MetricSpace (Fin n)]

def tick (st : PhaseState n) : PhaseState n := { st with work := st.work + 6 }

theorem drive_recv_none (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) (k : ℕ)
    (ep : ArrivalEpoch) (rest : List ArrivalEpoch) (st : PhaseState n)
    (h : installedDeadline ρ st = none) :
    drive ρ f I (k+1) (ep :: rest) st = drive ρ f I k rest (receiveEpoch f I (tick st) ep) := by
  rw [drive.eq_def]; simp only [h]; rfl

theorem drive_recv_some (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) (k : ℕ)
    (ep : ArrivalEpoch) (rest : List ArrivalEpoch) (st : PhaseState n) (c : ℝ)
    (h : installedDeadline ρ st = some c) (hc : ep.time ≤ c) :
    drive ρ f I (k+1) (ep :: rest) st = drive ρ f I k rest (receiveEpoch f I (tick st) ep) := by
  rw [drive.eq_def]; simp only [h, hc, if_true]; rfl

theorem drive_fire_cons (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) (k : ℕ)
    (ep : ArrivalEpoch) (rest : List ArrivalEpoch) (st : PhaseState n) (c : ℝ)
    (h : installedDeadline ρ st = some c) (hc : ¬ ep.time ≤ c) :
    drive ρ f I (k+1) (ep :: rest) st = drive ρ f I k (ep :: rest) (fireTimer ρ I (tick st)) := by
  rw [drive.eq_def]; simp only [h, hc, if_false]; rfl

theorem drive_fire_nil (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) (k : ℕ)
    (st : PhaseState n) (c : ℝ) (h : installedDeadline ρ st = some c) :
    drive ρ f I (k+1) [] st = drive ρ f I k [] (fireTimer ρ I (tick st)) := by
  rw [drive.eq_def]; simp only [h]; rfl

theorem drive_done (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) (k : ℕ)
    (st : PhaseState n) (h : installedDeadline ρ st = none) :
    drive ρ f I (k+1) [] st = ⟨st, [], true⟩ := by
  rw [drive.eq_def]; simp only [h]


theorem recv_log_eq (f : TreeProcedure n) (I : RequestInput n) (st : PhaseState n) (ep : ArrivalEpoch) :
    (receiveEpoch f I st ep).log =
      (if ep.requests.filter (fun q => I.location q = st.anchor) = ∅ then st.log
       else st.log ++ [⟨ep.time, [st.anchor], ep.requests.filter (fun q => I.location q = st.anchor)⟩]) := by
  unfold receiveEpoch
  dsimp only
  split <;> rfl

theorem recv_log (f : TreeProcedure n) (I : RequestInput n) (st : PhaseState n) (ep : ArrivalEpoch) :
    (receiveEpoch f I st ep).log = st.log ∨
      ∃ e : ServiceEvent n, (receiveEpoch f I st ep).log = st.log ++ [e] ∧ e.time = ep.time := by
  rw [recv_log_eq]
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl, rfl⟩

theorem recv_pending_eq (f : TreeProcedure n) (I : RequestInput n) (st : PhaseState n) (ep : ArrivalEpoch) :
    (receiveEpoch f I st ep).pending =
      st.pending ∪ (ep.requests \ ep.requests.filter (fun q => I.location q = st.anchor)) := by
  unfold receiveEpoch
  dsimp only
  split
  · rename_i hP
    rw [hP]
    exact Finset.subset_empty.1 (hP ▸ Finset.subset_union_left)
  · rfl

theorem recv_pending (f : TreeProcedure n) (I : RequestInput n) (st : PhaseState n) (ep : ArrivalEpoch) :
    (receiveEpoch f I st ep).pending ⊆ st.pending ∪ ep.requests := by
  rw [recv_pending_eq]
  exact Finset.union_subset_union le_rfl Finset.sdiff_subset

theorem recv_deadline (ρ : ℝ) (hρ : 0 < ρ) (f : TreeProcedure n) (I : RequestInput n)
    (st : PhaseState n) (ep : ArrivalEpoch) (c' : ℝ)
    (h : installedDeadline ρ (receiveEpoch f I st ep) = some c') :
    (installedDeadline ρ st = none → ep.time ≤ c') ∧
    (∀ c, installedDeadline ρ st = some c → c ≤ c') := by
  unfold receiveEpoch at h
  dsimp only at h
  split at h
  · rename_i hP
    unfold installedDeadline at h
    simp at h
    exact absurd (Finset.subset_empty.1 (hP ▸ Finset.subset_union_left)) h.1
  · rename_i hP
    unfold installedDeadline at h
    simp only [hP, if_false, Option.some.injEq] at h
    have hw : 0 ≤ treeWeight (f (insert st.anchor ((st.pending ∪ (ep.requests \ ep.requests.filter
        (fun q => I.location q = st.anchor))).image I.location))).1 := by
      unfold treeWeight
      exact Finset.sum_nonneg (fun e _ => by
        induction e using Sym2.ind with
        | h a b => simp [edgeLength, dist_nonneg])
    constructor
    · intro hn
      unfold installedDeadline at hn
      have hp : st.pending = ∅ := by
        by_contra hc; simp [hc] at hn
      simp only [hp, if_true] at h
      rw [← h]
      have : 0 ≤ max 0 (treeWeight (f (insert st.anchor ((∅ ∪ (ep.requests \ ep.requests.filter
        (fun q => I.location q = st.anchor))).image I.location))).1) / ρ :=
        div_nonneg (le_max_left _ _) hρ.le
      linarith
    · intro c hc
      unfold installedDeadline at hc
      have hp : st.pending ≠ ∅ := by
        intro hp; simp [hp] at hc
      simp only [hp, if_false, Option.some.injEq] at hc h
      rw [← h, ← hc]
      have := div_le_div_of_nonneg_right (le_max_left st.retained (treeWeight (f (insert st.anchor
        ((st.pending ∪ (ep.requests \ ep.requests.filter (fun q => I.location q = st.anchor))).image
          I.location))).1)) hρ.le
      linarith

theorem fire_log (ρ : ℝ) (I : RequestInput n) (st : PhaseState n) :
    fireTimer ρ I st = st ∨ ((fireTimer ρ I st).pending = ∅ ∧
      ∃ e : ServiceEvent n, (fireTimer ρ I st).log = st.log ++ [e] ∧
        e.time = st.oldest + st.retained / ρ) := by
  unfold fireTimer
  split
  · simp
  · simp

theorem fire_congr (ρ : ℝ) (I J : RequestInput n) (st : PhaseState n)
    (h : ∀ q ∈ st.pending, I.location q = J.location q) :
    fireTimer ρ I st = fireTimer ρ J st := by
  unfold fireTimer
  split
  · rfl
  · rename_i q hq
    have hm : q ∈ st.pending := by
      have := List.mem_of_mem_head? hq
      simpa using this
    simp [h q hm]

theorem recv_congr (f : TreeProcedure n) (I J : RequestInput n) (st : PhaseState n) (ep : ArrivalEpoch)
    (h : ∀ q ∈ st.pending ∪ ep.requests, I.location q = J.location q) :
    receiveEpoch f I st ep = receiveEpoch f J st ep := by
  have h1 : ep.requests.filter (fun q => I.location q = st.anchor) =
      ep.requests.filter (fun q => J.location q = st.anchor) :=
    Finset.filter_congr (fun q hq => by rw [h q (Finset.mem_union_right _ hq)])
  have h2 : (st.pending ∪ (ep.requests \ ep.requests.filter (fun q => J.location q = st.anchor))).image I.location =
      (st.pending ∪ (ep.requests \ ep.requests.filter (fun q => J.location q = st.anchor))).image J.location := by
    apply Finset.image_congr
    intro q hq
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff] at hq
    rcases hq with hq | hq
    · exact h q (Finset.mem_union_left _ hq)
    · exact h q (Finset.mem_union_right _ hq.1)
  unfold receiveEpoch
  simp only [h1, h2]


theorem deadline_some (ρ : ℝ) (st : PhaseState n) (c : ℝ) (h : installedDeadline ρ st = some c) :
    st.pending ≠ ∅ ∧ c = st.oldest + st.retained / ρ := by
  unfold installedDeadline at h
  by_cases hp : st.pending = ∅
  · simp [hp] at h
  · simp only [hp, if_false, Option.some.injEq] at h
    exact ⟨hp, h.symm⟩

theorem fire_nonempty (ρ : ℝ) (I : RequestInput n) (st : PhaseState n) (hp : st.pending ≠ ∅) :
    (fireTimer ρ I st).pending = ∅ ∧
      ∃ e : ServiceEvent n, (fireTimer ρ I st).log = st.log ++ [e] ∧
        e.time = st.oldest + st.retained / ρ := by
  unfold fireTimer
  split
  · rename_i hq
    exfalso; apply hp
    have : st.pending.sort (· ≤ ·) = [] := List.head?_eq_none_iff.1 hq
    have h2 := congrArg List.length this
    simp only [Finset.length_sort, List.length_nil, Finset.card_eq_zero] at h2
    exact h2
  · simp

theorem tick_deadline (ρ : ℝ) (st : PhaseState n) :
    installedDeadline ρ (tick st) = installedDeadline ρ st := rfl

theorem logThrough_append (t : ℝ) (a b : Schedule n) :
    logThrough t (a ++ b) = logThrough t a ++ logThrough t b := by
  simp [logThrough, List.filter_append]

theorem logThrough_single (t : ℝ) (e : ServiceEvent n) (h : t < e.time) :
    logThrough t [e] = [] := by
  simp [logThrough, not_le.2 h]

theorem late (ρ : ℝ) (hρ : 0 < ρ) (f : TreeProcedure n) (I : RequestInput n) (t : ℝ) :
    ∀ (fuel : ℕ) (eps : List ArrivalEpoch) (st : PhaseState n),
      (∀ ep ∈ eps, t < ep.time) → (∀ c, installedDeadline ρ st = some c → t < c) →
      logThrough t (drive ρ f I fuel eps st).state.log = logThrough t st.log := by
  intro fuel
  induction fuel with
  | zero => intro eps st _ _; rw [drive.eq_def]
  | succ k ih =>
    intro eps st heps hd
    -- receiving keeps lateness
    have recv_case : ∀ (ep : ArrivalEpoch) (rest : List ArrivalEpoch), ep :: rest = eps →
        (∀ c', installedDeadline ρ (receiveEpoch f I (tick st) ep) = some c' → t < c') →
        logThrough t (drive ρ f I k rest (receiveEpoch f I (tick st) ep)).state.log =
          logThrough t st.log := by
      intro ep rest hep hd'
      have hept : t < ep.time := heps ep (hep ▸ List.mem_cons_self)
      rw [ih rest _ (fun e he => heps e (hep ▸ List.mem_cons_of_mem _ he)) hd']
      rcases recv_log f I (tick st) ep with h | ⟨e, h, he⟩
      · rw [h]; rfl
      · rw [h, logThrough_append, logThrough_single t e (he ▸ hept), List.append_nil]; rfl
    have fire_case : ∀ es : List ArrivalEpoch, es = eps → ∀ c, installedDeadline ρ st = some c →
        logThrough t (drive ρ f I k es (fireTimer ρ I (tick st))).state.log = logThrough t st.log := by
      intro es hes c hc
      obtain ⟨hp, hcv⟩ := deadline_some ρ st c hc
      obtain ⟨hp', e, hl, he⟩ := fire_nonempty ρ I (tick st) hp
      rw [ih es _ (hes ▸ heps) (by intro c' h'; unfold installedDeadline at h'; simp [hp'] at h')]
      rw [hl, logThrough_append, logThrough_single t e (by rw [he]; show t < st.oldest + st.retained / ρ; rw [← hcv]; exact hd c hc),
        List.append_nil]; rfl
    cases hdl : installedDeadline ρ st with
    | none =>
      cases eps with
      | nil => rw [drive_done ρ f I k st hdl]
      | cons ep rest =>
        rw [drive_recv_none ρ f I k ep rest st hdl]
        refine recv_case ep rest rfl ?_
        intro c' h'
        have := (recv_deadline ρ hρ f I (tick st) ep c' h').1 (by rw [tick_deadline]; exact hdl)
        exact lt_of_lt_of_le (heps ep List.mem_cons_self) this
    | some c =>
      cases eps with
      | nil => rw [drive_fire_nil ρ f I k st c hdl]; exact fire_case [] rfl c hdl
      | cons ep rest =>
        by_cases hc : ep.time ≤ c
        · rw [drive_recv_some ρ f I k ep rest st c hdl hc]
          refine recv_case ep rest rfl ?_
          intro c' h'
          have := (recv_deadline ρ hρ f I (tick st) ep c' h').2 c (by rw [tick_deadline]; exact hdl)
          exact lt_of_lt_of_le (hd c hdl) this
        · rw [drive_fire_cons ρ f I k ep rest st c hdl hc]
          exact fire_case _ rfl c hdl


theorem fire_then_late (ρ : ℝ) (hρ : 0 < ρ) (f : TreeProcedure n) (I : RequestInput n) (t : ℝ)
    (k : ℕ) (L : List ArrivalEpoch) (st : PhaseState n) (c : ℝ)
    (hL : ∀ ep ∈ L, t < ep.time) (hc : installedDeadline ρ st = some c) (hct : c ≤ t) :
    logThrough t (drive ρ f I (k+1) L st).state.log = logThrough t (fireTimer ρ I (tick st)).log := by
  have hp := (deadline_some ρ st c hc).1
  have hfire : drive ρ f I (k+1) L st = drive ρ f I k L (fireTimer ρ I (tick st)) := by
    cases L with
    | nil => exact drive_fire_nil ρ f I k st c hc
    | cons ep rest =>
      exact drive_fire_cons ρ f I k ep rest st c hc
        (not_le.2 (lt_of_le_of_lt hct (hL ep List.mem_cons_self)))
  rw [hfire]
  apply late ρ hρ f I t k L _ hL
  intro c' h'
  have := (fire_nonempty ρ I (tick st) hp).1
  unfold installedDeadline at h'
  simp [this] at h'

theorem lockstep (ρ : ℝ) (hρ : 0 < ρ) (f : TreeProcedure n) (I J : RequestInput n) (t : ℝ)
    (LI LJ : List ArrivalEpoch) (hLI : ∀ ep ∈ LI, t < ep.time) (hLJ : ∀ ep ∈ LJ, t < ep.time) :
    ∀ (fuel : ℕ) (H : List ArrivalEpoch) (st : PhaseState n),
      (∀ ep ∈ H, ∀ q ∈ ep.requests, I.location q = J.location q) →
      (∀ q ∈ st.pending, I.location q = J.location q) →
      logThrough t (drive ρ f I fuel (H ++ LI) st).state.log =
        logThrough t (drive ρ f J fuel (H ++ LJ) st).state.log := by
  intro fuel
  induction fuel with
  | zero => intro H st _ _; rw [drive.eq_def, drive.eq_def]
  | succ k ih =>
    intro H st hH hst
    cases H with
    | nil =>
      simp only [List.nil_append]
      by_cases hlate : ∀ c, installedDeadline ρ st = some c → t < c
      · rw [late ρ hρ f I t _ LI st hLI hlate, late ρ hρ f J t _ LJ st hLJ hlate]
      · push Not at hlate
        obtain ⟨c, hc, hct⟩ := hlate
        rw [fire_then_late ρ hρ f I t k LI st c hLI hc hct,
          fire_then_late ρ hρ f J t k LJ st c hLJ hc hct, fire_congr ρ I J (tick st) hst]
    | cons ep H' =>
      have hH' : ∀ e ∈ H', ∀ q ∈ e.requests, I.location q = J.location q :=
        fun e he => hH e (List.mem_cons_of_mem _ he)
      have hrc : receiveEpoch f I (tick st) ep = receiveEpoch f J (tick st) ep := by
        apply recv_congr
        intro q hq
        rcases Finset.mem_union.1 hq with hq | hq
        · exact hst q hq
        · exact hH ep List.mem_cons_self q hq
      have hrp : ∀ q ∈ (receiveEpoch f I (tick st) ep).pending, I.location q = J.location q := by
        intro q hq
        rcases Finset.mem_union.1 (recv_pending f I (tick st) ep hq) with hq | hq
        · exact hst q hq
        · exact hH ep List.mem_cons_self q hq
      have recv_step :
          logThrough t (drive ρ f I k (H' ++ LI) (receiveEpoch f I (tick st) ep)).state.log =
          logThrough t (drive ρ f J k (H' ++ LJ) (receiveEpoch f J (tick st) ep)).state.log := by
        rw [← hrc]; exact ih H' _ hH' hrp
      cases hdl : installedDeadline ρ st with
      | none =>
        rw [List.cons_append, List.cons_append, drive_recv_none ρ f I k ep _ st hdl,
          drive_recv_none ρ f J k ep _ st hdl]
        exact recv_step
      | some c =>
        by_cases hc : ep.time ≤ c
        · rw [List.cons_append, List.cons_append, drive_recv_some ρ f I k ep _ st c hdl hc,
            drive_recv_some ρ f J k ep _ st c hdl hc]
          exact recv_step
        · rw [List.cons_append, List.cons_append, drive_fire_cons ρ f I k ep _ st c hdl hc,
            drive_fire_cons ρ f J k ep _ st c hdl hc, fire_congr ρ I J (tick st) hst,
            ← List.cons_append, ← List.cons_append]
          apply ih (ep :: H') _ hH
          intro q hq
          rw [(fire_nonempty ρ J (tick st) (deadline_some ρ st c hdl).1).1] at hq
          simp at hq

def mu (eps : List ArrivalEpoch) (st : PhaseState n) : ℕ :=
  2 * eps.length + (if st.pending = ∅ then 0 else 1)

theorem fuel_indep (ρ : ℝ) (f : TreeProcedure n) (I : RequestInput n) :
    ∀ (fuel fuel' : ℕ) (eps : List ArrivalEpoch) (st : PhaseState n),
      mu eps st < fuel → mu eps st < fuel' →
      drive ρ f I fuel eps st = drive ρ f I fuel' eps st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro fuel' eps st h1 h2
    obtain ⟨k', rfl⟩ : ∃ k', fuel' = k' + 1 := ⟨fuel' - 1, by omega⟩
    have recv_mu : ∀ (ep : ArrivalEpoch) (rest : List ArrivalEpoch), eps = ep :: rest →
        mu rest (receiveEpoch f I (tick st) ep) < k ∧ mu rest (receiveEpoch f I (tick st) ep) < k' := by
      intro ep rest he
      subst he
      unfold mu at *
      simp only [List.length_cons] at h1 h2
      constructor <;> split_ifs at * <;> omega
    cases hdl : installedDeadline ρ st with
    | none =>
      cases eps with
      | nil => rw [drive_done ρ f I k st hdl, drive_done ρ f I k' st hdl]
      | cons ep rest =>
        rw [drive_recv_none ρ f I k ep rest st hdl, drive_recv_none ρ f I k' ep rest st hdl]
        obtain ⟨a, b⟩ := recv_mu ep rest rfl
        exact ih k' rest _ a b
    | some c =>
      have hp := (deadline_some ρ st c hdl).1
      have hfp := (fire_nonempty ρ I (tick st) hp).1
      have fmu : mu eps (fireTimer ρ I (tick st)) < k ∧ mu eps (fireTimer ρ I (tick st)) < k' := by
        unfold mu at *
        rw [hfp, if_pos rfl]
        rw [if_neg hp] at h1 h2
        omega
      cases eps with
      | nil =>
        rw [drive_fire_nil ρ f I k st c hdl, drive_fire_nil ρ f I k' st c hdl]
        exact ih k' [] _ fmu.1 fmu.2
      | cons ep rest =>
        by_cases hc : ep.time ≤ c
        · rw [drive_recv_some ρ f I k ep rest st c hdl hc, drive_recv_some ρ f I k' ep rest st c hdl hc]
          obtain ⟨a, b⟩ := recv_mu ep rest rfl
          exact ih k' rest _ a b
        · rw [drive_fire_cons ρ f I k ep rest st c hdl hc, drive_fire_cons ρ f I k' ep rest st c hdl hc]
          exact ih k' _ _ fmu.1 fmu.2


theorem split_sorted (t : ℝ) : ∀ l : List ℝ, l.Pairwise (· < ·) →
    l = l.filter (fun x => decide (x ≤ t)) ++ l.filter (fun x => decide (¬ x ≤ t)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hl
    rw [List.pairwise_cons] at hl
    by_cases ha : a ≤ t
    · simp only [List.filter_cons, ha, decide_true, not_true_eq_false, decide_false,
        if_true, List.cons_append]
      exact congrArg _ (ih hl.2)
    · have h1 : l.filter (fun x => decide (x ≤ t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; have := hl.1 x hx; simp only [decide_eq_true_eq]; intro hxt
        exact ha (by linarith)
      have h2 : l.filter (fun x => decide (¬ x ≤ t)) = l := by
        rw [List.filter_eq_self]
        intro x hx; have := hl.1 x hx; simp only [decide_eq_true_eq]; intro hxt
        exact ha (by linarith)
      simp only [List.filter_cons, ha, decide_false, not_false_eq_true, decide_true,
        if_true, h1, h2, List.nil_append]
      simp

theorem stream_split (I J : RequestInput n) (t : ℝ) (hH : SameHistory I J t) :
    ∃ H LI LJ : List ArrivalEpoch, arrivalStream I = H ++ LI ∧ arrivalStream J = H ++ LJ ∧
      (∀ ep ∈ H, ∀ q ∈ ep.requests, I.location q = J.location q) ∧
      (∀ ep ∈ LI, t < ep.time) ∧ (∀ ep ∈ LJ, t < ep.time) := by
  classical
  obtain ⟨_, h2, h3⟩ := hH
  have hJI : ∀ q ∈ J.ids, J.arrival q ≤ t → q ∈ I.ids ∧ I.arrival q = J.arrival q := by
    intro q hq hqt
    obtain ⟨hqI, hqIt⟩ := (h2 q).2 ⟨hq, hqt⟩
    exact ⟨hqI, (h3 q hqI hqIt).1⟩
  unfold arrivalStream
  set SI := (I.ids.image I.arrival).sort (· ≤ ·) with hSI
  set SJ := (J.ids.image J.arrival).sort (· ≤ ·) with hSJ
  have pI : SI.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have pJ : SJ.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hfeq : SI.filter (fun x => decide (x ≤ t)) = SJ.filter (fun x => decide (x ≤ t)) := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (pI.filter _) (pJ.filter _)
    intro x
    simp only [List.mem_filter, hSI, hSJ, Finset.mem_sort, Finset.mem_image, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨⟨q, ((h2 q).1 ⟨hq, hx⟩).1, (h3 q hq hx).1.symm⟩, hx⟩
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨⟨q, (hJI q hq hx).1, (hJI q hq hx).2⟩, hx⟩
  refine ⟨(SI.filter (fun x => decide (x ≤ t))).map
      (fun x => (⟨x, I.ids.filter fun q => I.arrival q = x⟩ : ArrivalEpoch)),
    (SI.filter (fun x => decide (¬ x ≤ t))).map
      (fun x => (⟨x, I.ids.filter fun q => I.arrival q = x⟩ : ArrivalEpoch)),
    (SJ.filter (fun x => decide (¬ x ≤ t))).map
      (fun x => (⟨x, J.ids.filter fun q => J.arrival q = x⟩ : ArrivalEpoch)), ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [split_sorted t SI pI]
    rw [List.map_append]
  · conv_lhs => rw [split_sorted t SJ pJ]
    rw [List.map_append, hfeq]
    congr 1
    apply List.map_congr_left
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    congr 1
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq, rfl⟩
      exact ⟨(hJI q hq hx.2).1, (hJI q hq hx.2).2⟩
    · rintro ⟨hq, rfl⟩
      exact ⟨((h2 q).1 ⟨hq, hx.2⟩).1, (h3 q hq hx.2).1.symm⟩
  · intro ep hep q hq
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hep
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hep
    simp only [Finset.mem_filter] at hq
    exact (h3 q hq.1 (hq.2 ▸ hx)).2
  · intro ep hep
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hep
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hep
    exact not_le.1 hx
  · intro ep hep
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hep
    obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hep
    exact not_le.1 hx

theorem stream_length (I : RequestInput n) : (arrivalStream I).length ≤ I.ids.card := by
  unfold arrivalStream
  simp only [List.length_map, Finset.length_sort]
  exact Finset.card_image_le

end BatchMaxService.Metric.DetD

open BatchMaxService.Metric BatchMaxService.Metric.DetD in
theorem solution {n : ℕ} [MetricSpace (Fin n)] (ρ : ℝ) (hρ : 0 < ρ)
    (f : TreeProcedure n) : DeterministicOnline (phaseRun ρ f) := by
  intro I J t _ hH
  obtain ⟨H, LI, LJ, hI, hJ, hloc, hLI, hLJ⟩ := stream_split I J t hH
  have hlI := stream_length I
  have hlJ := stream_length J
  have muI : mu (arrivalStream I) (initialState I) = 2 * (arrivalStream I).length := by
    simp [mu, initialState]
  have muJ : mu (arrivalStream J) (initialState J) = 2 * (arrivalStream J).length := by
    simp [mu, initialState]
  have eI : phaseRun ρ f I =
      drive ρ f I (2 * (I.ids.card + J.ids.card) + 1) (arrivalStream I) (initialState I) :=
    fuel_indep ρ f I _ _ _ _ (by omega) (by omega)
  have eJ : phaseRun ρ f J =
      drive ρ f J (2 * (I.ids.card + J.ids.card) + 1) (arrivalStream J) (initialState J) :=
    fuel_indep ρ f J _ _ _ _ (by omega) (by omega)
  have hinit : initialState J = initialState I := by simp [initialState, hH.1]
  rw [eI, eJ, hinit, hI, hJ]
  exact lockstep ρ hρ f I J t LI LJ hLI hLJ _ H (initialState I) hloc (by simp [initialState])
