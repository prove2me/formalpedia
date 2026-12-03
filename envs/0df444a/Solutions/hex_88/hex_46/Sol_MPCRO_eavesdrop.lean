-- Prove2me | solution 1 for MPCRO.eavesdrop
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T01:54:40.415612+00:00
-- url     : https://prove2.me/submissions/aebdb2fb-2ae6-4e5a-9d0a-ad9c45a64ffa

import Theorems.hex_e8.hex_c2.Thm_MPCRO_ka_attack
import Definitions.hex_0e.hex_2b.Def_MPCRO

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MPCROEavAux

open KAQROM
open PIRLB (OComp prob)

/-! ### Replaying an oracle computation from a query log -/

section Log

variable {X : Type} {ℓ : ℕ} {α : Type}

/-- The query–answer log of `c` run with oracle `H`. -/
def qlog (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) : KAQROM.Transcript X ℓ :=
  (c.queries H).map fun x => (x, H x)

/-- Feed the answers recorded in a log to `c`, as long as `c` queries and the log lasts. -/
def runLog : OComp X (Bits ℓ) α → KAQROM.Transcript X ℓ →
    OComp X (Bits ℓ) α × KAQROM.Transcript X ℓ
  | .ret a, t => (.ret a, t)
  | .query x k, [] => (.query x k, [])
  | .query x k, p :: t => runLog (k p.2) t

/-- One step of `c` with oracle `H`. -/
def adv (H : Oracle X ℓ) : OComp X (Bits ℓ) α → OComp X (Bits ℓ) α
  | .ret a => .ret a
  | .query x k => k (H x)

/-- The next query of `c`, if any. -/
def nextQ : OComp X (Bits ℓ) α → Option X
  | .ret _ => none
  | .query x _ => some x

lemma qlog_ret (H : Oracle X ℓ) (a : α) : qlog H (.ret a : OComp X (Bits ℓ) α) = [] := rfl

lemma qlog_query (H : Oracle X ℓ) (x : X) (k : Bits ℓ → OComp X (Bits ℓ) α) :
    qlog H (.query x k) = (x, H x) :: qlog H (k (H x)) := rfl

lemma qlog_length (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) :
    (qlog H c).length = (c.queries H).length := by
  unfold qlog; simp

lemma runLog_nil (c : OComp X (Bits ℓ) α) : runLog c [] = (c, []) := by
  cases c <;> rfl

lemma runLog_qlog (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) (u : KAQROM.Transcript X ℓ) :
    runLog c (qlog H c ++ u) = (.ret (c.eval H), u) := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    rw [qlog_query, List.cons_append]
    exact ih (H x)

lemma queries_adv_iter (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) (k : ℕ) :
    ((adv H)^[k] c).queries H = (c.queries H).drop k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases c with
    | ret a => simp [adv, OComp.queries]
    | query x k' => simp [adv, OComp.queries]

lemma eval_adv_iter (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) (k : ℕ) :
    ((adv H)^[k] c).eval H = c.eval H := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases c with
    | ret a => rfl
    | query x k' => rfl

lemma nextQ_eq (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) : nextQ c = (c.queries H).head? := by
  cases c <;> rfl

lemma eq_ret_of_queries_nil (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) (h : c.queries H = []) :
    c = .ret (c.eval H) := by
  cases c with
  | ret a => rfl
  | query x k => simp [OComp.queries] at h

lemma runLog_take (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) (k : ℕ)
    (hk : k ≤ (c.queries H).length) :
    runLog c ((qlog H c).take k) = ((adv H)^[k] c, []) := by
  induction k generalizing c with
  | zero => simp [runLog_nil]
  | succ k ih =>
    cases c with
    | ret a => simp [OComp.queries] at hk
    | query x k' =>
      rw [qlog_query, List.take_succ_cons]
      show runLog (k' (H x)) _ = _
      rw [Function.iterate_succ_apply]
      exact ih (k' (H x)) (by simp [OComp.queries] at hk; omega)

/-- Replaying a full log followed by `u` leaves `u`. -/
lemma runLog_append_of (c c' : OComp X (Bits ℓ) α) (t u : KAQROM.Transcript X ℓ)
    (h : runLog c t = (c', [])) : runLog c (t ++ u) = runLog c' u := by
  induction t generalizing c with
  | nil =>
    rw [runLog_nil] at h
    rw [List.nil_append, ← (Prod.mk.inj h).1]
  | cons p t ih =>
    cases c with
    | ret a => simp [runLog] at h
    | query x k => exact ih (k p.2) h

end Log

lemma foldl_const {β γ : Type} (l : List β) (g : γ → γ) (t : γ) :
    l.foldl (fun s _ => g s) t = g^[l.length] t := by
  induction l generalizing t with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

/-! ### Staged two-party protocols -/

/-- A two-party protocol whose parties are stateful: in its turn a party runs an oracle
computation on the public transcript and its state, producing its new state and its message.
Alice speaks at even indices, Bob at odd ones. -/
structure Staged (X : Type) [Fintype X] (ℓ : ℕ) (Msg : Type) where
  RA : Type
  RB : Type
  [fA : Fintype RA]
  [fB : Fintype RB]
  pA : RA → ℝ
  pB : RB → ℝ
  pA_nonneg : ∀ r, 0 ≤ pA r
  pA_sum : ∑ r, pA r = 1
  pB_nonneg : ∀ r, 0 ≤ pB r
  pB_sum : ∑ r, pB r = 1
  SA : Type
  SB : Type
  initA : RA → SA
  initB : RB → SB
  stA : List Msg → SA → OComp X (Bits ℓ) (SA × Msg)
  stB : List Msg → SB → OComp X (Bits ℓ) (SB × Msg)
  nMsg : ℕ
  D : ℕ
  dflt : Msg

attribute [instance] Staged.fA Staged.fB

section Staged

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}

/-- Replay a party's completed turns (those of parity `par` before the end of `pub`) from its
query log. -/
def replay {S : Type} (st : List Msg → S → OComp X (Bits ℓ) (S × Msg)) (par : ℕ)
    (pub : List Msg) (s0 : S) (t : KAQROM.Transcript X ℓ) : S × KAQROM.Transcript X ℓ :=
  (List.range pub.length).foldl (fun acc i =>
    if i % 2 = par then
      match (runLog (st (pub.take i) acc.1) acc.2).1 with
      | .ret v => (v.1, (runLog (st (pub.take i) acc.1) acc.2).2)
      | .query _ _ => acc
    else acc) (s0, t)

/-- The current computation of the party in its turn. -/
def curC {S : Type} (st : List Msg → S → OComp X (Bits ℓ) (S × Msg)) (par : ℕ)
    (pub : List Msg) (s0 : S) (t : KAQROM.Transcript X ℓ) : OComp X (Bits ℓ) (S × Msg) :=
  (runLog (st pub (replay st par pub s0 t).1) (replay st par pub s0 t).2).1

def msgOf {S : Type} (dflt : Msg) : OComp X (Bits ℓ) (S × Msg) → Msg
  | .ret v => v.2
  | .query _ _ => dflt

/-- The classical protocol implementing a staged protocol. -/
def Staged.toCP (G : Staged X ℓ Msg) : ClassicalProtocol X ℓ Msg where
  RndA := G.RA
  RndB := G.RB
  pA := G.pA
  pB := G.pB
  pA_nonneg := G.pA_nonneg
  pA_sum := G.pA_sum
  pB_nonneg := G.pB_nonneg
  pB_sum := G.pB_sum
  nMsg := G.nMsg
  D := G.D
  queryA := fun rA pub t _ => nextQ (curC G.stA 0 pub (G.initA rA) t)
  sendA := fun rA pub t => msgOf G.dflt (curC G.stA 0 pub (G.initA rA) t)
  queryB := fun rB pub t _ => nextQ (curC G.stB 1 pub (G.initB rB) t)
  sendB := fun rB pub t => msgOf G.dflt (curC G.stB 1 pub (G.initB rB) t)

/-- One ideal turn. -/
def istep (G : Staged X ℓ Msg) (H : Oracle X ℓ)
    (s : List Msg × (G.SA × KAQROM.Transcript X ℓ) × (G.SB × KAQROM.Transcript X ℓ)) (i : ℕ) :
    List Msg × (G.SA × KAQROM.Transcript X ℓ) × (G.SB × KAQROM.Transcript X ℓ) :=
  if i % 2 = 0 then
    (s.1 ++ [((G.stA s.1 s.2.1.1).eval H).2],
      (((G.stA s.1 s.2.1.1).eval H).1, s.2.1.2 ++ qlog H (G.stA s.1 s.2.1.1)), s.2.2)
  else
    (s.1 ++ [((G.stB s.1 s.2.2.1).eval H).2], s.2.1,
      (((G.stB s.1 s.2.2.1).eval H).1, s.2.2.2 ++ qlog H (G.stB s.1 s.2.2.1)))

/-- The ideal execution of the first `m` turns. -/
def irun (G : Staged X ℓ Msg) (H : Oracle X ℓ) (rA : G.RA) (rB : G.RB) (m : ℕ) :
    List Msg × (G.SA × KAQROM.Transcript X ℓ) × (G.SB × KAQROM.Transcript X ℓ) :=
  (List.range m).foldl (istep G H) ([], (G.initA rA, []), (G.initB rB, []))

lemma irun_succ (G : Staged X ℓ Msg) (H : Oracle X ℓ) (rA : G.RA) (rB : G.RB) (m : ℕ) :
    irun G H rA rB (m + 1) = istep G H (irun G H rA rB m) m := by
  unfold irun; rw [List.range_succ, List.foldl_append]; rfl

lemma irun_length (G : Staged X ℓ Msg) (H : Oracle X ℓ) (rA : G.RA) (rB : G.RB) (m : ℕ) :
    (irun G H rA rB m).1.length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [irun_succ]; unfold istep; split_ifs <;> simp [ih]

lemma irun_logA_mono (G : Staged X ℓ Msg) (H : Oracle X ℓ) (rA : G.RA) (rB : G.RB) (m j : ℕ) :
    (irun G H rA rB m).2.1.2 <+: (irun G H rA rB (m + j)).2.1.2 := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih =>
    refine ih.trans ?_
    rw [← add_assoc, irun_succ]; unfold istep
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_refl _

lemma irun_logB_mono (G : Staged X ℓ Msg) (H : Oracle X ℓ) (rA : G.RA) (rB : G.RB) (m j : ℕ) :
    (irun G H rA rB m).2.2.2 <+: (irun G H rA rB (m + j)).2.2.2 := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih =>
    refine ih.trans ?_
    rw [← add_assoc, irun_succ]; unfold istep
    split_ifs
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

lemma replay_snoc_other {S : Type} (st : List Msg → S → OComp X (Bits ℓ) (S × Msg)) (par : ℕ)
    (pub : List Msg) (m : Msg) (s0 : S) (t : KAQROM.Transcript X ℓ)
    (hpar : pub.length % 2 ≠ par) :
    replay st par (pub ++ [m]) s0 t = replay st par pub s0 t := by
  unfold replay
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, if_neg hpar]
  apply List.foldl_ext
  intro acc i hi
  rw [List.mem_range] at hi
  rw [List.take_append_of_le_length (by omega)]

lemma replay_snoc_own {S : Type} (st : List Msg → S → OComp X (Bits ℓ) (S × Msg)) (par : ℕ)
    (H : Oracle X ℓ) (pub : List Msg) (s0 s : S) (T : KAQROM.Transcript X ℓ)
    (hinv : ∀ u, replay st par pub s0 (T ++ u) = (s, u)) (hpar : pub.length % 2 = par) :
    ∀ u, replay st par (pub ++ [((st pub s).eval H).2]) s0 (T ++ qlog H (st pub s) ++ u) =
      (((st pub s).eval H).1, u) := by
  intro u
  unfold replay
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append]
  have e1 : (List.range pub.length).foldl (fun acc i =>
      if i % 2 = par then
        match (runLog (st ((pub ++ [((st pub s).eval H).2]).take i) acc.1) acc.2).1 with
        | .ret v => (v.1, (runLog (st ((pub ++ [((st pub s).eval H).2]).take i) acc.1) acc.2).2)
        | .query _ _ => acc
      else acc) (s0, T ++ qlog H (st pub s) ++ u) = (s, qlog H (st pub s) ++ u) := by
    rw [List.append_assoc, ← hinv (qlog H (st pub s) ++ u)]
    unfold replay
    apply List.foldl_ext
    intro acc i hi
    rw [List.mem_range] at hi
    rw [List.take_append_of_le_length (by omega)]
  rw [e1]
  simp only [List.foldl_cons, List.foldl_nil, if_pos hpar]
  rw [List.take_left' rfl, runLog_qlog]

end Staged

section StagedSim

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}

lemma getElem?_qlog (H : Oracle X ℓ) {α : Type} (c : OComp X (Bits ℓ) α) (k : ℕ) :
    (qlog H c)[k]? = ((c.queries H)[k]?).map fun x => (x, H x) := by
  unfold qlog; rw [List.getElem?_map]

/-- One classical stage implements one turn, when the replay invariant holds. -/
lemma cstage_sim {S : Type} (st : List Msg → S → OComp X (Bits ℓ) (S × Msg)) (par : ℕ)
    (dflt : Msg) (D : ℕ) (H : Oracle X ℓ) (pub : List Msg) (s0 s : S) (T : KAQROM.Transcript X ℓ)
    (hinv : ∀ u, replay st par pub s0 (T ++ u) = (s, u))
    (hD : ((st pub s).queries H).length ≤ D) :
    ClassicalProtocol.cstage (D := D) (fun pub t (_ : Fin D) => nextQ (curC st par pub s0 t))
      (fun pub t => msgOf dflt (curC st par pub s0 t)) H pub T =
      (T ++ qlog H (st pub s), ((st pub s).eval H).2) := by
  set c := st pub s with hc
  have hcur : ∀ k, curC st par pub s0 (T ++ (qlog H c).take k) =
      (adv H)^[min k (c.queries H).length] c := by
    intro k
    unfold curC
    rw [hinv, ← hc]
    have : (qlog H c).take k = (qlog H c).take (min k (c.queries H).length) := by
      rcases le_total k (c.queries H).length with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, List.take_of_length_le (by rw [qlog_length]; exact h),
          List.take_of_length_le (by rw [qlog_length])]
    rw [this, runLog_take H c _ (min_le_right _ _)]
  have hnext : ∀ k, nextQ (curC st par pub s0 (T ++ (qlog H c).take k)) = (c.queries H)[k]? := by
    intro k
    rw [hcur, nextQ_eq H, queries_adv_iter, List.head?_drop]
    rcases le_total k (c.queries H).length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.getElem?_eq_none (le_refl _), List.getElem?_eq_none h]
  set g : KAQROM.Transcript X ℓ → KAQROM.Transcript X ℓ := fun t =>
    t ++ ((nextQ (curC st par pub s0 t)).map fun x => (x, H x)).toList with hg
  have hit : ∀ k, g^[k] T = T ++ (qlog H c).take k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hg]
      beta_reduce
      rw [hnext, List.take_add_one, getElem?_qlog, List.append_assoc]
  unfold ClassicalProtocol.cstage
  have hfold : (List.finRange D).foldl (fun t (k : Fin D) => t ++
      ((nextQ (curC st par pub s0 t)).map fun x => (x, H x)).toList) T = g^[D] T := by
    rw [foldl_const (List.finRange D) g T, List.length_finRange]
  simp only
  rw [hfold, hit, List.take_of_length_le (by rw [qlog_length]; exact hD)]
  congr 1
  unfold curC
  rw [hinv (qlog H c), ← hc]
  have := runLog_qlog H c []
  rw [List.append_nil] at this
  rw [this]
  rfl

/-- The classical execution's fold over the first `m` messages. -/
def kfold (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB) (m : ℕ) :
    List Msg × KAQROM.Transcript X ℓ × KAQROM.Transcript X ℓ :=
  (List.range m).foldl
    (fun s i => if i % 2 = 0 then
        let a := ClassicalProtocol.cstage (P.queryA rA) (P.sendA rA) H s.1 s.2.1
        (s.1 ++ [a.2], a.1, s.2.2)
      else
        let b := ClassicalProtocol.cstage (P.queryB rB) (P.sendB rB) H s.1 s.2.2
        (s.1 ++ [b.2], s.2.1, b.1))
    ([], [], [])

lemma kfold_succ (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB)
    (m : ℕ) : kfold P H rA rB (m + 1) =
      if m % 2 = 0 then
        ((kfold P H rA rB m).1 ++ [(ClassicalProtocol.cstage (P.queryA rA) (P.sendA rA) H
            (kfold P H rA rB m).1 (kfold P H rA rB m).2.1).2],
          (ClassicalProtocol.cstage (P.queryA rA) (P.sendA rA) H
            (kfold P H rA rB m).1 (kfold P H rA rB m).2.1).1, (kfold P H rA rB m).2.2)
      else
        ((kfold P H rA rB m).1 ++ [(ClassicalProtocol.cstage (P.queryB rB) (P.sendB rB) H
            (kfold P H rA rB m).1 (kfold P H rA rB m).2.2).2], (kfold P H rA rB m).2.1,
          (ClassicalProtocol.cstage (P.queryB rB) (P.sendB rB) H
            (kfold P H rA rB m).1 (kfold P H rA rB m).2.2).1) := by
  unfold kfold; rw [List.range_succ, List.foldl_append]; rfl

lemma exec_eq_kfold (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA)
    (rB : P.RndB) : P.exec H rA rB = kfold P H rA rB P.nMsg := rfl

/-- The classical execution of a staged protocol is its ideal execution. -/
lemma toCP_sim (G : Staged X ℓ Msg) (H : Oracle X ℓ) (rA : G.RA) (rB : G.RB)
    (hD : (irun G H rA rB G.nMsg).2.1.2.length ≤ G.D ∧
      (irun G H rA rB G.nMsg).2.2.2.length ≤ G.D) :
    ∀ m ≤ G.nMsg, kfold G.toCP H rA rB m =
        ((irun G H rA rB m).1, (irun G H rA rB m).2.1.2, (irun G H rA rB m).2.2.2) ∧
      (∀ u, replay G.stA 0 (irun G H rA rB m).1 (G.initA rA) ((irun G H rA rB m).2.1.2 ++ u) =
        ((irun G H rA rB m).2.1.1, u)) ∧
      (∀ u, replay G.stB 1 (irun G H rA rB m).1 (G.initB rB) ((irun G H rA rB m).2.2.2 ++ u) =
        ((irun G H rA rB m).2.2.1, u)) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨rfl, fun u => ?_, fun u => ?_⟩ <;> rfl
  | succ m ih =>
    obtain ⟨hk, hA, hB⟩ := ih (by omega)
    have hlen := irun_length G H rA rB m
    rw [show kfold G.toCP H rA rB (m + 1) = _ from kfold_succ G.toCP H rA rB m, irun_succ, hk]
    unfold istep
    by_cases hpar : m % 2 = 0
    · rw [if_pos hpar, if_pos hpar]
      have hq : ((G.stA (irun G H rA rB m).1 (irun G H rA rB m).2.1.1).queries H).length ≤ G.D := by
        have h1 := irun_logA_mono G H rA rB (m + 1) (G.nMsg - (m + 1))
        rw [show m + 1 + (G.nMsg - (m + 1)) = G.nMsg by omega, irun_succ] at h1
        unfold istep at h1
        rw [if_pos hpar] at h1
        have h2 := h1.length_le
        simp only [List.length_append, qlog_length] at h2
        omega
      have hc := cstage_sim G.stA 0 G.dflt G.D H (irun G H rA rB m).1 (G.initA rA) _ _ hA hq
      refine ⟨?_, ?_, ?_⟩
      · simp only
        erw [hc]
      · exact replay_snoc_own G.stA 0 H _ _ _ _ hA (by rw [hlen]; exact hpar)
      · intro u
        simp only
        rw [replay_snoc_other G.stB 1 _ _ _ _ (by rw [hlen]; omega)]
        exact hB u
    · rw [if_neg hpar, if_neg hpar]
      have hq : ((G.stB (irun G H rA rB m).1 (irun G H rA rB m).2.2.1).queries H).length ≤ G.D := by
        have h1 := irun_logB_mono G H rA rB (m + 1) (G.nMsg - (m + 1))
        rw [show m + 1 + (G.nMsg - (m + 1)) = G.nMsg by omega, irun_succ] at h1
        unfold istep at h1
        rw [if_neg hpar] at h1
        have h2 := h1.length_le
        simp only [List.length_append, qlog_length] at h2
        omega
      have hc := cstage_sim G.stB 1 G.dflt G.D H (irun G H rA rB m).1 (G.initB rB) _ _ hB hq
      refine ⟨?_, ?_, ?_⟩
      · simp only
        erw [hc]
      · intro u
        simp only
        rw [replay_snoc_other G.stA 0 _ _ _ _ (by rw [hlen]; omega)]
        exact hA u
      · exact replay_snoc_own G.stB 1 H _ _ _ _ hB (by rw [hlen]; omega)

end StagedSim

/-- **The attack on staged protocols.** -/
theorem staged_attack {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg V : Type}
    [DecidableEq V] (G : Staged X ℓ Msg) (oA : G.SA → V) (oB : G.SB → V) (nA nB : ℕ)
    (hnA : 1 ≤ nA) (hnB : 1 ≤ nB)
    (hlog : ∀ H rA rB, (irun G H rA rB G.nMsg).2.1.2.length ≤ nA ∧
      (irun G H rA rB G.nMsg).2.2.2.length ≤ nB ∧
      (irun G H rA rB G.nMsg).2.1.2.length ≤ G.D ∧ (irun G H rA rB G.nMsg).2.2.2.length ≤ G.D)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∃ (L : QueryTree (List Msg) X ℓ) (g : List Msg → KAQROM.Transcript X ℓ → V),
      (L.depth : ℝ) ≤ 20000 * nA * nB / γ ^ 3 ∧
      (∑ H : Oracle X ℓ, ∑ rA : G.RA, ∑ rB : G.RB,
          if oA (irun G H rA rB G.nMsg).2.1.1 = oB (irun G H rA rB G.nMsg).2.2.1
          then (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * G.pA rA * G.pB rB else 0) - γ ≤
        ∑ H : Oracle X ℓ, ∑ rA : G.RA, ∑ rB : G.RB,
          if g (irun G H rA rB G.nMsg).1 (L.learned H (irun G H rA rB G.nMsg).1) =
              oB (irun G H rA rB G.nMsg).2.2.1
          then (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * G.pA rA * G.pB rB else 0 := by
  have hsim : ∀ H rA rB, G.toCP.exec H rA rB = ((irun G H rA rB G.nMsg).1,
      (irun G H rA rB G.nMsg).2.1.2, (irun G H rA rB G.nMsg).2.2.2) ∧
      (replay G.stA 0 (irun G H rA rB G.nMsg).1 (G.initA rA) (irun G H rA rB G.nMsg).2.1.2).1 =
        (irun G H rA rB G.nMsg).2.1.1 ∧
      (replay G.stB 1 (irun G H rA rB G.nMsg).1 (G.initB rB) (irun G H rA rB G.nMsg).2.2.2).1 =
        (irun G H rA rB G.nMsg).2.2.1 := by
    intro H rA rB
    obtain ⟨h1, h2, h3⟩ := toCP_sim G H rA rB ⟨(hlog H rA rB).2.2.1, (hlog H rA rB).2.2.2⟩
      G.nMsg le_rfl
    refine ⟨h1, ?_, ?_⟩
    · have := h2 []; rw [List.append_nil] at this; rw [this]
    · have := h3 []; rw [List.append_nil] at this; rw [this]
  obtain ⟨L, g, hdep, hmain⟩ := MPCRO.ka_attack G.toCP
    (fun rA M T => oA (replay G.stA 0 M (G.initA rA) T).1)
    (fun rB M T => oB (replay G.stB 1 M (G.initB rB) T).1) nA nB hnA hnB
    (fun H rA rB _ _ => by
      rw [(hsim H rA rB).1]
      exact ⟨(hlog H rA rB).1, (hlog H rA rB).2.1⟩) γ hγ hγ1
  refine ⟨L, g, hdep, ?_⟩
  convert hmain using 1
  · congr 1
    apply Finset.sum_congr rfl; intro H _
    apply Finset.sum_congr rfl; intro rA _
    apply Finset.sum_congr rfl; intro rB _
    obtain ⟨h1, h2, h3⟩ := hsim H rA rB
    rw [h1]
    simp only [h2, h3]
    rfl
  · apply Finset.sum_congr rfl; intro H _
    apply Finset.sum_congr rfl; intro rA _
    apply Finset.sum_congr rfl; intro rB _
    obtain ⟨h1, h2, h3⟩ := hsim H rA rB
    rw [h1]
    simp only [h3]
    rfl

/-! ### Oracle-computation combinators -/

section Comb

variable {X : Type} {ℓ : ℕ} {α β : Type}

def bindC : OComp X (Bits ℓ) α → (α → OComp X (Bits ℓ) β) → OComp X (Bits ℓ) β
  | .ret a, f => f a
  | .query x k, f => .query x fun y => bindC (k y) f

lemma eval_bindC (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) (f : α → OComp X (Bits ℓ) β) :
    (bindC c f).eval H = (f (c.eval H)).eval H := by
  induction c with
  | ret a => rfl
  | query x k ih => exact ih (H x)

lemma queries_bindC (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) (f : α → OComp X (Bits ℓ) β) :
    (bindC c f).queries H = c.queries H ++ (f (c.eval H)).queries H := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    show x :: (bindC (k (H x)) f).queries H = (x :: (k (H x)).queries H) ++ _
    rw [ih]; rfl

lemma qlog_bindC (H : Oracle X ℓ) (c : OComp X (Bits ℓ) α) (f : α → OComp X (Bits ℓ) β) :
    qlog H (bindC c f) = qlog H c ++ qlog H (f (c.eval H)) := by
  unfold qlog; rw [queries_bindC, List.map_append]

/-- Run `c`, also returning its query–answer log (prefixed by `acc`). -/
def withLog (acc : KAQROM.Transcript X ℓ) :
    OComp X (Bits ℓ) α → OComp X (Bits ℓ) (α × KAQROM.Transcript X ℓ)
  | .ret a => .ret (a, acc)
  | .query x k => .query x fun y => withLog (acc ++ [(x, y)]) (k y)

lemma eval_withLog (H : Oracle X ℓ) (acc : KAQROM.Transcript X ℓ) (c : OComp X (Bits ℓ) α) :
    (withLog acc c).eval H = (c.eval H, acc ++ qlog H c) := by
  induction c generalizing acc with
  | ret a => simp [withLog, OComp.eval, qlog_ret]
  | query x k ih =>
    show (withLog (acc ++ [(x, H x)]) (k (H x))).eval H = _
    rw [ih, qlog_query]; simp [OComp.eval]

lemma queries_withLog (H : Oracle X ℓ) (acc : KAQROM.Transcript X ℓ) (c : OComp X (Bits ℓ) α) :
    (withLog acc c).queries H = c.queries H := by
  induction c generalizing acc with
  | ret a => rfl
  | query x k ih =>
    show x :: (withLog (acc ++ [(x, H x)]) (k (H x))).queries H = x :: (k (H x)).queries H
    rw [ih]

lemma qlog_withLog (H : Oracle X ℓ) (acc : KAQROM.Transcript X ℓ) (c : OComp X (Bits ℓ) α) :
    qlog H (withLog acc c) = qlog H c := by
  unfold qlog; rw [queries_withLog]

end Comb

section Seq

variable {X : Type} {ℓ : ℕ} {n : ℕ} {β : Type}

/-- Run the computations of the parties in `l` one after the other, collecting their results
and logs (default `d` and `[]` for parties not in `l`). -/
def seqP (d : β) : List (Fin n) → (Fin n → OComp X (Bits ℓ) β) →
    OComp X (Bits ℓ) ((Fin n → β) × (Fin n → KAQROM.Transcript X ℓ))
  | [], _ => .ret (fun _ => d, fun _ => [])
  | a :: l, comp => bindC (withLog [] (comp a)) fun p =>
      bindC (seqP d l comp) fun q => .ret (Function.update q.1 a p.1, Function.update q.2 a p.2)

lemma eval_seqP (H : Oracle X ℓ) (d : β) (l : List (Fin n)) (hl : l.Nodup)
    (comp : Fin n → OComp X (Bits ℓ) β) :
    (seqP d l comp).eval H = (fun a => if a ∈ l then (comp a).eval H else d,
      fun a => if a ∈ l then qlog H (comp a) else []) := by
  induction l with
  | nil => simp [seqP, OComp.eval]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    unfold seqP
    rw [eval_bindC, eval_bindC, ih hl.2, eval_withLog]
    simp only [OComp.eval, List.nil_append]
    ext b
    · simp only [List.mem_cons]
      rcases eq_or_ne b a with h | h
      · subst h; simp
      · rw [Function.update_of_ne h]; simp [h]
    · simp only [List.mem_cons]
      rcases eq_or_ne b a with h | h
      · subst h; simp
      · rw [Function.update_of_ne h]; simp [h]

lemma qlog_seqP_length (H : Oracle X ℓ) (d : β) (l : List (Fin n))
    (comp : Fin n → OComp X (Bits ℓ) β) :
    (qlog H (seqP d l comp)).length = (l.map fun a => (qlog H (comp a)).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold seqP
    rw [qlog_bindC, qlog_bindC, qlog_withLog]
    simp only [List.length_append, ih, List.map_cons, List.sum_cons]
    rw [show qlog H (OComp.ret _ : OComp X (Bits ℓ) ((Fin n → β) × (Fin n → KAQROM.Transcript X ℓ))) = [] from rfl]
    simp

end Seq

/-! ### The MPC protocol as a staged two-party protocol -/

section Embed

open MPCRO

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}

/-- Alice's state: the dealer's coins, the tapes, the correlated randomness, her view of the
transcript (all messages except those inside `S`), her parties' logs, her last own round and
the output of `c`. -/
structure AState (P : Protocol n X ℓ In Out) (c : Fin n) where
  ωD : P.ΩD
  τ : Fin n → P.Tape
  r : Option (Fin n → P.Corr)
  msgs : MPCRO.Transcript n
  qa : Fin n → KAQROM.Transcript X ℓ
  pend : RoundMsgs n
  out : Option (Out c)

/-- Bob's state: the database, the tapes, the correlated randomness of `S`, his view of the
transcript (all messages except those inside the complement of `S`) and his parties' logs. -/
structure BState (P : Protocol n X ℓ In Out) (N : ℕ) where
  D : Fin N → Bool
  τ : Fin n → P.Tape
  rS : Fin n → Option P.Corr
  msgs : MPCRO.Transcript n
  qa : Fin n → KAQROM.Transcript X ℓ

abbrev EMsg (P : Protocol n X ℓ In Out) := (Fin n → Option P.Corr) ⊕ RoundMsgs n

def zeroRow : Fin n → PIRLB.Bits := fun _ => []
def zeroRM : RoundMsgs n := fun _ _ => []

def lastRM {P : Protocol n X ℓ In Out} (pub : List (EMsg P)) : RoundMsgs n :=
  match pub.getLast? with
  | some (.inr m) => m
  | _ => zeroRM

def firstC {P : Protocol n X ℓ In Out} (pub : List (EMsg P)) : Fin n → Option P.Corr :=
  match pub.head? with
  | some (.inl r) => r
  | _ => fun _ => none

def Apart (S : Finset (Fin n)) (m : RoundMsgs n) : RoundMsgs n :=
  fun a b => if a ∉ S ∧ b ∈ S then m a b else []

def Bpart (S : Finset (Fin n)) (m : RoundMsgs n) : RoundMsgs n :=
  fun a b => if a ∈ S ∧ b ∉ S then m a b else []

def complA (S : Finset (Fin n)) (pend B : RoundMsgs n) : RoundMsgs n :=
  fun a b => if a ∉ S then pend a b else if b ∉ S then B a b else []

def complB (S : Finset (Fin n)) (own A : RoundMsgs n) : RoundMsgs n :=
  fun a b => if a ∈ S then own a b else if b ∈ S then A a b else []

def blankSS (S : Finset (Fin n)) (τ : MPCRO.Transcript n) : MPCRO.Transcript n :=
  τ.map fun m a b => if a ∈ S ∧ b ∈ S then [] else m a b

def blankCC (S : Finset (Fin n)) (τ : MPCRO.Transcript n) : MPCRO.Transcript n :=
  τ.map fun m a b => if a ∉ S ∧ b ∉ S then [] else m a b

def lC (S : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter fun a => a ∉ S
def lS (S : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter fun a => a ∈ S

lemma mem_lC (S : Finset (Fin n)) (a : Fin n) : a ∈ lC S ↔ a ∉ S := by
  unfold lC; simp

lemma mem_lS (S : Finset (Fin n)) (a : Fin n) : a ∈ lS S ↔ a ∈ S := by
  unfold lS; simp

lemma nodup_lC (S : Finset (Fin n)) : (lC S).Nodup := (List.nodup_finRange n).filter _
lemma nodup_lS (S : Finset (Fin n)) : (lS S).Nodup := (List.nodup_finRange n).filter _

lemma history_blankSS (S : Finset (Fin n)) (τ : MPCRO.Transcript n) (a : Fin n) (ha : a ∉ S) :
    history (blankSS S τ) a = history τ a := by
  unfold history blankSS
  rw [List.map_map]
  apply List.map_congr_left
  intro m _
  funext b
  simp [ha]

lemma history_blankCC (S : Finset (Fin n)) (τ : MPCRO.Transcript n) (a : Fin n) (ha : a ∈ S) :
    history (blankCC S τ) a = history τ a := by
  unfold history blankCC
  rw [List.map_map]
  apply List.map_congr_left
  intro m _
  funext b
  simp [ha]

lemma seqP_congr {β : Type} (d : β) (l : List (Fin n)) (comp comp' : Fin n → OComp X (Bits ℓ) β)
    (h : ∀ a ∈ l, comp a = comp' a) : seqP d l comp = seqP d l comp' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold seqP
    rw [h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

variable (P : Protocol n X ℓ In Out) (S : Finset (Fin n)) (c : Fin n) {N : ℕ}
  (x : (Fin N → Bool) → Fin N → ∀ a, In a) (i : Fin N)

/-- Alice's turn. -/
def stA (pub : List (EMsg P)) (s : AState P c) : OComp X (Bits ℓ) (AState P c × EMsg P) :=
  if pub.length = 0 then
    bindC (P.deal s.ωD) fun r => .ret ({ s with r := some r }, .inl (P.corrOn S r))
  else
    match s.r with
    | none => .ret (s, .inr zeroRM)
    | some r =>
      if (pub.length - 2) / 2 < P.rounds then
        bindC (seqP zeroRow (lC S) fun a => P.send a (x (fun _ => false) i a) (r a) (s.τ a)
            (history (if 4 ≤ pub.length then s.msgs ++ [complA S s.pend (lastRM pub)]
              else s.msgs) a) (s.qa a))
          fun q => .ret ({ s with
            msgs := if 4 ≤ pub.length then s.msgs ++ [complA S s.pend (lastRM pub)] else s.msgs
            qa := fun a => s.qa a ++ q.2 a
            pend := q.1 }, .inr (Apart S q.1))
      else
        bindC (P.output c (x (fun _ => false) i c) (r c) (s.τ c)
            (history (if 4 ≤ pub.length then s.msgs ++ [complA S s.pend (lastRM pub)]
              else s.msgs) c) (s.qa c))
          fun o => .ret ({ s with
            msgs := if 4 ≤ pub.length then s.msgs ++ [complA S s.pend (lastRM pub)] else s.msgs
            out := some o }, .inr zeroRM)

/-- Bob's turn. -/
def stB (pub : List (EMsg P)) (s : BState P N) : OComp X (Bits ℓ) (BState P N × EMsg P) :=
  if pub.length = 1 then .ret ({ s with rS := firstC pub }, .inr zeroRM)
  else
    bindC (seqP zeroRow (lS S) fun a => match s.rS a with
        | some ra => P.send a (x s.D i a) ra (s.τ a) (history s.msgs a) (s.qa a)
        | none => .ret zeroRow)
      fun q => .ret ({ s with
        msgs := s.msgs ++ [complB S q.1 (lastRM pub)]
        qa := fun a => s.qa a ++ q.2 a }, .inr (Bpart S q.1))

/-- The staged protocol: Alice runs the dealer and the parties outside `S`, Bob the parties in
`S`, with the database in Bob's randomness. -/
noncomputable abbrev emb (Q : ℕ) : Staged X ℓ (EMsg P) where
  RA := P.ΩD × (Fin n → P.Tape)
  RB := (Fin N → Bool) × (Fin n → P.Tape)
  pA := fun _ => (Fintype.card (P.ΩD × (Fin n → P.Tape)) : ℝ)⁻¹
  pB := fun _ => (Fintype.card ((Fin N → Bool) × (Fin n → P.Tape)) : ℝ)⁻¹
  pA_nonneg := fun _ => by positivity
  pA_sum := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  pB_nonneg := fun _ => by positivity
  pB_sum := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  SA := AState P c
  SB := BState P N
  initA := fun r => ⟨r.1, r.2, none, [], fun _ => [], zeroRM, none⟩
  initB := fun r => ⟨r.1, r.2, fun _ => none, [], fun _ => []⟩
  stA := stA P S c x i
  stB := stB P S x i
  nMsg := 2 * P.rounds + 3
  D := Q
  dflt := .inr zeroRM

end Embed

section Inv

open MPCRO

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}
variable (P : Protocol n X ℓ In Out) (S : Finset (Fin n)) (c : Fin n) {N : ℕ}
  (x : (Fin N → Bool) → Fin N → ∀ a, In a) (i : Fin N)

/-- The combined tapes. -/
def comb (τA τB : Fin n → P.Tape) : Fin n → P.Tape := fun a => if a ∈ S then τB a else τA a

/-- The coins of the MPC execution corresponding to a point of the staged protocol. -/
def coinsOf (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) : P.Coins :=
  (H, rA.1, comb P S rA.2 rB.2)

/-- The MPC state after `j` rounds. -/
def Ej (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) : ExecState n X ℓ :=
  (P.step H (x rB.1 i) (P.corr (coinsOf P S H rA rB)) (comb P S rA.2 rB.2))^[j] ⟨[], fun _ => []⟩

/-- Party `a`'s computation in round `j`. -/
def ctrue (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) (a : Fin n) :
    OComp X (Bits ℓ) (Fin n → PIRLB.Bits) :=
  P.send a (x rB.1 i a) (P.corr (coinsOf P S H rA rB) a) (comb P S rA.2 rB.2 a)
    (history (Ej P S x i H rA rB j).msgs a) ((Ej P S x i H rA rB j).qa a)

lemma Ej_succ_msgs (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) :
    (Ej P S x i H rA rB (j + 1)).msgs = (Ej P S x i H rA rB j).msgs ++
      [fun a b => (ctrue P S x i H rA rB j a).eval H b] := by
  unfold Ej; rw [Function.iterate_succ_apply']; rfl

lemma Ej_succ_qa (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) (a : Fin n) :
    (Ej P S x i H rA rB (j + 1)).qa a = (Ej P S x i H rA rB j).qa a ++
      qlog H (ctrue P S x i H rA rB j a) := by
  unfold Ej; rw [Function.iterate_succ_apply']; rfl

lemma Ej_length (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) :
    (Ej P S x i H rA rB j).msgs.length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Ej_succ_msgs, List.length_append, ih]; rfl

lemma Ej_zero (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) :
    Ej P S x i H rA rB 0 = ⟨[], fun _ => []⟩ := rfl

/-- The public transcript after the first `j` rounds. -/
def pubJ (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) : List (EMsg P) :=
  [Sum.inl (P.corrOn S (P.corr (coinsOf P S H rA rB))), Sum.inr zeroRM] ++
    (Ej P S x i H rA rB j).msgs.flatMap fun m => [Sum.inr (Apart S m), Sum.inr (Bpart S m)]

lemma pubJ_length (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) :
    (pubJ P S x i H rA rB j).length = 2 * j + 2 := by
  unfold pubJ
  rw [List.length_append]
  have : ∀ (l : MPCRO.Transcript n), (l.flatMap fun m =>
      [(Sum.inr (Apart S m) : EMsg P), Sum.inr (Bpart S m)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons m l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; ring
  rw [this, Ej_length]; simp; ring

/-- The invariant after Bob's turn of round `j - 1` (index `2j+1`). -/
def Inv (Q : ℕ) (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) : Prop :=
  let st := irun (emb P S c x i Q) H rA rB (2 * j + 2)
  st.1 = pubJ P S x i H rA rB j ∧
  st.2.1.1.ωD = rA.1 ∧ st.2.1.1.τ = rA.2 ∧
  st.2.1.1.r = some (P.corr (coinsOf P S H rA rB)) ∧
  st.2.1.1.msgs = (if j = 0 then [] else blankSS S (Ej P S x i H rA rB (j - 1)).msgs) ∧
  (∀ a ∉ S, st.2.1.1.qa a = (Ej P S x i H rA rB j).qa a) ∧
  (∀ m, (Ej P S x i H rA rB j).msgs.getLast? = some m → ∀ a ∉ S, st.2.1.1.pend a = m a) ∧
  st.2.1.1.out = none ∧
  st.2.2.1.D = rB.1 ∧ st.2.2.1.τ = rB.2 ∧
  st.2.2.1.rS = P.corrOn S (P.corr (coinsOf P S H rA rB)) ∧
  st.2.2.1.msgs = blankCC S (Ej P S x i H rA rB j).msgs ∧
  (∀ a ∈ S, st.2.2.1.qa a = (Ej P S x i H rA rB j).qa a) ∧
  st.2.1.2.length = (qlog H (P.deal rA.1)).length +
    ((lC S).map fun a => ((Ej P S x i H rA rB j).qa a).length).sum ∧
  st.2.2.2.length = ((lS S).map fun a => ((Ej P S x i H rA rB j).qa a).length).sum

lemma istep_even {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
    (G : Staged X ℓ Msg) (H : Oracle X ℓ)
    (s : List Msg × (G.SA × KAQROM.Transcript X ℓ) × (G.SB × KAQROM.Transcript X ℓ)) (m : ℕ)
    (hm : m % 2 = 0) : istep G H s m =
      (s.1 ++ [((G.stA s.1 s.2.1.1).eval H).2],
        (((G.stA s.1 s.2.1.1).eval H).1, s.2.1.2 ++ qlog H (G.stA s.1 s.2.1.1)), s.2.2) := by
  unfold istep; rw [if_pos hm]

lemma istep_odd {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
    (G : Staged X ℓ Msg) (H : Oracle X ℓ)
    (s : List Msg × (G.SA × KAQROM.Transcript X ℓ) × (G.SB × KAQROM.Transcript X ℓ)) (m : ℕ)
    (hm : m % 2 = 1) : istep G H s m =
      (s.1 ++ [((G.stB s.1 s.2.2.1).eval H).2], s.2.1,
        (((G.stB s.1 s.2.2.1).eval H).1, s.2.2.2 ++ qlog H (G.stB s.1 s.2.2.1))) := by
  unfold istep; rw [if_neg (by omega)]

lemma inv_zero (Q : ℕ) (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) : Inv P S c x i Q H rA rB 0 := by
  have e2 : irun (emb P S c x i Q) H rA rB 2 = istep (emb P S c x i Q) H
      (istep (emb P S c x i Q) H (irun (emb P S c x i Q) H rA rB 0) 0) 1 := by
    rw [irun_succ (emb P S c x i Q) H rA rB 1, irun_succ (emb P S c x i Q) H rA rB 0]
  rw [istep_even _ _ _ 0 rfl] at e2
  rw [istep_odd _ _ _ 1 rfl] at e2
  have hA : (emb P S c x i Q).stA (irun (emb P S c x i Q) H rA rB 0).1
      (irun (emb P S c x i Q) H rA rB 0).2.1.1 =
      bindC (P.deal rA.1) fun r => .ret (⟨rA.1, rA.2, some r, [], fun _ => [], zeroRM, none⟩,
        .inl (P.corrOn S r)) := by
    show stA P S c x i [] ⟨rA.1, rA.2, none, [], fun _ => [], zeroRM, none⟩ = _
    unfold stA; simp only [List.length_nil, ↓reduceIte]
  rw [hA, eval_bindC, qlog_bindC] at e2
  simp only [OComp.eval] at e2
  unfold Inv
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [e2]
  have hB : stB P S x i ((irun (emb P S c x i Q) H rA rB 0).1 ++
      [Sum.inl (P.corrOn S ((P.deal rA.1).eval H))]) (irun (emb P S c x i Q) H rA rB 0).2.2.1 =
      .ret ((⟨rB.1, rB.2, P.corrOn S ((P.deal rA.1).eval H), [], fun _ => []⟩ : BState P N),
        (Sum.inr zeroRM : EMsg P)) := by
    show stB P S x i [Sum.inl (P.corrOn S ((P.deal rA.1).eval H))]
      ⟨rB.1, rB.2, fun _ => none, [], fun _ => []⟩ = _
    unfold stB; simp only [List.length_singleton, ↓reduceIte]; rfl
  simp only at hB ⊢
  rw [hB]
  simp only [OComp.eval, qlog_ret, List.append_nil, List.nil_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | trivial
    | rfl
    | (intro a _; rfl)
    | (intro m hm; simp [Ej_zero] at hm)
    | simp [Ej_zero, qlog, irun]

lemma stA_round (pub : List (EMsg P)) (s : AState P c) (r : Fin n → P.Corr)
    (hlen : pub.length ≠ 0) (hr : s.r = some r) (hj : (pub.length - 2) / 2 < P.rounds)
    (comp : Fin n → OComp X (Bits ℓ) (Fin n → PIRLB.Bits))
    (hcomp : ∀ a ∈ lC S, P.send a (x (fun _ => false) i a) (r a) (s.τ a)
      (history (if 4 ≤ pub.length then s.msgs ++ [complA S s.pend (lastRM pub)] else s.msgs) a)
      (s.qa a) = comp a) :
    stA P S c x i pub s = bindC (seqP zeroRow (lC S) comp) fun q => .ret ({ s with
      msgs := if 4 ≤ pub.length then s.msgs ++ [complA S s.pend (lastRM pub)] else s.msgs
      qa := fun a => s.qa a ++ q.2 a
      pend := q.1 }, .inr (Apart S q.1)) := by
  unfold stA
  rw [if_neg hlen]
  split
  · rename_i h; rw [hr] at h; exact absurd h (by simp)
  · rename_i r' h
    rw [hr] at h
    cases h
    rw [if_pos hj, seqP_congr _ _ _ _ hcomp]

lemma stA_out (pub : List (EMsg P)) (s : AState P c) (r : Fin n → P.Corr)
    (hlen : pub.length ≠ 0) (hr : s.r = some r) (hj : ¬ (pub.length - 2) / 2 < P.rounds) :
    stA P S c x i pub s = bindC (P.output c (x (fun _ => false) i c) (r c) (s.τ c)
            (history (if 4 ≤ pub.length then s.msgs ++ [complA S s.pend (lastRM pub)]
              else s.msgs) c) (s.qa c))
          fun o => .ret ({ s with
            msgs := if 4 ≤ pub.length then s.msgs ++ [complA S s.pend (lastRM pub)] else s.msgs
            out := some o }, .inr zeroRM) := by
  unfold stA
  rw [if_neg hlen]
  split
  · rename_i h; rw [hr] at h; exact absurd h (by simp)
  · rename_i r' h
    rw [hr] at h
    cases h
    rw [if_neg hj]

lemma stB_round (pub : List (EMsg P)) (s : BState P N) (hlen : pub.length ≠ 1)
    (comp : Fin n → OComp X (Bits ℓ) (Fin n → PIRLB.Bits))
    (hcomp : ∀ a ∈ lS S, (match s.rS a with
        | some ra => P.send a (x s.D i a) ra (s.τ a) (history s.msgs a) (s.qa a)
        | none => .ret zeroRow) = comp a) :
    stB P S x i pub s = bindC (seqP zeroRow (lS S) comp) fun q => .ret ({ s with
        msgs := s.msgs ++ [complB S q.1 (lastRM pub)]
        qa := fun a => s.qa a ++ q.2 a }, .inr (Bpart S q.1)) := by
  unfold stB
  rw [if_neg hlen, seqP_congr _ _ _ _ hcomp]

lemma lastRM_snoc (pub : List (EMsg P)) (m : RoundMsgs n) :
    lastRM (pub ++ [Sum.inr m]) = m := by
  unfold lastRM; rw [List.getLast?_concat]

lemma pubJ_succ (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) :
    pubJ P S x i H rA rB (j + 1) = pubJ P S x i H rA rB j ++
      [Sum.inr (Apart S fun a b => (ctrue P S x i H rA rB j a).eval H b),
        Sum.inr (Bpart S fun a b => (ctrue P S x i H rA rB j a).eval H b)] := by
  unfold pubJ
  rw [Ej_succ_msgs, List.flatMap_append, List.append_assoc]
  rfl

lemma blankSS_snoc (τ : MPCRO.Transcript n) (m : RoundMsgs n) :
    blankSS S (τ ++ [m]) = blankSS S τ ++ [fun a b => if a ∈ S ∧ b ∈ S then [] else m a b] := by
  unfold blankSS; rw [List.map_append]; rfl

lemma blankCC_snoc (τ : MPCRO.Transcript n) (m : RoundMsgs n) :
    blankCC S (τ ++ [m]) = blankCC S τ ++ [fun a b => if a ∉ S ∧ b ∉ S then [] else m a b] := by
  unfold blankCC; rw [List.map_append]; rfl

lemma sum_qa_succ (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) (l : List (Fin n)) :
    (l.map fun a => ((Ej P S x i H rA rB (j + 1)).qa a).length).sum =
      (l.map fun a => ((Ej P S x i H rA rB j).qa a).length).sum +
        (l.map fun a => (qlog H (ctrue P S x i H rA rB j a)).length).sum := by
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [Ej_succ_qa, List.length_append]

lemma inv_succ (hxC : ∀ (D D' : Fin N → Bool) (i : Fin N), ∀ a ∉ S, x D i a = x D' i a)
    (Q : ℕ) (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) (j : ℕ) (hj : j < P.rounds)
    (h : Inv P S c x i Q H rA rB j) : Inv P S c x i Q H rA rB (j + 1) := by
  unfold Inv at h
  obtain ⟨hpub, hωD, hτ, hr, hmsgs, hqa, hpend, hout, hD, hτB, hrS, hmsgsB, hqaB, hlA, hlB⟩ := h
  set st0 := irun (emb P S c x i Q) H rA rB (2 * j + 2) with hst0
  have hm1 : irun (emb P S c x i Q) H rA rB (2 * (j + 1) + 2) =
      istep (emb P S c x i Q) H (istep (emb P S c x i Q) H st0 (2 * j + 2)) (2 * j + 2 + 1) := by
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 by ring,
      irun_succ (emb P S c x i Q) H rA rB (2 * j + 2 + 1),
      irun_succ (emb P S c x i Q) H rA rB (2 * j + 2)]
  rw [istep_even _ _ st0 (2 * j + 2) (by omega)] at hm1
  rw [istep_odd _ _ _ (2 * j + 2 + 1) (by omega)] at hm1
  -- Alice's turn
  have hmsgs' : (if 4 ≤ (pubJ P S x i H rA rB j).length then st0.2.1.1.msgs ++
      [complA S st0.2.1.1.pend (lastRM (pubJ P S x i H rA rB j))] else st0.2.1.1.msgs) =
      blankSS S (Ej P S x i H rA rB j).msgs := by
    rw [pubJ_length]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [if_neg (by omega), hmsgs, if_pos rfl]; rfl
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_lt h0
      rw [if_pos (by omega), hmsgs, if_neg (by omega), show 0 + j' + 1 = j' + 1 by ring,
        pubJ_succ, show [Sum.inr (Apart S fun a b => (ctrue P S x i H rA rB j' a).eval H b),
          (Sum.inr (Bpart S fun a b => (ctrue P S x i H rA rB j' a).eval H b) : EMsg P)] =
          [Sum.inr (Apart S fun a b => (ctrue P S x i H rA rB j' a).eval H b)] ++
          [Sum.inr (Bpart S fun a b => (ctrue P S x i H rA rB j' a).eval H b)] from rfl,
        ← List.append_assoc, lastRM_snoc, Nat.add_sub_cancel, Ej_succ_msgs, blankSS_snoc]
      congr 2
      funext a b
      have hp := hpend _ (by rw [show 0 + j' + 1 = j' + 1 by ring, Ej_succ_msgs,
        List.getLast?_concat])
      unfold complA Bpart
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hp a]
  have hA := stA_round P S c x i (pubJ P S x i H rA rB j) st0.2.1.1
    (P.corr (coinsOf P S H rA rB)) (by rw [pubJ_length]; omega) hr
    (by rw [pubJ_length]; omega) (ctrue P S x i H rA rB j) (by
      intro a ha
      rw [mem_lC] at ha
      rw [hmsgs', hτ, hqa a ha, history_blankSS S _ a ha, hxC (fun _ => false) rB.1 i a ha]
      unfold ctrue comb
      simp [ha])
  rw [hpub] at hm1
  simp only [emb] at hm1
  rw [hA, eval_bindC, eval_seqP H _ _ (nodup_lC S), qlog_bindC] at hm1
  simp only [OComp.eval] at hm1
  -- Bob's turn
  have hB := stB_round P S x i (pubJ P S x i H rA rB j ++ [Sum.inr (Apart S fun a =>
      if a ∈ lC S then OComp.eval H (ctrue P S x i H rA rB j a) else zeroRow)]) st0.2.2.1
    (by rw [List.length_append, pubJ_length]; simp) (ctrue P S x i H rA rB j) (by
      intro a ha
      rw [mem_lS] at ha
      rw [hrS]
      simp only [Protocol.corrOn, if_pos ha]
      rw [hD, hτB, hmsgsB, hqaB a ha, history_blankCC S _ a ha]
      unfold ctrue comb
      simp [ha])
  rw [hB, eval_bindC, eval_seqP H _ _ (nodup_lS S), qlog_bindC] at hm1
  simp only [OComp.eval, qlog_ret, List.append_nil] at hm1
  have hAeq : (Apart S fun a => if a ∈ lC S then OComp.eval H (ctrue P S x i H rA rB j a)
      else zeroRow) = Apart S fun a b => (ctrue P S x i H rA rB j a).eval H b := by
    funext a b; unfold Apart
    by_cases ha : a ∈ S <;> simp [ha, mem_lC]
  have hBeq : (Bpart S fun a => if a ∈ lS S then OComp.eval H (ctrue P S x i H rA rB j a)
      else zeroRow) = Bpart S fun a b => (ctrue P S x i H rA rB j a).eval H b := by
    funext a b; unfold Bpart
    by_cases ha : a ∈ S <;> simp [ha, mem_lS]
  unfold Inv
  rw [hm1]
  dsimp only
  have hlast : (Ej P S x i H rA rB (j + 1)).msgs.getLast? =
      some (fun a b => (ctrue P S x i H rA rB j a).eval H b) := by
    rw [Ej_succ_msgs, List.getLast?_concat]
  refine ⟨?_, hωD, hτ, hr, ?_, ?_, ?_, hout, hD, hτB, hrS, ?_, ?_, ?_, ?_⟩
  · rw [pubJ_succ, hAeq, hBeq, List.append_assoc]; rfl
  · simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false]
    exact hmsgs'
  · intro a ha
    rw [hqa a ha, Ej_succ_qa, if_pos ((mem_lC S a).mpr ha)]
  · intro m hm a ha
    rw [hlast] at hm
    cases hm
    rw [if_pos ((mem_lC S a).mpr ha)]
  · rw [hmsgsB, lastRM_snoc, Ej_succ_msgs, blankCC_snoc]
    congr 2
    funext a b
    unfold complB Apart
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, mem_lC, mem_lS]
  · intro a ha
    rw [hqaB a ha, Ej_succ_qa, if_pos ((mem_lS S a).mpr ha)]
  · rw [List.length_append, hlA, qlog_seqP_length, sum_qa_succ]; ring
  · rw [List.length_append, hlB, qlog_seqP_length, sum_qa_succ]

lemma inv_all (hxC : ∀ (D D' : Fin N → Bool) (i : Fin N), ∀ a ∉ S, x D i a = x D' i a)
    (Q : ℕ) (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) : ∀ j ≤ P.rounds, Inv P S c x i Q H rA rB j := by
  intro j hj
  induction j with
  | zero => exact inv_zero P S c x i Q H rA rB
  | succ j ih => exact inv_succ P S c x i hxC Q H rA rB j (by omega) (ih (by omega))

lemma final_state (hxC : ∀ (D D' : Fin N → Bool) (i : Fin N), ∀ a ∉ S, x D i a = x D' i a)
    (hc : c ∉ S) (Q : ℕ) (H : Oracle X ℓ) (rA : P.ΩD × (Fin n → P.Tape))
    (rB : (Fin N → Bool) × (Fin n → P.Tape)) :
    (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).1 =
        pubJ P S x i H rA rB P.rounds ++ [Sum.inr zeroRM] ∧
      (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.1.1.out =
        some (P.out (x rB.1 i) (coinsOf P S H rA rB) c) ∧
      (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.2.1.D = rB.1 ∧
      (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.1.2.length =
        (qlog H (P.deal rA.1)).length +
          ((lC S).map fun a => ((Ej P S x i H rA rB P.rounds).qa a).length).sum +
          ((P.outComp (x rB.1 i) (coinsOf P S H rA rB) c).queries H).length ∧
      (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.2.2.length =
        ((lS S).map fun a => ((Ej P S x i H rA rB P.rounds).qa a).length).sum := by
  have h := inv_all P S c x i hxC Q H rA rB P.rounds le_rfl
  unfold Inv at h
  obtain ⟨hpub, hωD, hτ, hr, hmsgs, hqa, hpend, hout, hD, hτB, hrS, hmsgsB, hqaB, hlA, hlB⟩ := h
  set st0 := irun (emb P S c x i Q) H rA rB (2 * P.rounds + 2) with hst0
  have hm1 : irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3) =
      istep (emb P S c x i Q) H st0 (2 * P.rounds + 2) := by
    rw [show 2 * P.rounds + 3 = 2 * P.rounds + 2 + 1 by ring,
      irun_succ (emb P S c x i Q) H rA rB (2 * P.rounds + 2)]
  rw [istep_even _ _ st0 (2 * P.rounds + 2) (by omega)] at hm1
  have hmsgs' : (if 4 ≤ (pubJ P S x i H rA rB P.rounds).length then st0.2.1.1.msgs ++
      [complA S st0.2.1.1.pend (lastRM (pubJ P S x i H rA rB P.rounds))] else st0.2.1.1.msgs) =
      blankSS S (Ej P S x i H rA rB P.rounds).msgs := by
    rw [pubJ_length]
    rcases Nat.eq_zero_or_pos P.rounds with h0 | h0
    · rw [h0] at hmsgs ⊢
      rw [if_neg (by omega), hmsgs, if_pos rfl]; rfl
    · obtain ⟨j', hj'⟩ := Nat.exists_eq_add_of_lt h0
      rw [show 0 + j' + 1 = j' + 1 by ring] at hj'
      rw [hj'] at hmsgs hpend ⊢
      rw [if_pos (by omega), hmsgs, if_neg (by omega),
        pubJ_succ, show [Sum.inr (Apart S fun a b => (ctrue P S x i H rA rB j' a).eval H b),
          (Sum.inr (Bpart S fun a b => (ctrue P S x i H rA rB j' a).eval H b) : EMsg P)] =
          [Sum.inr (Apart S fun a b => (ctrue P S x i H rA rB j' a).eval H b)] ++
          [Sum.inr (Bpart S fun a b => (ctrue P S x i H rA rB j' a).eval H b)] from rfl,
        ← List.append_assoc, lastRM_snoc, Nat.add_sub_cancel, Ej_succ_msgs, blankSS_snoc]
      congr 2
      funext a b
      have hp := hpend _ (by rw [Ej_succ_msgs, List.getLast?_concat])
      unfold complA Bpart
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, hp a]
  have hA := stA_out P S c x i (pubJ P S x i H rA rB P.rounds) st0.2.1.1
    (P.corr (coinsOf P S H rA rB)) (by rw [pubJ_length]; omega) hr
    (by rw [pubJ_length]; omega)
  have hcomp : P.output c (x (fun _ => false) i c) (P.corr (coinsOf P S H rA rB) c) (st0.2.1.1.τ c)
      (history (if 4 ≤ (pubJ P S x i H rA rB P.rounds).length then st0.2.1.1.msgs ++
        [complA S st0.2.1.1.pend (lastRM (pubJ P S x i H rA rB P.rounds))] else st0.2.1.1.msgs) c)
      (st0.2.1.1.qa c) = P.outComp (x rB.1 i) (coinsOf P S H rA rB) c := by
    rw [hmsgs', hτ, hqa c hc, history_blankSS S _ c hc, hxC (fun _ => false) rB.1 i c hc]
    unfold Protocol.outComp
    have hτc : rA.2 c = (coinsOf P S H rA rB).2.2 c := by
      unfold coinsOf comb; simp [hc]
    rw [hτc]
    rfl
  rw [hpub] at hm1
  simp only [emb] at hm1
  rw [hA, hcomp, eval_bindC, qlog_bindC] at hm1
  simp only [OComp.eval, qlog_ret, List.append_nil] at hm1
  rw [hm1]
  dsimp only
  refine ⟨rfl, rfl, hD, ?_, hlB⟩
  rw [List.length_append, hlA, qlog_length, qlog_length]

end Inv

/-! ### Running a query tree as an oracle computation -/

section RunT

variable {X : Type} {ℓ : ℕ} {M : Type}

/-- Run the query tree `L` on input `m` for `k` steps from the learned pairs `t`. -/
def runT (L : QueryTree M X ℓ) (m : M) : ℕ → KAQROM.Transcript X ℓ →
    OComp X (Bits ℓ) (KAQROM.Transcript X ℓ)
  | 0, t => .ret t
  | k + 1, t => match L.next m t with
    | none => .ret t
    | some x => .query x fun y => runT L m k (t ++ [(x, y)])

lemma eval_runT (L : QueryTree M X ℓ) (m : M) (H : Oracle X ℓ) (k : ℕ)
    (t : KAQROM.Transcript X ℓ) :
    (runT L m k t).eval H = (fun t => match L.next m t with
      | some x => t ++ [(x, H x)]
      | none => t)^[k] t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    unfold runT
    cases h : L.next m t with
    | none =>
      simp only [OComp.eval, h]
      exact (Function.iterate_fixed (by simp [h]) k).symm
    | some x =>
      simp only [OComp.eval, h]
      exact ih _

lemma queries_runT (L : QueryTree M X ℓ) (m : M) (H : Oracle X ℓ) (k : ℕ)
    (t : KAQROM.Transcript X ℓ) : ((runT L m k t).queries H).length ≤ k := by
  induction k generalizing t with
  | zero => simp [runT, OComp.queries]
  | succ k ih =>
    unfold runT
    cases h : L.next m t with
    | none => simp [OComp.queries]
    | some x =>
      simp only [OComp.queries, List.length_cons]
      exact Nat.succ_le_succ (ih _)

lemma learned_eq_runT' (L : QueryTree M X ℓ) (H : Oracle X ℓ) (m : M) :
    L.learned H m = (runT L m L.depth []).eval H := by
  rw [eval_runT]
  unfold QueryTree.learned
  rw [foldl_const, List.length_range]
  congr 1

end RunT

/-! ### Probability bookkeeping -/

section Prob

open MPCRO

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}
variable (P : Protocol n X ℓ In Out) (S : Finset (Fin n))

lemma prob_eq_avg {Ω : Type*} [Fintype Ω] (R : Ω → Prop) :
    prob R = avg (fun ω => by classical exact if R ω then (1 : ℝ) else 0) := by
  classical
  unfold prob avg
  congr 1
  rw [Finset.sum_boole]

lemma avg_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (g : A × B → ℝ) :
    avg g = avg (fun a => avg (fun b => g (a, b))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div]
  have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [div_div, mul_comm]

lemma prob_prod {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (R : A × B → Prop) :
    prob R = avg (fun a => prob (fun b => R (a, b))) := by
  rw [prob_eq_avg, avg_prod]
  congr 1; funext a; rw [prob_eq_avg]

lemma avg_mono {Ω : Type*} [Fintype Ω] (g h : Ω → ℝ) (hgh : ∀ ω, g ω ≤ h ω) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hgh ω) (Nat.cast_nonneg _)

lemma avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (r : ℝ) : avg (fun _ : Ω => r) = r := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp

lemma avg_sub_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ) (r : ℝ) :
    avg (fun ω => g ω - r) = avg g - r := by
  unfold avg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp

lemma comb_invol : Function.Involutive
    (fun p : (Fin n → P.Tape) × (Fin n → P.Tape) => (comb P S p.1 p.2, comb P S p.2 p.1)) := by
  intro p
  ext a <;> by_cases ha : a ∈ S <;> simp [comb, ha]

lemma sum_comb (f : (Fin n → P.Tape) → ℝ) :
    ∑ τA, ∑ τB, f (comb P S τA τB) = (Fintype.card (Fin n → P.Tape) : ℝ) * ∑ τ, f τ := by
  rw [← Fintype.sum_prod_type' (f := fun τA τB => f (comb P S τA τB))]
  have := Equiv.sum_comp (comb_invol P S).toPerm (fun q => f q.1)
  simp only [Function.Involutive.coe_toPerm] at this
  rw [this, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

lemma prob_le_one {Ω : Type*} [Fintype Ω] (R : Ω → Prop) : prob R ≤ 1 := by
  classical
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_filter_le _ _

lemma prob_mono {Ω : Type*} [Fintype Ω] (R R' : Ω → Prop) (h : ∀ ω, R ω → R' ω) :
    prob R ≤ prob R' := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun ω hω => by simp at hω ⊢; exact h ω hω)

lemma sum_eq_prob {N : ℕ} (F : (Fin N → Bool) → P.Coins → Prop) :
    (∑ H : Oracle X ℓ, ∑ rA : P.ΩD × (Fin n → P.Tape), ∑ rB : (Fin N → Bool) × (Fin n → P.Tape),
      by classical exact if F rB.1 (coinsOf P S H rA rB) then
        (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * (Fintype.card (P.ΩD × (Fin n → P.Tape)) : ℝ)⁻¹ *
          (Fintype.card ((Fin N → Bool) × (Fin n → P.Tape)) : ℝ)⁻¹ else 0) =
      prob (fun p : (Fin N → Bool) × P.Coins => F p.1 p.2) := by
  classical
  rw [prob_eq_avg]
  unfold avg
  set w := (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * (Fintype.card (P.ΩD × (Fin n → P.Tape)) : ℝ)⁻¹ *
    (Fintype.card ((Fin N → Bool) × (Fin n → P.Tape)) : ℝ)⁻¹ with hw
  set g : (Fin N → Bool) → P.Coins → ℝ := fun D ω => if F D ω then 1 else 0 with hg
  have h1 : ∀ H rA rB, (if F rB.1 (coinsOf P S H rA rB) then w else 0) =
      w * g rB.1 (coinsOf P S H rA rB) := by
    intro H rA rB; simp only [hg]; split_ifs <;> ring
  simp only [h1, ← Finset.mul_sum]
  have h2 : ∑ H : Oracle X ℓ, ∑ rA : P.ΩD × (Fin n → P.Tape),
      ∑ rB : (Fin N → Bool) × (Fin n → P.Tape), g rB.1 (coinsOf P S H rA rB) =
      (Fintype.card (Fin n → P.Tape) : ℝ) * ∑ p : (Fin N → Bool) × P.Coins, g p.1 p.2 := by
    calc ∑ H : Oracle X ℓ, ∑ rA : P.ΩD × (Fin n → P.Tape),
          ∑ rB : (Fin N → Bool) × (Fin n → P.Tape), g rB.1 (coinsOf P S H rA rB)
        = ∑ H : Oracle X ℓ, ∑ ωD : P.ΩD, ∑ D : Fin N → Bool, ∑ τA : Fin n → P.Tape,
            ∑ τB : Fin n → P.Tape, g D (H, ωD, comb P S τA τB) := by
          apply Finset.sum_congr rfl; intro H _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro ωD _
          simp only [Fintype.sum_prod_type]
          exact Finset.sum_comm
      _ = ∑ H : Oracle X ℓ, ∑ ωD : P.ΩD, ∑ D : Fin N → Bool,
            (Fintype.card (Fin n → P.Tape) : ℝ) * ∑ τ : Fin n → P.Tape, g D (H, ωD, τ) := by
          apply Finset.sum_congr rfl; intro H _
          apply Finset.sum_congr rfl; intro ωD _
          apply Finset.sum_congr rfl; intro D _
          exact sum_comb P S (fun τ => g D (H, ωD, τ))
      _ = (Fintype.card (Fin n → P.Tape) : ℝ) * ∑ D : Fin N → Bool, ∑ H : Oracle X ℓ,
            ∑ ωD : P.ΩD, ∑ τ : Fin n → P.Tape, g D (H, ωD, τ) := by
          have e3 : ∀ (f : Oracle X ℓ → P.ΩD → (Fin N → Bool) → ℝ),
              ∑ H, ∑ ωD, ∑ D, f H ωD D = ∑ D, ∑ H, ∑ ωD, f H ωD D := by
            intro f
            calc _ = ∑ H, ∑ D, ∑ ωD, f H ωD D := Finset.sum_congr rfl (fun H _ => Finset.sum_comm)
              _ = _ := Finset.sum_comm
          simp only [Finset.mul_sum]
          exact e3 (fun H ωD D => ∑ τ, (Fintype.card (Fin n → P.Tape) : ℝ) * g D (H, ωD, τ))
      _ = _ := by
          congr 1
          simp only [Fintype.sum_prod_type]
  rw [h2, ← mul_assoc]
  have hc : w * (Fintype.card (Fin n → P.Tape) : ℝ) =
      (Fintype.card ((Fin N → Bool) × P.Coins) : ℝ)⁻¹ := by
    have : (0 : ℝ) < Fintype.card (Fin n → P.Tape) := by exact_mod_cast Fintype.card_pos
    rw [hw]
    simp only [Fintype.card_prod]
    push_cast
    field_simp
  rw [hc, inv_mul_eq_div]

end Prob

/-! ### Assembly -/

section Main

open MPCRO

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}

def enc (P : Protocol n X ℓ In Out) (S : Finset (Fin n)) (r : Fin n → Option P.Corr)
    (τ : MPCRO.Transcript n) : List (EMsg P) :=
  [Sum.inl r, Sum.inr zeroRM] ++ τ.flatMap (fun m => [Sum.inr (Apart S m), Sum.inr (Bpart S m)]) ++
    [Sum.inr zeroRM]

lemma enc_cut (P : Protocol n X ℓ In Out) (S : Finset (Fin n)) (r : Fin n → Option P.Corr)
    (τ : MPCRO.Transcript n) :
    enc P S r (cut S τ) = [Sum.inl r, Sum.inr zeroRM] ++
      τ.flatMap (fun m => [Sum.inr (Apart S m), Sum.inr (Bpart S m)]) ++ [Sum.inr zeroRM] := by
  unfold enc cut
  rw [List.flatMap_map]
  congr 2
  apply List.flatMap_congr
  intro m _
  have h1 : Apart S (fun a b => if (a ∈ S ↔ b ∈ S) then [] else m a b) = Apart S m := by
    funext a b; unfold Apart; by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  have h2 : Bpart S (fun a b => if (a ∈ S ↔ b ∈ S) then [] else m a b) = Bpart S m := by
    funext a b; unfold Bpart; by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  rw [h1, h2]

lemma list_sum_le (l : List (Fin n)) (hl : l.Nodup) (f : Fin n → ℕ) :
    (l.map f).sum ≤ ∑ a, f a := by
  rw [← List.sum_toFinset f hl]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Main

section Key

open MPCRO

lemma key {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}
    (P : Protocol n X ℓ In Out) (f : (∀ a, In a) → ∀ a, Out a) (S : Finset (Fin n)) (c : Fin n)
    (hc : c ∉ S) (N : ℕ) (x : (Fin N → Bool) → Fin N → ∀ a, In a) (dec : Fin N → Out c → Bool)
    (hC : ∀ (D D' : Fin N → Bool) (i : Fin N), ∀ a ∉ S, x D i a = x D' i a)
    (hdec : ∀ D i, dec i (f (x D i) c) = D i)
    (Q : ℕ) (ε : ℝ) (hQ : P.QueryBound Q) (hcor : P.Correct f ε) (i : Fin N) :
    ∃ Ei : (Fin n → Option P.Corr) → MPCRO.Transcript n → OComp X (KAQROM.Bits ℓ) Bool,
      (∀ r τ, (Ei r τ).QueryBounded (20000000000 * (Q + 1) ^ 2)) ∧
      1 - ε - 1 / 100 ≤ prob fun p : (Fin N → Bool) × P.Coins =>
        (Ei (P.corrOn S (P.corr p.2)) (cut S (P.trans (x p.1 i) p.2))).eval p.2.1 = p.1 i := by
  classical
  let oA : AState P c → Bool := fun s => match s.out with
    | some o => dec i o
    | none => false
  let oB : BState P N → Bool := fun s => s.D i
  have hlog : ∀ H rA rB,
      (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).2.1.2.length ≤ Q + 1 ∧
      (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).2.2.2.length ≤ Q + 1 ∧
      (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).2.1.2.length ≤
        (emb P S c x i Q).D ∧
      (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).2.2.2.length ≤
        (emb P S c x i Q).D := by
    intro H rA rB
    obtain ⟨_, _, _, hlA, hlB⟩ := final_state P S c x i hC hc Q H rA rB
    have hq := hQ (x rB.1 i) (coinsOf P S H rA rB)
    unfold Protocol.queryCount at hq
    have hex : P.exec (x rB.1 i) (coinsOf P S H rA rB) = Ej P S x i H rA rB P.rounds := rfl
    rw [hex] at hq
    have h1 := list_sum_le (lC S) (nodup_lC S)
      (fun a => ((Ej P S x i H rA rB P.rounds).qa a).length)
    have h1' := list_sum_le (lS S) (nodup_lS S)
      (fun a => ((Ej P S x i H rA rB P.rounds).qa a).length)
    have h2 : ((P.outComp (x rB.1 i) (coinsOf P S H rA rB) c).queries H).length ≤
        ∑ a, ((P.outComp (x rB.1 i) (coinsOf P S H rA rB) a).queries
          (coinsOf P S H rA rB).1).length :=
      Finset.single_le_sum (f := fun a => ((P.outComp (x rB.1 i) (coinsOf P S H rA rB) a).queries
          (coinsOf P S H rA rB).1).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    have h3 : (qlog H (P.deal rA.1)).length =
        ((P.deal (coinsOf P S H rA rB).2.1).queries (coinsOf P S H rA rB).1).length := by
      rw [qlog_length]; rfl
    show (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.1.2.length ≤ Q + 1 ∧
      (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.2.2.length ≤ Q + 1 ∧
      (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.1.2.length ≤ Q ∧
      (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.2.2.length ≤ Q
    rw [hlA, hlB]
    refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨L, g, hdep, hmain⟩ := staged_attack (emb P S c x i Q) oA oB (Q + 1) (Q + 1)
    (by omega) (by omega) hlog (1 / 100) (by norm_num) (by norm_num)
  refine ⟨fun r τ => bindC (runT L (enc P S r τ) L.depth []) (fun t => .ret (g (enc P S r τ) t)),
    ?_, ?_⟩
  · intro r τ O
    show ((bindC (runT L (enc P S r τ) L.depth []) _).queries O).length ≤ _
    rw [queries_bindC]
    simp only [OComp.queries, List.append_nil]
    have h1 := queries_runT L (enc P S r τ) O L.depth []
    have hd : (L.depth : ℝ) ≤ ((20000000000 * (Q + 1) ^ 2 : ℕ) : ℝ) := by
      refine hdep.trans (le_of_eq ?_)
      push_cast; ring
    have : L.depth ≤ 20000000000 * (Q + 1) ^ 2 := by exact_mod_cast hd
    omega
  · have hLHS : (∑ H : Oracle X ℓ, ∑ rA : (emb P S c x i Q).RA, ∑ rB : (emb P S c x i Q).RB,
        if oA (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).2.1.1 =
            oB (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).2.2.1
        then (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * (emb P S c x i Q).pA rA * (emb P S c x i Q).pB rB
        else 0) = prob (fun p : (Fin N → Bool) × P.Coins =>
          dec i (P.out (x p.1 i) p.2 c) = p.1 i) := by
      rw [← sum_eq_prob P S (fun D ω => dec i (P.out (x D i) ω c) = D i)]
      apply Finset.sum_congr rfl; intro H _
      apply Finset.sum_congr rfl; intro rA _
      apply Finset.sum_congr rfl; intro rB _
      obtain ⟨_, hout, hD, _, _⟩ := final_state P S c x i hC hc Q H rA rB
      show (if oA (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.1.1 =
          oB (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.2.1 then _ else _) = _
      simp only [oA, oB, hout, hD]
      split_ifs <;> rfl
    have hRHS : (∑ H : Oracle X ℓ, ∑ rA : (emb P S c x i Q).RA, ∑ rB : (emb P S c x i Q).RB,
        if g (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).1
            (L.learned H (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).1) =
            oB (irun (emb P S c x i Q) H rA rB (emb P S c x i Q).nMsg).2.2.1
        then (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * (emb P S c x i Q).pA rA * (emb P S c x i Q).pB rB
        else 0) = prob (fun p : (Fin N → Bool) × P.Coins =>
          (bindC (runT L (enc P S (P.corrOn S (P.corr p.2)) (cut S (P.trans (x p.1 i) p.2)))
            L.depth []) (fun t => .ret (g (enc P S (P.corrOn S (P.corr p.2))
              (cut S (P.trans (x p.1 i) p.2))) t))).eval p.2.1 = p.1 i) := by
      rw [← sum_eq_prob P S (fun D ω =>
        (bindC (runT L (enc P S (P.corrOn S (P.corr ω)) (cut S (P.trans (x D i) ω)))
            L.depth []) (fun t => .ret (g (enc P S (P.corrOn S (P.corr ω))
              (cut S (P.trans (x D i) ω))) t))).eval ω.1 = D i)]
      apply Finset.sum_congr rfl; intro H _
      apply Finset.sum_congr rfl; intro rA _
      apply Finset.sum_congr rfl; intro rB _
      obtain ⟨hpub, _, hD, _, _⟩ := final_state P S c x i hC hc Q H rA rB
      have henc : enc P S (P.corrOn S (P.corr (coinsOf P S H rA rB)))
          (cut S (P.trans (x rB.1 i) (coinsOf P S H rA rB))) =
          pubJ P S x i H rA rB P.rounds ++ [Sum.inr zeroRM] := by
        rw [enc_cut]; rfl
      show (if g (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).1
          (L.learned H (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).1) =
          oB (irun (emb P S c x i Q) H rA rB (2 * P.rounds + 3)).2.2.1 then _ else _) = _
      rw [eval_bindC, henc, hpub]
      simp only [oB, hD, OComp.eval]
      rw [learned_eq_runT']
      have hH : (coinsOf P S H rA rB).1 = H := rfl
      rw [hH]
      congr 1
    have hcorr : 1 - ε ≤ prob (fun p : (Fin N → Bool) × P.Coins =>
        dec i (P.out (x p.1 i) p.2 c) = p.1 i) := by
      calc 1 - ε ≤ prob (fun p : (Fin N → Bool) × P.Coins =>
            P.out (x p.1 i) p.2 c = f (x p.1 i) c) := by
            rw [prob_prod]
            calc 1 - ε = avg (fun _ : Fin N → Bool => 1 - ε) := (avg_const _).symm
              _ ≤ _ := avg_mono _ _ (fun D => hcor (x D i) c)
        _ ≤ _ := prob_mono _ _ (fun p hp => by rw [hp]; exact hdec p.1 i)
    rw [hLHS, hRHS] at hmain
    linarith

end Key

end MPCROEavAux

open MPCRO
open PIRLB (OComp prob)

theorem solution : ∃ C : ℕ, ∀ {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}
    {In Out : Fin n → Type} (P : Protocol n X ℓ In Out) (f : (∀ a, In a) → ∀ a, Out a)
    (S : Finset (Fin n)) (c : Fin n), c ∉ S →
    ∀ (N : ℕ) (x : (Fin N → Bool) → Fin N → ∀ a, In a) (dec : Fin N → Out c → Bool),
    (∀ D i i', ∀ a ∈ S, x D i a = x D i' a) →
    (∀ D D' i, ∀ a ∉ S, x D i a = x D' i a) →
    (∀ D i i', ∀ a ∈ S, f (x D i) a = f (x D i') a) →
    (∀ D i, dec i (f (x D i) c) = D i) →
    ∀ (Q : ℕ) (ε δ : ℝ), P.QueryBound Q → P.Correct f ε →
    P.CutPrivateFor f S δ (C * (Q + 1) ^ 2) → ∀ i₀ : Fin N,
    ∃ E : Fin N → (Fin n → Option P.Corr) → Transcript n → OComp X (KAQROM.Bits ℓ) Bool,
      (∀ i r τ, (E i r τ).QueryBounded (C * (Q + 1) ^ 2)) ∧
      ∀ i, 1 - 2 * ε - 4 * δ - 1 / 100 ≤
        prob fun p : (Fin N → Bool) × P.Coins =>
          (E i (P.corrOn S (P.corr p.2)) (cut S (P.trans (x p.1 i₀) p.2))).eval p.2.1
            = p.1 i := by
  refine ⟨20000000000, ?_⟩
  intro n X _ _ ℓ In Out P f S c hc N x dec hS hC hfS hdec Q ε δ hQ hcor hpriv i₀
  classical
  have key := fun i => MPCROEavAux.key P f S c hc N x dec hC hdec Q ε hQ hcor i
  choose E hEq hEs using key
  refine ⟨E, hEq, fun i => ?_⟩
  have hε : 0 ≤ ε := by
    have h1 := hcor (x (fun _ => false) i₀) c
    have h2 := MPCROEavAux.prob_le_one (fun ω : P.Coins =>
      P.out (x (fun _ => false) i₀) ω c = f (x (fun _ => false) i₀) c)
    linarith
  have hδ : 0 ≤ δ := by
    have h := hpriv (x (fun _ => false) i₀) (x (fun _ => false) i₀) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => .ret true) (fun _ _ O => by simp [OComp.queries])
    rw [sub_self, abs_zero] at h
    linarith
  have hstep : ∀ D : Fin N → Bool,
      prob (fun ω : P.Coins => (E i (P.corrOn S (P.corr ω)) (cut S (P.trans (x D i) ω))).eval ω.1
        = D i) - 2 * δ ≤
      prob (fun ω : P.Coins => (E i (P.corrOn S (P.corr ω)) (cut S (P.trans (x D i₀) ω))).eval ω.1
        = D i) := by
    intro D
    have h := hpriv (x D i) (x D i₀) (fun a ha => hS D i i₀ a ha) (fun a ha => hfS D i i₀ a ha)
      (fun r τ => MPCROEavAux.bindC (E i r τ) (fun b => .ret (decide (b = D i))))
      (fun r τ O => by
        show ((MPCROEavAux.bindC (E i r τ) _).queries O).length ≤ _
        rw [MPCROEavAux.queries_bindC]
        simp only [OComp.queries, List.append_nil]
        exact hEq i r τ O)
    simp only [MPCROEavAux.eval_bindC, OComp.eval, decide_eq_true_eq] at h
    have := (abs_le.mp h).2
    linarith
  have h2 := hEs i
  rw [MPCROEavAux.prob_prod] at h2 ⊢
  calc 1 - 2 * ε - 4 * δ - 1 / 100
      ≤ MPCRO.avg (fun D : Fin N → Bool => prob (fun ω : P.Coins =>
          (E i (P.corrOn S (P.corr ω)) (cut S (P.trans (x D i) ω))).eval ω.1 = D i)) - 2 * δ := by
        linarith
    _ = MPCRO.avg (fun D : Fin N → Bool => prob (fun ω : P.Coins =>
          (E i (P.corrOn S (P.corr ω)) (cut S (P.trans (x D i) ω))).eval ω.1 = D i) - 2 * δ) :=
        (MPCROEavAux.avg_sub_const _ _).symm
    _ ≤ _ := MPCROEavAux.avg_mono _ _ hstep
