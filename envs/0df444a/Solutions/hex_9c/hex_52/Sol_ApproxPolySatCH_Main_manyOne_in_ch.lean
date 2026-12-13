-- Prove2me | solution 1 for ApproxPolySatCH.Main.manyOne_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T06:04:22.171355+00:00
-- url     : https://prove2.me/submissions/b7ee3f92-51f8-4751-a717-6f5a597a0c57

import Definitions.hex_ae.hex_0a.Def_ApproxPolySatCH_Main_ResultantLanguages

set_option autoImplicit false
open ApproxPolySatCH.Main
open NKtLB NKtLB.Machine

namespace SimQ

theorem getD_writeAt (l : List Sym) (h i : ℕ) (a : Sym) :
    (writeAt l h a).getD i Sym.blank = if i = h then a else l.getD i Sym.blank := by
  unfold writeAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.getElem?_append,
    List.getElem?_replicate]
  by_cases hi : i = h
  · subst hi
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
      rw [if_pos (by omega)]; rfl
  · simp [hi, Ne.symm hi]
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
      by_cases hh : i - l.length < h + 1 - l.length <;> simp [hh]

def strip (l : List Sym) : List Sym :=
  (l.reverse.dropWhile (fun a => decide (a = Sym.blank))).reverse

theorem strip_decomp (l : List Sym) : ∃ k, l = strip l ++ List.replicate k Sym.blank := by
  have h1 := List.takeWhile_append_dropWhile (p := fun a => decide (a = Sym.blank)) (l := l.reverse)
  have h2 : ∃ k, l.reverse.takeWhile (fun a => decide (a = Sym.blank)) =
      List.replicate k Sym.blank := by
    refine ⟨(l.reverse.takeWhile (fun a => decide (a = Sym.blank))).length, ?_⟩
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun b hb => ?_⟩
    have := List.mem_takeWhile_imp hb
    simpa using this
  obtain ⟨k, hk⟩ := h2
  refine ⟨k, ?_⟩
  unfold strip
  conv_lhs => rw [← List.reverse_reverse l, ← h1]
  rw [List.reverse_append, hk, List.reverse_replicate]

theorem takeWhile_bits (v : List Bool) (k : ℕ) :
    ((bitsSym v ++ List.replicate k Sym.blank).takeWhile
      (fun a => decide (a = Sym.zero ∨ a = Sym.one))).map (fun a => decide (a = Sym.one)) = v := by
  induction v with
  | nil => cases k <;> simp [bitsSym, List.takeWhile_cons]
  | cons b v ih =>
    cases b <;> simp [bitsSym, Sym.ofBool, List.takeWhile_cons] at ih ⊢ <;> exact ih

theorem takeWhile_E (p : Sym → Bool) (hp : p Sym.blank = false) :
    ∀ (l l' : List Sym), (∀ i, l.getD i Sym.blank = l'.getD i Sym.blank) →
      l.takeWhile p = l'.takeWhile p := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons b t =>
      have := h 0
      simp at this
      simp [List.takeWhile_cons, ← this, hp]
  | cons a t ih =>
    intro l' h
    cases l' with
    | nil =>
      have := h 0
      simp at this
      simp [List.takeWhile_cons, this, hp]
    | cons b t' =>
      have h0 := h 0
      simp at h0
      subst h0
      have : ∀ i, t.getD i Sym.blank = t'.getD i Sym.blank := fun i => by
        simpa using h (i+1)
      simp [List.takeWhile_cons, ih t' this]

theorem dropWhile_rep (a : Sym) (ha : a ≠ Sym.blank) (m : ℕ) :
    (List.replicate m Sym.blank ++ [a]).dropWhile (fun a => decide (a = Sym.blank)) = [a] := by
  induction m with
  | zero => simp [ha]
  | succ m ih => simpa [List.replicate_succ, List.dropWhile_cons] using ih

theorem strip_cons_blank (a : Sym) (ha : a ≠ Sym.blank) (m : ℕ) :
    strip (a :: List.replicate m Sym.blank) = [a] := by
  unfold strip
  rw [List.reverse_cons, List.reverse_replicate, dropWhile_rep a ha]
  rfl

def sig (w : ℕ) (j : Fin (w+2)) : Fin (w+1+2) :=
  if h : j.val < w then ⟨j.val, by omega⟩ else if j.val = w then ⟨w+2, by omega⟩ else ⟨w, by omega⟩

def tau (w : ℕ) (i : Fin (w+1+2)) : Option (Fin (w+2)) :=
  if h : i.val < w then some ⟨i.val, by omega⟩ else if i.val = w then some ⟨w+1, by omega⟩
  else if i.val = w+2 then some ⟨w, by omega⟩ else none

theorem tau_sig (w : ℕ) (j : Fin (w+2)) : tau w (sig w j) = some j := by
  unfold sig tau
  rcases j with ⟨j, hj⟩
  by_cases h1 : j < w
  · simp [h1]
  · by_cases h2 : j = w
    · subst h2; simp
    · have : j = w + 1 := by omega
      subst this; simp

def simδ (M : Machine) (s : Fin (M.nStates+4)) (ro : Fin 4 → Sym)
    (rw : Fin (M.works+1+2) → Sym) :
    Fin (M.nStates+4) × (Fin 4 → Move) × (Fin (M.works+1+2) → Sym × Move) :=
  if h : s.val < M.nStates then
    if s.val = M.halt.val then
      (⟨M.nStates, by omega⟩, fun _ => Move.stay, fun i => (rw i, Move.stay))
    else if s.val = M.query.val then
      (Fin.castLE (Nat.le_add_right _ 4) M.qno, fun _ => Move.stay, fun i => (rw i, Move.stay))
    else
      let r := M.δ ⟨s.val, h⟩ ro (fun j => rw (sig M.works j))
      (Fin.castLE (Nat.le_add_right _ 4) r.1, r.2.1, fun i =>
        match tau M.works i with
        | some j => r.2.2 j
        | none => (Sym.blank, Move.stay))
  else if s.val = M.nStates + 1 then
    (⟨M.nStates + 3, by omega⟩, fun _ => Move.stay,
      fun i => if i.val = M.works + 1 then (Sym.one, Move.stay) else (rw i, Move.stay))
  else if s.val = M.nStates + 2 then
    (⟨M.nStates + 3, by omega⟩, fun _ => Move.stay,
      fun i => if i.val = M.works + 1 then (Sym.zero, Move.stay) else (rw i, Move.stay))
  else (s, fun _ => Move.stay, fun i => (rw i, Move.stay))

abbrev sim (M : Machine) : Machine where
  nStates := M.nStates + 4
  start := ⟨M.start.val, by have := M.start.isLt; omega⟩
  halt := ⟨M.nStates + 3, by omega⟩
  query := ⟨M.nStates, by omega⟩
  qyes := ⟨M.nStates + 1, by omega⟩
  qno := ⟨M.nStates + 2, by omega⟩
  works := M.works + 1
  δ := fun s ro rw => simδ M s ro rw

def outN (M : Machine) : Fin (M.works+1+2) := ⟨M.works+1, by omega⟩

def R (M : Machine) (c1 : Cfg M) (cN : Cfg (sim M)) : Prop :=
  cN.state.val = c1.state.val ∧ cN.roHead = c1.roHead ∧
  (∀ j, cN.rwHead (sig M.works j) = c1.rwHead j ∧
     ∀ i, (cN.rwTape (sig M.works j)).getD i Sym.blank = (c1.rwTape j).getD i Sym.blank) ∧
  cN.rwHead (outN M) = 0 ∧
  ∀ i, (cN.rwTape (outN M)).getD i Sym.blank = Sym.blank

theorem simδ_halt (M : Machine) (s : Fin (sim M).nStates) (ro rw) (h : s.val = M.halt.val) :
    (sim M).δ s ro rw = (⟨M.nStates, by show _ < M.nStates + 4; omega⟩, fun _ => Move.stay, fun i => (rw i, Move.stay)) := by
  have := M.halt.isLt
  show simδ M s ro rw = _
  unfold simδ
  rw [dif_pos (by omega), if_pos h]
  try rfl

theorem simδ_query (M : Machine) (s : Fin (sim M).nStates) (ro rw) (h : s.val = M.query.val)
    (hh : s.val ≠ M.halt.val) :
    (sim M).δ s ro rw = (Fin.castLE (Nat.le_add_right _ 4) M.qno, fun _ => Move.stay,
      fun i => (rw i, Move.stay)) := by
  have := M.query.isLt
  show simδ M s ro rw = _
  unfold simδ
  rw [dif_pos (by omega), if_neg hh, if_pos h]
  try rfl

theorem simδ_gen (M : Machine) (s : Fin (sim M).nStates) (ro rw) (h : s.val < M.nStates)
    (hh : s.val ≠ M.halt.val) (hq : s.val ≠ M.query.val) :
    (sim M).δ s ro rw =
      (Fin.castLE (Nat.le_add_right _ 4) (M.δ ⟨s.val, h⟩ ro (fun j => rw (sig M.works j))).1,
       (M.δ ⟨s.val, h⟩ ro (fun j => rw (sig M.works j))).2.1, fun i =>
        match tau M.works i with
        | some j => (M.δ ⟨s.val, h⟩ ro (fun j => rw (sig M.works j))).2.2 j
        | none => (Sym.blank, Move.stay)) := by
  show simδ M s ro rw = _
  unfold simδ
  rw [dif_pos h, if_neg hh, if_neg hq]
  try rfl

theorem tau_out (M : Machine) : tau M.works (outN M) = none := by simp [tau, outN]

theorem step_sim (M : Machine) (A : Set (List Bool)) (inp : Inputs) (c1 : Cfg M)
    (cN : Cfg (sim M)) (hR : R M c1 cN) (hne : c1.state ≠ M.halt) :
    R M (M.step ∅ inp c1) ((sim M).step A inp cN) := by
  obtain ⟨hst, hro, htp, hoh, hot⟩ := hR
  have hlt := c1.state.isLt
  have hs1 : cN.state ≠ (sim M).halt := by
    intro h; have := congrArg Fin.val h; simp [sim] at this; omega
  have hs2 : cN.state ≠ (sim M).query := by
    intro h; have := congrArg Fin.val h; simp [sim] at this; omega
  have hh : cN.state.val ≠ M.halt.val := by
    intro h; apply hne; apply Fin.ext; omega
  have hlt' : cN.state.val < M.nStates := by omega
  by_cases hq : c1.state = M.query
  · have hq' : cN.state.val = M.query.val := by rw [hst, hq]
    unfold Machine.step
    rw [if_neg hs1, if_neg hs2, if_neg hne, if_pos hq]
    rw [simδ_query M cN.state _ _ hq' hh]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Set.mem_empty_iff_false]
    · funext i; simp [hro, moveHead]
    · intro j
      obtain ⟨hj1, hj2⟩ := htp j
      refine ⟨by simpa [moveHead] using hj1, fun i => ?_⟩
      simp only [getD_writeAt]
      split_ifs with h
      · rw [h, hj2]
      · exact hj2 i
    · simpa [moveHead] using hoh
    · intro i
      simp only [getD_writeAt]
      split_ifs with h
      · exact hot _
      · exact hot i
  · have hq' : cN.state.val ≠ M.query.val := by
      intro h; apply hq; apply Fin.ext; omega
    unfold Machine.step
    rw [if_neg hs1, if_neg hs2, if_neg hne, if_neg hq]
    rw [simδ_gen M cN.state _ _ hlt' hh hq']
    have e : M.δ ⟨cN.state.val, hlt'⟩ (fun i => readRO (inp.get i) (cN.roHead i))
        (fun j => (cN.rwTape (sig M.works j)).getD (cN.rwHead (sig M.works j)) Sym.blank) =
        M.δ c1.state (fun i => readRO (inp.get i) (c1.roHead i))
          (fun j => (c1.rwTape j).getD (c1.rwHead j) Sym.blank) := by
      have h1 : (⟨cN.state.val, hlt'⟩ : Fin M.nStates) = c1.state := Fin.ext hst
      rw [h1, hro]
      congr 1
      funext j
      rw [(htp j).1, (htp j).2]
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · funext i; simp [hro]
    · intro j
      obtain ⟨hj1, hj2⟩ := htp j
      refine ⟨?_, fun i => ?_⟩
      · simp only [tau_sig, hj1]
      · simp only [getD_writeAt, tau_sig, hj1]
        split_ifs with h
        · rfl
        · exact hj2 i
    · simp [tau_out, moveHead, hoh]
    · intro i
      simp only [getD_writeAt, tau_out]
      split_ifs with h
      · rfl
      · exact hot i

theorem simδ_yes (M : Machine) (s : Fin (sim M).nStates) (ro rw) (h : s.val = M.nStates + 1) :
    (sim M).δ s ro rw = (⟨M.nStates + 3, by show _ < M.nStates + 4; omega⟩, fun _ => Move.stay,
      fun i => if i.val = M.works + 1 then (Sym.one, Move.stay) else (rw i, Move.stay)) := by
  show simδ M s ro rw = _
  have h1 : ¬ s.val < M.nStates := by omega
  unfold simδ
  rw [dif_neg h1, if_pos h]

theorem simδ_no (M : Machine) (s : Fin (sim M).nStates) (ro rw) (h : s.val = M.nStates + 2) :
    (sim M).δ s ro rw = (⟨M.nStates + 3, by show _ < M.nStates + 4; omega⟩, fun _ => Move.stay,
      fun i => if i.val = M.works + 1 then (Sym.zero, Move.stay) else (rw i, Move.stay)) := by
  show simδ M s ro rw = _
  have h1 : ¬ s.val < M.nStates := by omega
  have h2 : ¬ s.val = M.nStates + 1 := by omega
  unfold simδ
  rw [dif_neg h1, if_neg h2, if_pos h]

theorem writeAt0 (l : List Sym) (h : ∀ i, l.getD i Sym.blank = Sym.blank) (a : Sym) :
    ∃ m, writeAt l 0 a = a :: List.replicate m Sym.blank := by
  cases l with
  | nil => exact ⟨0, by simp [writeAt]⟩
  | cons b t =>
    refine ⟨t.length, ?_⟩
    have ht : t = List.replicate t.length Sym.blank := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := h (i+1)
      simpa [List.getD_eq_getElem?_getD, hi] using this
    simp only [writeAt, List.length_cons, Nat.add_sub_cancel_left]
    simp
    exact ht

theorem step_ext_halt (M : Machine) (A : Set (List Bool)) (inp : Inputs) (cN : Cfg (sim M))
    (h : cN.state.val = M.halt.val) :
    (((sim M).step A inp cN).state.val = M.nStates) ∧
    (∀ i k, (((sim M).step A inp cN).rwTape i).getD k Sym.blank = (cN.rwTape i).getD k Sym.blank) ∧
    (∀ i, ((sim M).step A inp cN).rwHead i = cN.rwHead i) := by
  have hlt := M.halt.isLt
  have hs1 : cN.state ≠ (sim M).halt := by
    intro h'; have := congrArg Fin.val h'; simp [sim] at this; omega
  have hs2 : cN.state ≠ (sim M).query := by
    intro h'; have := congrArg Fin.val h'; simp [sim] at this; omega
  unfold Machine.step
  rw [if_neg hs1, if_neg hs2]
  rw [simδ_halt M cN.state _ _ h]
  refine ⟨rfl, fun i k => ?_, fun i => ?_⟩
  · simp only [getD_writeAt]
    split_ifs with hk
    · rw [hk]
    · rfl
  · simp [moveHead]

theorem last_step (M : Machine) (A : Set (List Bool)) (inp : Inputs) (c2 : Cfg (sim M))
    (a : Sym) (ha : a ≠ Sym.blank) (hd : (sim M).δ c2.state
      (fun i => readRO (inp.get i) (c2.roHead i))
      (fun j => (c2.rwTape j).getD (c2.rwHead j) Sym.blank) =
      (⟨M.nStates + 3, by show _ < M.nStates + 4; omega⟩, fun _ => Move.stay,
      fun i => if i.val = M.works + 1 then (a, Move.stay)
        else ((c2.rwTape i).getD (c2.rwHead i) Sym.blank, Move.stay)))
    (hv : c2.state.val = M.nStates + 1 ∨ c2.state.val = M.nStates + 2)
    (hoh : c2.rwHead (outN M) = 0) (hot : ∀ i, (c2.rwTape (outN M)).getD i Sym.blank = Sym.blank) :
    ((sim M).step A inp c2).state = (sim M).halt ∧
    ((sim M).step A inp c2).output = [a] := by
  have hs1 : c2.state ≠ (sim M).halt := by
    intro h'; have := congrArg Fin.val h'; simp [sim] at this; omega
  have hs2 : c2.state ≠ (sim M).query := by
    intro h'; have := congrArg Fin.val h'; simp [sim] at this; omega
  have hout : (sim M).outIdx = outN M := Fin.ext rfl
  unfold Machine.step
  rw [if_neg hs1, if_neg hs2]
  rw [hd]
  refine ⟨Fin.ext rfl, ?_⟩
  unfold Cfg.output
  rw [hout]
  have hv1 : (outN M).val = M.works + 1 := rfl
  obtain ⟨m, hm⟩ := writeAt0 (c2.rwTape (outN M)) hot a
  have h2 := strip_cons_blank a ha m
  rw [← hm] at h2
  simp only [if_pos hv1, hoh]
  exact h2

open Classical in
theorem finish (M : Machine) (A : Set (List Bool)) (inp : Inputs) (v : List Bool)
    (c1 : Cfg M) (cN : Cfg (sim M)) (hR : R M c1 cN) (hst : c1.state = M.halt)
    (hv : c1.output = bitsSym v) :
    ((sim M).step A inp ((sim M).step A inp ((sim M).step A inp cN))).state = (sim M).halt ∧
    ((sim M).step A inp ((sim M).step A inp ((sim M).step A inp cN))).output =
      bitsSym [decide (v ∈ A)] := by
  obtain ⟨hs, hro, htp, hoh, hot⟩ := hR
  have hn := M.halt.isLt
  obtain ⟨e1, e2, e3⟩ := step_ext_halt M A inp cN (by rw [hs, hst])
  set c1' := (sim M).step A inp cN with hc1'
  -- the query string
  have hqs : c1'.queryString = v := by
    unfold Cfg.queryString
    have hq : (sim M).qIdx = sig M.works M.outIdx := by
      apply Fin.ext; simp [Machine.qIdx, Machine.outIdx, sig]
    rw [hq]
    obtain ⟨k, hk⟩ := strip_decomp (c1.rwTape M.outIdx)
    have hv' : strip (c1.rwTape M.outIdx) = bitsSym v := hv
    rw [hv'] at hk
    have hE : ∀ i, (c1'.rwTape (sig M.works M.outIdx)).getD i Sym.blank =
        (bitsSym v ++ List.replicate k Sym.blank).getD i Sym.blank := by
      intro i
      rw [e2, (htp M.outIdx).2 i, ← hk]
    rw [takeWhile_E _ (by simp) _ _ hE]
    exact takeWhile_bits v k
  have hc1s : c1'.state.val = M.nStates := e1
  have hs1 : c1'.state = (sim M).query := Fin.ext hc1s
  set c2 := (sim M).step A inp c1' with hc2
  have hc2' : c2 = { c1' with state := if c1'.queryString ∈ A then (sim M).qyes else (sim M).qno } := by
    rw [hc2]; unfold Machine.step
    have : c1'.state ≠ (sim M).halt := by rw [hs1]; intro h'; have := congrArg Fin.val h'; simp [sim] at this
    rw [if_neg this, if_pos hs1]
  have hoh2 : c2.rwHead (outN M) = 0 := by
    rw [hc2']; exact (e3 _).trans hoh
  have hot2 : ∀ i, (c2.rwTape (outN M)).getD i Sym.blank = Sym.blank := fun i => by
    rw [hc2']; show (c1'.rwTape (outN M)).getD i Sym.blank = Sym.blank
    rw [e2]; exact hot i
  by_cases hm : v ∈ A
  · have hstate : c2.state = (sim M).qyes := by rw [hc2', hqs]; simp [hm]
    have hval : c2.state.val = M.nStates + 1 := by rw [hstate]
    have := last_step M A inp c2 Sym.one (by simp) (simδ_yes M c2.state _ _ hval)
      (Or.inl hval) hoh2 hot2
    refine ⟨this.1, ?_⟩
    rw [this.2]; try simp [bitsSym, Sym.ofBool, hm]
  · have hstate : c2.state = (sim M).qno := by rw [hc2', hqs]; simp [hm]
    have hval : c2.state.val = M.nStates + 2 := by rw [hstate]
    have := last_step M A inp c2 Sym.zero (by simp) (simδ_no M c2.state _ _ hval)
      (Or.inr hval) hoh2 hot2
    refine ⟨this.1, ?_⟩
    rw [this.2]; try simp [bitsSym, Sym.ofBool, hm]

theorem run_succ (M : Machine) (O : Set (List Bool)) (inp : Inputs) (t : ℕ) :
    M.run O inp (t+1) = M.step O inp (M.run O inp t) := by
  simp [Machine.run, Function.iterate_succ_apply']

theorem run_halt (M : Machine) (O : Set (List Bool)) (inp : Inputs) (t : ℕ)
    (h : (M.run O inp t).state = M.halt) (s : ℕ) : M.run O inp (t + s) = M.run O inp t := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc, run_succ, ih]
    unfold Machine.step
    rw [if_pos h]

theorem R_init (M : Machine) : R M M.init (sim M).init := by
  refine ⟨rfl, rfl, fun j => ⟨rfl, fun i => rfl⟩, rfl, fun i => rfl⟩

theorem sim_run (M : Machine) (A : Set (List Bool)) (inp : Inputs) (t : ℕ)
    (hlt : ∀ s < t, (M.run ∅ inp s).state ≠ M.halt) :
    R M (M.run ∅ inp t) ((sim M).run A inp t) := by
  induction t with
  | zero => exact R_init M
  | succ t ih =>
    rw [run_succ, run_succ]
    exact step_sim M A inp _ _ (ih fun s hs => hlt s (by omega)) (hlt t (by omega))

open Classical in
theorem key (M : Machine) (A : Set (List Bool)) (u v : List Bool) (T T' : ℕ)
    (h : M.Computes T u v) (hT : T + 3 ≤ T') :
    (sim M).HaltsWith A ⟨u, [], [], []⟩ T' (bitsSym [decide (v ∈ A)]) := by
  set inp : Inputs := ⟨u, [], [], []⟩ with hinp
  have hh : M.HaltsWith ∅ inp T (bitsSym v) := h
  have hex : ∃ t, (M.run ∅ inp t).state = M.halt := ⟨T, hh.1⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ T := Nat.find_min' hex hh.1
  have hmin : ∀ s < Nat.find hex, (M.run ∅ inp s).state ≠ M.halt :=
    fun s hs => Nat.find_min hex hs
  have hR := sim_run M A inp (Nat.find hex) hmin
  have hout : (M.run ∅ inp (Nat.find hex)).output = bitsSym v := by
    have := run_halt M ∅ inp _ hspec (T - Nat.find hex)
    rw [show Nat.find hex + (T - Nat.find hex) = T by omega] at this
    rw [← this]; exact hh.2
  obtain ⟨f1, f2⟩ := finish M A inp v _ _ hR hspec hout
  have e3 : (sim M).run A inp (Nat.find hex + 3) =
      (sim M).step A inp ((sim M).step A inp ((sim M).step A inp ((sim M).run A inp (Nat.find hex)))) := by
    rw [run_succ, run_succ, run_succ]
  have hst : ((sim M).run A inp (Nat.find hex + 3)).state = (sim M).halt := by rw [e3]; exact f1
  have := run_halt (sim M) A inp _ hst (T' - (Nat.find hex + 3))
  rw [show Nat.find hex + 3 + (T' - (Nat.find hex + 3)) = T' by omega] at this
  refine ⟨by rw [this]; exact hst, ?_⟩
  rw [this, e3]; exact f2

end SimQ

theorem solution {L A : Language} (hred : ManyOneReduction L A)
    (hA : InCH A) : InCH L := by
  classical
  obtain ⟨f, ⟨M, c, d, hM⟩, hf⟩ := hred
  obtain ⟨j, hj⟩ := hA
  refine ⟨j + 1, A, hj, SimQ.sim M, c + 3, d, 0, 0, ?_, ?_⟩
  · have hOut : ∀ x : Word, Outputs (SimQ.sim M) A x [] (clock (c + 3) d x.length)
        (decide (f x ∈ A)) := by
      intro x
      have hc : clock c d x.length + 3 ≤ clock (c + 3) d x.length := by
        unfold clock
        have : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
        nlinarith
      exact SimQ.key M A x (f x) _ _ (hM x) hc
    intro x r
    have hr : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; simp [clock])
    rw [hr]
    exact ⟨_, hOut x⟩
  · have hOut : ∀ x : Word, Outputs (SimQ.sim M) A x [] (clock (c + 3) d x.length)
        (decide (f x ∈ A)) := by
      intro x
      have hc : clock c d x.length + 3 ≤ clock (c + 3) d x.length := by
        unfold clock
        have : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
        nlinarith
      exact SimQ.key M A x (f x) _ _ (hM x) hc
    intro x
    have hP : Outputs (SimQ.sim M) A x [] (clock (c + 3) d x.length) true ↔ f x ∈ A := by
      constructor
      · intro h1
        by_contra hn
        have h2 := hOut x
        have h3 : decide (f x ∈ A) = false := by simp [hn]
        rw [h3] at h2
        have := h1.2.symm.trans h2.2
        simp [bitsSym, Sym.ofBool] at this
      · intro h1
        have h2 := hOut x
        rwa [show decide (f x ∈ A) = true by simp [h1]] at h2
    have hr : ∀ r : Fin (clock 0 0 x.length) → Bool, List.ofFn r = [] := fun r =>
      List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; simp [clock])
    unfold acceptingSeeds
    simp only [hr]
    rw [hf x]
    by_cases hx : f x ∈ A
    · have := hP.2 hx
      simp [this, hx]
    · have : ¬ Outputs (SimQ.sim M) A x [] (clock (c + 3) d x.length) true := fun h => hx (hP.1 h)
      simp [this, hx]
