-- Prove2me | solution 1 for StretchDepth.no_repeat_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:51:09.859824+00:00
-- url     : https://prove2.me/submissions/34186f46-a649-4897-a90e-0a670d506afa

import Mathlib
import Definitions.hex_3b.hex_e8.Def_StretchDepth_IsConstruction

set_option autoImplicit false

namespace SDN
open StretchDepth

variable {n N M : ℕ}

/-- look up `w` in the batch `new` with answers `ans` -/
def look (new : List (Bits n)) (ans : Fin new.length → Bits N) (w : Bits n) : Option (Bits N) :=
  if h : w ∈ new then some (ans ⟨new.idxOf w, List.idxOf_lt_length_of_mem h⟩) else none

def upd (mem : Bits n → Option (Bits N)) (new : List (Bits n)) (ans : Fin new.length → Bits N) :
    Bits n → Option (Bits N) :=
  fun w => match mem w with
    | some a => some a
    | none => look new ans w

def newOf (mem : Bits n → Option (Bits N)) (ws : List (Bits n)) : List (Bits n) :=
  (ws.filter (fun w => (mem w).isNone)).dedup

def trans : (Bits n → Option (Bits N)) → RoundTree n N M → RoundTree n N M
  | _, .output y => .output y
  | mem, .round ws k =>
    .round (newOf mem ws) (fun ans =>
      trans (upd mem (newOf mem ws) ans)
        (k (fun i => ((upd mem (newOf mem ws) ans) (ws.get i)).getD (fun _ => false))))

def Cons (G : Bits n → Bits N) (mem : Bits n → Option (Bits N)) : Prop :=
  ∀ w a, mem w = some a → a = G w

theorem look_G (G : Bits n → Bits N) (new : List (Bits n)) (w : Bits n) :
    look new (fun i => G (new.get i)) w = if w ∈ new then some (G w) else none := by
  unfold look
  by_cases h : w ∈ new
  · rw [dif_pos h, if_pos h]
    show some (G (new.get _)) = some (G w)
    rw [List.idxOf_get (a := w) (l := new)]
  · rw [dif_neg h, if_neg h]

theorem cons_upd (G : Bits n → Bits N) (mem : Bits n → Option (Bits N)) (hc : Cons G mem)
    (new : List (Bits n)) : Cons G (upd mem new (fun i => G (new.get i))) := by
  intro w a h
  unfold upd at h
  cases hm : mem w with
  | some b => rw [hm] at h; exact (Option.some.inj h).symm.trans (hc w b hm)
  | none =>
    rw [hm] at h
    simp only [look_G] at h
    split_ifs at h with h1
    cases h; rfl

theorem upd_ws (G : Bits n → Bits N) (mem : Bits n → Option (Bits N)) (hc : Cons G mem)
    (ws : List (Bits n)) (w : Bits n) (hw : w ∈ ws) :
    upd mem (newOf mem ws) (fun i => G ((newOf mem ws).get i)) w = some (G w) := by
  unfold upd
  cases hm : mem w with
  | some b => rw [hc w b hm]
  | none =>
    simp only
    rw [look_G, if_pos]
    unfold newOf
    rw [List.mem_dedup, List.mem_filter]
    exact ⟨hw, by simp [hm]⟩

theorem upd_some (mem : Bits n → Option (Bits N)) (new : List (Bits n))
    (ans : Fin new.length → Bits N) (w : Bits n) (hw : w ∈ new) :
    upd mem new ans w ≠ none := by
  unfold upd
  cases mem w with
  | some b => simp
  | none => simp [look, hw]

theorem upd_none (mem : Bits n → Option (Bits N)) (new : List (Bits n))
    (ans : Fin new.length → Bits N) (w : Bits n) (h : upd mem new ans w = none) :
    mem w = none := by
  unfold upd at h
  cases hm : mem w with
  | some b => rw [hm] at h; cases h
  | none => rfl

/-- the key step: in a real run, the continuation receives the true answers -/
theorem step_ans (G : Bits n → Bits N) (mem : Bits n → Option (Bits N)) (hc : Cons G mem)
    (ws : List (Bits n)) :
    (fun i : Fin ws.length => ((upd mem (newOf mem ws) (fun j => G ((newOf mem ws).get j)))
      (ws.get i)).getD (fun _ => false)) = fun i => G (ws.get i) := by
  funext i
  rw [upd_ws G mem hc ws _ (List.get_mem _ _)]
  rfl

theorem run_trans (G : Bits n → Bits N) (t : RoundTree n N M) :
    ∀ mem, Cons G mem → run G (trans mem t) = run G t := by
  induction t with
  | output y => intro mem _; rfl
  | round ws k ih =>
    intro mem hc
    simp only [trans, run]
    rw [step_ans G mem hc ws]
    exact ih _ _ (cons_upd G mem hc _)

theorem queries_trans (G : Bits n → Bits N) (t : RoundTree n N M) :
    ∀ mem, Cons G mem →
      (queriesOf G (trans mem t)).flatten.Nodup ∧
      ∀ w ∈ (queriesOf G (trans mem t)).flatten, mem w = none := by
  induction t with
  | output y => intro mem _; simp [trans, queriesOf]
  | round ws k ih =>
    intro mem hc
    simp only [trans, queriesOf]
    rw [step_ans G mem hc ws]
    obtain ⟨h1, h2⟩ := ih (fun i => G (ws.get i)) _ (cons_upd G mem hc (newOf mem ws))
    simp only [List.flatten_cons]
    have hnew : ∀ w ∈ newOf mem ws, mem w = none := by
      intro w hw
      unfold newOf at hw
      rw [List.mem_dedup, List.mem_filter] at hw
      simpa using hw.2
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_dedup _, h1, ?_⟩
      intro a ha b hb hab
      subst hab
      exact upd_some mem _ _ a ha (h2 a hb)
    · intro w hw
      rw [List.mem_append] at hw
      rcases hw with hw | hw
      · exact hnew w hw
      · exact upd_none mem _ _ w (h2 w hw)

theorem counts_trans (G : Bits n → Bits N) (t : RoundTree n N M) :
    ∀ mem, Cons G mem →
      numQueries G (trans mem t) ≤ numQueries G t ∧ numRounds G (trans mem t) = numRounds G t := by
  induction t with
  | output y => intro mem _; simp [trans, numQueries, numRounds, queriesOf]
  | round ws k ih =>
    intro mem hc
    unfold numQueries numRounds at *
    simp only [trans, queriesOf]
    rw [step_ans G mem hc ws]
    obtain ⟨h1, h2⟩ := ih (fun i => G (ws.get i)) _ (cons_upd G mem hc (newOf mem ws))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    refine ⟨?_, by omega⟩
    have hl : (newOf mem ws).length ≤ ws.length := by
      unfold newOf
      exact ((List.dedup_sublist _).trans List.filter_sublist).length_le
    omega

end SDN

open StretchDepth in
theorem solution {n N m M : ℕ} (H : Bits m → RoundTree n N M) (q d : ℕ)
    (hH : IsConstruction H q d) :
    ∃ H' : Bits m → RoundTree n N M, IsConstruction H' q d ∧ NoRepeat H' ∧
      ∀ (G : Bits n → Bits N) (x : Bits m), run G (H' x) = run G (H x) := by
  have hc0 : ∀ G : Bits n → Bits N, SDN.Cons G (fun _ => none) := by
    intro G w a h; cases h
  refine ⟨fun x => SDN.trans (fun _ => none) (H x), ?_, ?_, ?_⟩
  · intro G x
    obtain ⟨h1, h2⟩ := SDN.counts_trans G (H x) _ (hc0 G)
    obtain ⟨h3, h4⟩ := hH G x
    exact ⟨h1.trans h3, h2 ▸ h4⟩
  · intro G x
    exact (SDN.queries_trans G (H x) _ (hc0 G)).1
  · intro G x
    exact SDN.run_trans G (H x) _ (hc0 G)
