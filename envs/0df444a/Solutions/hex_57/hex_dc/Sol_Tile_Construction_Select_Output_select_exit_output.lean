-- Prove2me | solution 1 for Tile.Construction.Select.Output.select_exit_output
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:51:48.461857+00:00
-- url     : https://prove2.me/submissions/0480d3d0-6b58-4c32-868e-23e4b06f8533

import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- Overwriting entries preserves the number of option rows. -/
theorem setRows_length (t : List (List (Bool × Nat)))
    (rows : List (Nat × List (Bool × Nat))) :
    (setRows t rows).length = t.length := by
  induction rows generalizing t with
  | nil => rfl
  | cons row rows ih =>
      change (setRows (t.set row.1 row.2) rows).length = t.length
      rw [ih, List.length_set]

/-- The side-digit changes preserve the number of rows for every base table. -/
theorem optTable_length (base : List (List (Bool × Nat))) (d : Nat) :
    (optTable base d).length = base.length := by
  simp only [optTable, setRows_length]

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

theorem scanO_append (q : σ) (l1 l2 : List Sym) :
    scanO f q (l1 ++ l2) =
      (scanO f q l1).bind fun a => (scanO f a.2 l2).map fun b => (a.1 ++ b.1, b.2) := by
  induction l1 generalizing q with
  | nil =>
      simp only [List.nil_append, scanO, Option.bind_some, List.nil_append]
      cases scanO f q l2 <;> rfl
  | cons s l ih =>
      simp only [List.cons_append, scanO]
      cases f q s with
      | none => rfl
      | some r =>
          simp only [Option.bind_some, ih]
          cases scanO f r.2 l with
          | none => rfl
          | some t =>
              simp only [Option.map_some, Option.bind_some]
              cases scanO f t.2 l2 <;> rfl

theorem scanO_id {q : σ} {l : List Sym} (h : ∀ s ∈ l, f q s = some (s, q)) :
    scanO f q l = some (l, q) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      simp only [scanO, h s (by simp), Option.bind_some, ih fun x hx => h x (by simp [hx]),
        Option.map_some]

theorem scanO_some_some {q q1 q2 : σ} {l1 l2 o1 o2 : List Sym}
    (h1 : scanO f q l1 = some (o1, q1)) (h2 : scanO f q1 l2 = some (o2, q2)) :
    scanO f q (l1 ++ l2) = some (o1 ++ o2, q2) := by
  rw [scanO_append, h1]
  simp [h2]

theorem scanO_some_map {α : Type} {q q1 : σ} {l1 l2 o1 : List Sym} {X : Option α}
    {o2 : α → List Sym} {g : α → σ}
    (h1 : scanO f q l1 = some (o1, q1)) (h2 : scanO f q1 l2 = X.map fun r => (o2 r, g r)) :
    scanO f q (l1 ++ l2) = X.map fun r => (o1 ++ o2 r, g r) := by
  rw [scanO_append, h1]
  cases X <;> simp_all

theorem scanO_map_some {α : Type} {q : σ} {l1 l2 : List Sym} {X : Option α}
    {o1 o2 : α → List Sym} {g g2 : α → σ}
    (h1 : scanO f q l1 = X.map fun r => (o1 r, g r))
    (h2 : ∀ r, scanO f (g r) l2 = some (o2 r, g2 r)) :
    scanO f q (l1 ++ l2) = X.map fun r => (o1 r ++ o2 r, g2 r) := by
  rw [scanO_append, h1]
  cases X <;> simp_all

theorem scanO_cons_some {q q1 q2 : σ} {s s' : Sym} {l o : List Sym}
    (h1 : f q s = some (s', q1)) (h2 : scanO f q1 l = some (o, q2)) :
    scanO f q (s :: l) = some (s' :: o, q2) := by
  simp [scanO, h1, h2]

theorem scanO_cons_map {α : Type} {q q1 : σ} {s s' : Sym} {l : List Sym} {X : Option α}
    {o : α → List Sym} {g : α → σ}
    (h1 : f q s = some (s', q1)) (h2 : scanO f q1 l = X.map fun r => (o r, g r)) :
    scanO f q (s :: l) = X.map fun r => (s' :: o r, g r) := by
  simp only [scanO, h1, Option.bind_some, h2]
  cases X <;> rfl

end ScanO

theorem selOutMarks_some (lv : ℕ × Fin 4) (j n : ℕ) :
    selOutMarks lv (some j) = stage lv j n 0 := by
  simp [selOutMarks, stage, cursorMarks]

theorem selMark_spec {tk : Option ℕ} {i : ℕ} {m : Mark} {a : Act} {tk' : Option ℕ} {tb : Bool}
    (h : selMark tk i m a = some (tk', tb)) :
    (tb = true → tk' = some i) ∧ (tb = false → tk' = tk) := by
  cases tk <;> cases m <;> cases a <;> simp [selMark] at h <;> simp [← h.1, ← h.2]

theorem selRun_some_taken (acts : ℕ → Act) (x : ℕ) : ∀ (i : ℕ) (ms : List Mark) (r : Option ℕ),
    selRun acts i (some x) ms = some r → r = some x
  | _, [], r, h => by simpa [selRun] using h.symm
  | i, m :: ms, r, h => by
      cases ha : acts i <;> simp [selRun, selMark, ha] at h
      exact selRun_some_taken acts x (i + 1) ms r h

theorem selRun_range (acts : ℕ → Act) : ∀ (i : ℕ) (tk : Option ℕ) (ms : List Mark) (r : Option ℕ),
    selRun acts i tk ms = some r → r = tk ∨ ∃ y, r = some y ∧ i ≤ y
  | _, tk, [], r, h => by simp [selRun] at h; exact Or.inl h.symm
  | i, tk, m :: ms, r, h => by
      simp only [selRun] at h
      cases hs : selMark tk i m (acts i) with
      | none => simp [hs] at h
      | some v =>
          obtain ⟨tk', tb⟩ := v
          simp only [hs, Option.bind_some] at h
          have hsp := selMark_spec hs
          rcases selRun_range acts (i + 1) tk' ms r h with h1 | ⟨y, hy, hy'⟩
          · cases tb
            · exact Or.inl (h1.trans (hsp.2 rfl))
            · exact Or.inr ⟨i, h1.trans (hsp.1 rfl), le_rfl⟩
          · exact Or.inr ⟨y, hy, by omega⟩

theorem sel_flags_live (acts : ℕ → Act) (b0 : Bool) : ∀ (i : ℕ) (tk : Option ℕ) (ms : List Mark),
    (∀ x, tk = some x → x < i) →
    scanO (selectStep acts) ⟨b0, true, decide (i = 0), i, tk⟩ (flagSyms true none none i ms) =
      (selRun acts i tk ms).map fun r =>
        (flagSyms true (some 0) r i ms, ⟨b0, true, decide (i + ms.length = 0), i + ms.length, r⟩)
  | i, tk, [], _ => by simp [flagSyms, selRun, scanO]
  | i, tk, m :: ms, htk => by
      simp only [flagSyms, selRun, scanO, selectStep, if_true]
      cases hs : selMark tk i m (acts i) with
      | none => simp
      | some v =>
          obtain ⟨tk', tb⟩ := v
          have hsp := selMark_spec hs
          have htk' : ∀ x, tk' = some x → x < i + 1 := by
            intro x hx
            cases tb
            · have := htk x (by rw [← hsp.2 rfl]; exact hx); omega
            · rw [hsp.1 rfl] at hx; cases hx; omega
          have ih := sel_flags_live acts b0 (i + 1) tk' ms htk'
          simp only [show decide (i + 1 = 0) = false by simp] at ih
          simp only [Option.map_some, Option.bind_some, ih, Option.map_map]
          cases hr : selRun acts (i + 1) tk' ms with
          | none => rfl
          | some r =>
              simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Prod.mk.injEq,
                List.cons.injEq]
              have htb : tb = decide (r = some i) := by
                cases tb
                · have hne : r ≠ some i := by
                    rcases selRun_range acts (i + 1) tk' ms r hr with h1 | ⟨y, hy, hy'⟩
                    · rw [h1, hsp.2 rfl]; intro h; have := htk i h; omega
                    · rw [hy]; intro h; cases h; omega
                  simp [hne]
                · have := selRun_some_taken acts i (i + 1) ms r (by rw [← hsp.1 rfl]; exact hr)
                  simp [this]
              refine ⟨⟨?_, trivial⟩, ?_⟩
              · rw [htb]; simp [eq_comm]
              · simp only [List.length_cons, show i + 1 + ms.length = i + (ms.length + 1) by omega]

theorem sel_flags_dead (acts : ℕ → Act) (q : SState) (hq : q.live = false)
    (em t em' t' : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark),
      scanO (selectStep acts) q (flagSyms false em t i ms) = some (flagSyms false em' t' i ms, q)
  | _, [] => rfl
  | i, m :: ms => by
      simp only [flagSyms]
      exact scanO_cons_some _ (by simp [selectStep, hq])
          (sel_flags_dead acts q hq em t em' t' (i + 1) ms)

theorem sel_seg_dead (acts : ℕ → Act) (c : Content) (live : Option (ℕ × Fin 4))
    (em t em' t' : Option ℕ) (r : ℕ) (s : Fin 4) (q : SState) (h : live ≠ some (r, s)) :
    scanO (selectStep acts) q (segSyms c live em t r s) =
      some (segSyms c live em' t' r s, ⟨q.b0, false, false, 0, q.taken⟩) := by
  have hd : decide (live = some (r, s)) = false := by simp [h]
  simp only [segSyms, hd]
  exact scanO_cons_some _ (q1 := ⟨q.b0, false, false, 0, q.taken⟩) (by simp [selectStep])
    (sel_flags_dead acts _ rfl _ _ _ _ 0 _)

theorem sel_seg_live (acts : ℕ → Act) (c : Content) (r : ℕ) (s : Fin 4) (q : SState)
    (hq : q.taken = none) :
    scanO (selectStep acts) q (segSyms c (some (r, s)) none none r s) =
      (selRun acts 0 none (c.tab r s)).map fun x =>
        (segSyms c (some (r, s)) (some 0) x r s,
          ⟨q.b0, true, decide (0 + (c.tab r s).length = 0), 0 + (c.tab r s).length, x⟩) := by
  simp only [segSyms, decide_true]
  refine scanO_cons_map _ (q1 := ⟨q.b0, true, decide (0 = 0), 0, none⟩) ?_ ?_
  · simp [selectStep, hq]
  · exact sel_flags_live acts q.b0 0 none _ (by simp)

theorem selectStep_plain (acts : ℕ → Act) (q : SState) (s : Sym) (hs : Plain s) :
    selectStep acts q s = some (s, q) := by
  cases s <;> simp_all [Plain, selectStep]

theorem sel_B (acts : ℕ → Act) (q : SState) (hb : q.b0 = true) (r : ℕ) (hr : r ≠ 0) :
    selectStep acts q (Sym.B (decide ((none : Option ℕ) = some r))
        (decide ((none : Option ℕ) = some r))) =
      some (Sym.B (decide (some 0 = some r)) (decide ((none : Option ℕ) = some r)),
        ⟨true, false, false, q.ord, q.taken⟩) := by
  simp [selectStep, hb, Ne.symm hr]

theorem sel_rec_dead (acts : ℕ → Act) (c : Content) (lv : ℕ × Fin 4) (x : Option ℕ) (r : ℕ)
    (hr : 1 ≤ r) (hne : lv.1 ≠ r) (q : SState) (hb : q.b0 = true) :
    scanO (selectStep acts) q (recSyms c (selInMarks lv) r) =
      some (recSyms c (selOutMarks lv x) r, ⟨true, false, false, 0, q.taken⟩) := by
  have hd : ∀ s' : Fin 4, some lv ≠ some (r, s') := by
    intro s' h
    simp only [Option.some.injEq] at h
    exact hne (by rw [h])
  have D := fun (s' : Fin 4) (q' : SState) =>
    sel_seg_dead acts c (some lv) none none (some 0) x r s' q' (hd s')
  simp only [recSyms, selInMarks, selOutMarks, segsOf]
  exact scanO_cons_some _ (sel_B acts q hb r (by omega))
    (scanO_some_some _ (scanO_some_some _ (scanO_some_some _ (D 0 _) (D 1 _)) (D 2 _)) (D 3 _))

theorem flagSyms_false (em t em' t' : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    flagSyms false em t i ms = flagSyms false em' t' i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, flagSyms_false em t em' t' (i + 1) ms]

theorem segSyms_dead_eq (c : Content) (live : Option (ℕ × Fin 4)) (em t em' t' : Option ℕ)
    (r : ℕ) (s : Fin 4) (h : live ≠ some (r, s)) :
    segSyms c live em t r s = segSyms c live em' t' r s := by
  have hd : decide (live = some (r, s)) = false := by simp [h]
  simp only [segSyms, hd, flagSyms_false em t em' t']

theorem map_congr_fst {α σ : Type} {X : Option α} {o o' : α → List Sym} {g : α → σ}
    (h : ∀ x, o x = o' x) :
    X.map (fun x => (o x, g x)) = X.map (fun x => (o' x, g x)) := by
  cases X <;> simp [h]

theorem sel_rec_live (acts : ℕ → Act) (c : Content) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p) (q : SState)
    (hb : q.b0 = true) (ht : q.taken = none) :
    ∃ g : Option ℕ → SState, (∀ x, (g x).b0 = true ∧ (g x).taken = x) ∧
      scanO (selectStep acts) q (recSyms c (selInMarks (p, s)) p) =
        (selRun acts 0 none (c.tab p s)).map fun x => (recSyms c (selOutMarks (p, s) x) p,
                                                        g x) := by
  have hB := sel_B acts q hb p (by omega)
  have D := fun (s' : Fin 4) (h : s' ≠ s) (q' : SState) (x : Option ℕ) =>
    sel_seg_dead acts c (some (p, s)) none none (some 0) x p s' q'
      (by simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]; exact fun e => h e.symm)
  have E := fun (s' : Fin 4) (h : s' ≠ s) (x : Option ℕ) =>
    segSyms_dead_eq c (some (p, s)) (some 0) none (some 0) x p s'
      (by simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]; exact fun e => h e.symm)
  have L := fun (q' : SState) (hq' : q'.taken = none) => sel_seg_live acts c p s q' hq'
  simp only [recSyms, selInMarks, selOutMarks, segsOf]
  fin_cases s
  · refine ⟨_, ?_, scanO_cons_map _ hB (scanO_map_some _ (scanO_map_some _
      (scanO_map_some _ (L _ ht) fun x => D 1 (by decide) _ x) fun x => D 2 (by decide) _ x)
      fun x => D 3 (by decide) _ x)⟩
    intro x; exact ⟨rfl, rfl⟩
  · have E1 := scanO_cons_map _ hB (scanO_map_some _ (scanO_map_some _
      (scanO_some_map _ (D 0 (by decide) _ none) (L _ ht)) fun x => D 2 (by decide) _ x)
      fun x => D 3 (by decide) _ x)
    refine ⟨_, ?_, E1.trans (map_congr_fst fun x => ?_)⟩
    · intro x; exact ⟨rfl, rfl⟩
    · rw [E 0 (by decide) x]
      rfl
  · have E1 := scanO_cons_map _ hB (scanO_map_some _ (scanO_some_map _
      (scanO_some_some _ (D 0 (by decide) _ none) (D 1 (by decide) _ none)) (L _ ht))
      fun x => D 3 (by decide) _ x)
    refine ⟨_, ?_, E1.trans (map_congr_fst fun x => ?_)⟩
    · intro x; exact ⟨rfl, rfl⟩
    · rw [E 0 (by decide) x, E 1 (by decide) x]
      rfl
  · have E1 := scanO_cons_map _ hB (scanO_some_map _ (scanO_some_some _
      (scanO_some_some _ (D 0 (by decide) _ none) (D 1 (by decide) _ none))
      (D 2 (by decide) _ none)) (L _ ht))
    refine ⟨_, ?_, E1.trans (map_congr_fst fun x => ?_)⟩
    · intro x; exact ⟨rfl, rfl⟩
    · rw [E 0 (by decide) x, E 1 (by decide) x, E 2 (by decide) x]
      rfl

theorem sel_recs_dead (acts : ℕ → Act) (c : Content) (lv : ℕ × Fin 4) (x : Option ℕ) :
    ∀ (k r : ℕ) (q : SState), q.b0 = true → 1 ≤ r → (∀ r', r ≤ r' → r' < r + k → lv.1 ≠ r') →
      scanO (selectStep acts) q (recsFrom c (selInMarks lv) r k) =
        some (recsFrom c (selOutMarks lv x) r k, deadEnd q k)
  | 0, r, q, _, _, _ => by simp [recsFrom, scanO, deadEnd]
  | k + 1, r, q, hb, hr, hne => by
      simp only [recsFrom]
      refine scanO_some_some _ (sel_rec_dead acts c lv x r hr (hne r le_rfl (by omega)) q hb)
        ((sel_recs_dead acts c lv x k (r + 1) _ rfl (by omega)
          fun r' h1 h2 => hne r' (by omega) (by omega)).trans ?_)
      by_cases hk : k = 0 <;> simp [deadEnd, hk]

theorem deadEnd_taken (q : SState) (k : ℕ) : (deadEnd q k).taken = q.taken := by
  unfold deadEnd; split <;> rfl

theorem deadEnd_b0 (q : SState) (hb : q.b0 = true) (k : ℕ) : (deadEnd q k).b0 = true := by
  unfold deadEnd; split <;> simp [hb]

theorem recsFrom_add (c : Content) (mk : Marks) : ∀ (k1 k2 r : ℕ),
    recsFrom c mk r (k1 + k2) = recsFrom c mk r k1 ++ recsFrom c mk (r + k1) k2
  | 0, k2, r => by simp [recsFrom]
  | k1 + 1, k2, r => by
      rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
      simp only [recsFrom, recsFrom_add c mk k1 k2 (r + 1), List.append_assoc]
      rw [show r + 1 + k1 = r + (k1 + 1) by omega]

theorem recsFrom_selOut_eq (c : Content) (lv : ℕ × Fin 4) (x y : Option ℕ) : ∀ (k r : ℕ),
    (∀ r', r ≤ r' → r' < r + k → lv.1 ≠ r') →
    recsFrom c (selOutMarks lv x) r k = recsFrom c (selOutMarks lv y) r k
  | 0, _, _ => rfl
  | k + 1, r, h => by
      have hd : ∀ s' : Fin 4, some lv ≠ some (r, s') := by
        intro s' e
        simp only [Option.some.injEq] at e
        exact h r le_rfl (by omega) (by rw [e])
      simp only [recsFrom]
      rw [recsFrom_selOut_eq c lv x y k (r + 1) fun r' h1 h2 => h r' (by omega) (by omega)]
      simp only [recSyms, segsOf, selOutMarks]
      rw [segSyms_dead_eq c (some lv) (some 0) x (some 0) y r 0 (hd 0),
        segSyms_dead_eq c (some lv) (some 0) x (some 0) y r 1 (hd 1),
        segSyms_dead_eq c (some lv) (some 0) x (some 0) y r 2 (hd 2),
        segSyms_dead_eq c (some lv) (some 0) x (some 0) y r 3 (hd 3)]
      rfl

theorem render_split (c : Content) (mk : Marks) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n) :
    render c mk = (preSyms c mk ++
      (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0)) ::
        (recsFrom c mk 1 (p - 1) ++ (recSyms c mk p ++ recsFrom c mk (p + 1) (c.n - p))))) ++
      postSyms c := by
  have : recsFrom c mk 1 c.n = recsFrom c mk 1 (p - 1) ++
      recsFrom c mk (1 + (p - 1)) (c.n - p + 1) := by
    rw [← recsFrom_add]; congr 1; omega
  rw [render, this, show 1 + (p - 1) = p by omega]
  rfl

/-- **SELECT on a delivered working row** (ROUND3 6.8).  On the row PFX leaves
(only `LIVE`, at segment `s` of a real record `p`), the SELECT pass under a
schedule `acts` succeeds exactly when the Figure-13 selection run of that
segment's marks does, and then writes `B*` on `B0`, EM on ordinal 0 and T on
the selected ordinal, and exposes `ALIGN` if something was taken, `HALT`
otherwise.  Every other symbol is copied. -/
theorem select_pass (acts : ℕ → Act) (c : Content) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) :
    selectPass acts (render c (selInMarks (p, s))) =
      (selRun acts 0 none (c.tab p s)).map fun x =>
        (render c (selOutMarks (p, s) x), if x.isSome then Key.ALIGN else Key.HALT) := by
  set q0 : SState := ⟨false, false, false, 0, none⟩
  set q1 : SState := ⟨true, false, false, 0, none⟩
  have hpre : scanO (selectStep acts) q0 (preSyms c (selInMarks (p, s))) =
      some (preSyms c (selOutMarks (p, s) none), q0) :=
    scanO_id _ fun x hx => selectStep_plain acts q0 x (plain_preSyms _ _ x hx)
  have hB0 : selectStep acts q0 (Sym.B (decide ((selInMarks (p, s)).bstar = some 0))
      (decide ((selInMarks (p, s)).bdag = some 0))) =
      some (Sym.B (decide ((some 0 : Option ℕ) = some 0)) (decide ((none : Option ℕ) = some 0)),
        q1) := by
    simp [selectStep, selInMarks, q0, q1]
  have hA := sel_recs_dead acts c (p, s) none (p - 1) 1 q1 rfl le_rfl
    (fun r' h1 h2 => by simp only; omega)
  obtain ⟨g, hg, hP⟩ := sel_rec_live acts c p s hp1 (deadEnd q1 (p - 1))
    (deadEnd_b0 q1 rfl _) (by rw [deadEnd_taken])
  have hBf := fun x => sel_recs_dead acts c (p, s) x (c.n - p) (p + 1) (g x) (hg x).1 (by omega)
    (fun r' h1 _ => by simp only; omega)
  have hpost := fun x => scanO_id (selectStep acts) (q := deadEnd (g x) (c.n - p)) (l := postSyms c)
    fun y hy => selectStep_plain acts _ y (plain_postSyms _ y hy)
  have T := scanO_map_some _ (scanO_some_map _ hpre (scanO_cons_map _ hB0 (scanO_some_map _ hA
    (scanO_map_some _ hP hBf)))) hpost
  rw [render_split c _ p hp1 hpn, selectPass, T, Option.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [render_split c _ p hp1 hpn,
      recsFrom_selOut_eq c (p, s) x none (p - 1) 1 fun r' _ h2 => by simp only; omega]
    rfl
  · simp only [selectKey, deadEnd_taken, (hg x).2]

theorem selRun_lt (acts : ℕ → Act) : ∀ (i : ℕ) (tk : Option ℕ) (ms : List Mark) (y : ℕ),
    selRun acts i tk ms = some (some y) → tk = some y ∨ y < i + ms.length
  | _, tk, [], y, h => by simp [selRun] at h; exact Or.inl h
  | i, tk, m :: ms, y, h => by
      simp only [selRun] at h
      cases hs : selMark tk i m (acts i) with
      | none => simp [hs] at h
      | some v =>
          obtain ⟨tk', tb⟩ := v
          simp only [hs, Option.bind_some] at h
          have hsp := selMark_spec hs
          rcases selRun_lt acts (i + 1) tk' ms y h with h1 | h1
          · cases tb
            · exact Or.inl ((hsp.2 rfl).symm.trans h1)
            · rw [hsp.1 rfl] at h1
              cases h1
              exact Or.inr (by simp)
          · exact Or.inr (by simp; omega)

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

end Data

namespace Data

variable (D : Data)

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

/-- `build d l` leaves exactly the elements past the first `2^d - 1`. -/
theorem build_snd_length {α : Type} : ∀ (d : ℕ) (l : List α),
    (build d l).2.length = l.length - (2 ^ d - 1)
  | 0, l => by simp [build]
  | d + 1, l => by
      have ih1 := build_snd_length d l
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have h1 : 0 < 2 ^ d := Nat.pow_pos (by decide)
      unfold build
      split
      · rename_i lt heq
        rw [heq] at ih1
        simp only [List.length_nil] at ih1 ⊢
        omega
      · rename_i lt v l2 heq
        rw [heq] at ih1
        have ih2 := build_snd_length d l2
        split
        rename_i rt l3 heq2
        rw [heq2] at ih2
        simp only [List.length_cons] at ih1 ih2 ⊢
        omega

/-- **The tree fit moves to a table with the same key table and as many rows.** -/
theorem TreeOK.of_tables {D E : Data} (h : TreeOK D) (hk : E.keyTable = D.keyTable)
    (ho : E.optTable.length = D.optTable.length) : TreeOK E := by
  unfold TreeOK at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length h1
    rw [build_snd_length, zipRecs_length] at hl
    apply List.eq_nil_of_length_eq_zero
    rw [build_snd_length, zipRecs_length, hk]
    exact hl
  · rw [ho, hk]
    exact h2

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.DiffStates
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

namespace BFDiffStates

/-- Every side-`2` difference state is a side-`1` difference state. -/
theorem sideTwo_sub : ∀ s ∈ sideTwo, s ∈ oddSides := by decide

end BFDiffStates

namespace Data

/-- A code table outside `R'` is outside every `R` contained in `R'`. -/
theorem all_out_mono {α : Type} {R R' : List ℕ} (hR : ∀ s ∈ R, s ∈ R')
    {ct : List (α × ℕ)} (hc : ct.all (fun x => !R'.contains x.2) = true) :
    ct.all (fun x => !R.contains x.2) = true := by
  rw [List.all_eq_true]
  intro x hx
  have h' := out_of_all hc hx
  cases hx2 : R.contains x.2
  · rfl
  · have hm' : R'.contains x.2 = true :=
      List.contains_iff_mem.mpr (hR _ (List.contains_iff_mem.mp hx2))
    rw [hm'] at h'
    exact absurd h' (by decide)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.ReachOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Reach

variable {σ : Type} (code : σ → ℕ)

theorem newByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ newByCode code f xs ys → x ∈ xs
  | 0, _, _, _, h => by simp [newByCode] at h
  | _ + 1, [], _, _, h => by simp [newByCode] at h
  | _ + 1, _ :: _, [], _, h => by simpa only [newByCode] using h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [newByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem _ (newByCode_sub f as (b :: bs) h)
      · exact List.mem_cons_of_mem _ (newByCode_sub f as bs h)
      · exact newByCode_sub f (a :: as) bs h

theorem mergeByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ mergeByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [mergeByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [mergeByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [mergeByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [mergeByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ unionByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [unionByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [unionByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [unionByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [unionByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as bs h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionPass_sub : ∀ (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ (unionPass code runs).flatten → x ∈ runs.flatten
  | [], _, h => by simp [unionPass] at h
  | [_], _, h => by simpa only [unionPass] using h
  | xs :: ys :: rest, x, h => by
      simp only [unionPass, List.flatten_cons, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases unionByCode_sub code _ xs ys h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (unionPass_sub rest h))

theorem unionRuns_sub : ∀ (n : ℕ) (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ unionRuns code n runs → x ∈ runs.flatten
  | 0, _, _, h => by simpa only [unionRuns] using h
  | _ + 1, [], _, h => by simp [unionRuns] at h
  | _ + 1, [_], _, h => by simpa only [unionRuns, List.flatten_cons, List.flatten_nil,
      List.append_nil] using h
  | n + 1, xs :: ys :: rest, _, h => by
      simp only [unionRuns] at h
      exact unionPass_sub code _ (unionRuns_sub n _ h)

theorem sortByCode_sub (l : List (σ × ℕ)) {x : σ × ℕ} (h : x ∈ sortByCode code l) :
    x ∈ l := by
  have h' := unionRuns_sub code _ _ h
  simp only [List.mem_flatten, List.mem_map] at h'
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := h'
  rw [List.mem_singleton] at hx
  rw [hx]
  exact hy

/-- **Every pair the search returns satisfies an invariant** that holds on its first layer and
passes to successors. -/
theorem reachCodes_all (P : σ × ℕ → Prop) (succ : σ × ℕ → List (σ × ℕ))
    (hP : ∀ x, P x → ∀ y ∈ succ x, P y) :
    ∀ (f : ℕ) (seen frontier : List (σ × ℕ)), (∀ x ∈ seen, P x) →
      (∀ x ∈ frontier, P x) → ∀ x ∈ reachCodes code succ f seen frontier, P x
  | 0, seen, _, hs, _, x, hx => by
      simp only [reachCodes] at hx
      exact hs x hx
  | f + 1, seen, frontier, hs, hf, x, hx => by
      have hnew : ∀ y ∈ newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen,
          P y := by
        intro y hy
        have hy' := sortByCode_sub code _ (newByCode_sub code _ _ _ hy)
        obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy'
        exact hP z (hf z hz) y hyz
      have hseen : ∀ y ∈ mergeByCode code listFuel seen
          (newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen), P y := by
        intro y hy
        rcases mergeByCode_sub code _ _ _ hy with hy | hy
        · exact hs y hy
        · exact hnew y hy
      simp only [reachCodes] at hx
      split_ifs at hx
      · exact hs x hx
      · exact reachCodes_all P succ hP f _ _ hseen hnew x hx
      · exact hseen x hx

end Reach

section Out

variable {R : List ℕ} {D E : Data}

theorem map_some_inv {α β : Type} {f : α → β} :
    ∀ {o : Option α} {y : β}, o.map f = some y → ∃ r, f r = y
  | some r, _, h => ⟨r, Option.some.inj h⟩
  | none, _, h => by simp at h

/-- A table run from a state outside a closed `R` ends outside `R`. -/
theorem tableScan_out (h : Data.TablesAgree R D E) : ∀ (w : List (Bool × Bool)) (s : ℕ),
    R.contains s = false → R.contains (D.tableScan s w).1 = false
  | [], _, hs => hs
  | σ :: w, _, hs => tableScan_out h w _ (h.pick_target hs σ.1 σ.2)

theorem treeScan_out (h : Data.TablesAgree R D E) (hT : TreeOK D) (w : List (Bool × Bool))
    (s : ℕ) (hs : R.contains s = false) : R.contains (tableScanT (recTree D) s w).1 = false := by
  rw [Data.tableScanT_eq D hT]
  exact tableScan_out h w s hs

/-- **The SELECT code table stays outside `R`** when its header state does. -/
theorem selReach_out (alpha : List Sym) (h : Data.TablesAgree R D E) (hT : TreeOK D)
    (K : KeyCode (Ph × (Bool × Bool × Bool × Bool))) {start : ℕ}
    (hs : R.contains start = false) :
    ∀ x ∈ selReach alpha D K start, R.contains x.2 = false := by
  have h0 : ∀ x ∈ [((ph0, (false, false, false, false)), (D.pick start true false).2)],
      R.contains x.2 = false := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact h.pick_target hs true false
  refine reachCodes_all K.code (fun x => R.contains x.2 = false) _ ?_ reachFuel _ _ h0 h0
  intro x hx y hy
  simp only [selSucc, List.mem_flatMap, List.mem_filterMap] at hy
  obtain ⟨s, -, a, -, hy⟩ := hy
  split at hy
  · cases hy
  · obtain ⟨r, rfl⟩ := map_some_inv hy
    exact treeScan_out h hT _ _ hx

end Out

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 1).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF1e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 2).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF2e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 3).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF3e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF3eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF3e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF3e.keyALIGN, BF3e.keyFUP, BF3e.keyPACE, BF3e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT codes lie outside `diffStates`: the search starts at `selStart`, outside
`diffStates`, and no table step enters `diffStates` from outside (`selReach_out`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have h := selReach_out _ tables_agree BF.treeOK _ (by decide) y hy
  simpa using h

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF3eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check: same codes, same states). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  BF1e.sel_out

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF2eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check, `diffStates ⊆ BF1e.diffStates`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  Data.all_out_mono (R' := BFDiffStates.oddSides) BFDiffStates.sideTwo_sub BF1e.sel_out

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.TraceTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord (Sym)

open Tile.Checker.IndexTree

/-- The tree fits of the even tables are the certificate modules' `treeOK` (side `0` a kernel
walk, sides `1`-`3` by `TreeOK.of_tables`, `Tile.Construction.Select.Transfer`). -/
theorem treeOK_BF : TreeOK BF.data := BF.treeOK

theorem treeOK_BF1e : TreeOK BF1e.data := BF1e.treeOK

theorem treeOK_BF2e : TreeOK BF2e.data := BF2e.treeOK

theorem treeOK_BF3e : TreeOK BF3e.data := BF3e.treeOK

end Tile.Construction.Select.TraceTable



end

-- source: Tile.Construction.Select.PrefixNames
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Family.SelectSpelling

/-- This structural array identity never inspects the positive order. -/
theorem nameFromPositive_eq (positive : Array Nat) (s : Nat) :
    nameFromPositive positive s =
      (#[StateName.al,StateName.out,StateName.pa,StateName.sel,StateName.q 0] ++
        positive.map (fun k => StateName.q (k+1)))[s]? := by
  simp only [nameFromPositive,Array.getElem?_append,Array.getElem?_map] <;> rfl

/-- Every index, including an invalid one, agrees with the original name
array. Only the append/map definition is exposed at specialization. -/
theorem fastName_eq (s : Nat) : fastName s = stationStateNames[s]? := by
  simpa only [fastName,stationStateNames] using nameFromPositive_eq stationPositiveQOrder s

theorem fastNamedTakeB_eq (s : Nat) (b bp : Bool) (t : Nat) :
    fastNamedTakeB s b bp t = Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t := by
  -- The two generated Option matchers are compared only after their
  -- scrutinees have become constructors. Comparing them at concrete
  -- mapped-array getters would force unnecessary kernel reduction.
  cases hs : fastName s <;> cases ht : fastName t
  all_goals
    have hs' := (fastName_eq s).symm.trans hs
    have ht' := (fastName_eq t).symm.trans ht
    simp only [fastNamedTakeB,takeFromNames,Tile.Construction.Select.PrefixEffect.namedTakeB,hs,ht,
        hs',ht']

end Tile.Construction.Select.PrefixNames



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem effectPath_of_outputPath {D : Data} (edge : Nat → Bool → Bool → Nat → Bool)
    {s t : Nat} {input out : List Bool} (h : OutputPath D s input out t) :
    ∃ events, EffectPath D edge s input out events t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs out t r hr hs hb hk h ih =>
    obtain ⟨events,he⟩ := ih
    exact ⟨edge s b r.bp r.t :: events,.cons s b bs out events t r hr hs hb hk he⟩

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

theorem activeT_spec (D : Data) (hTree : Tile.Construction.Select.TraceTable.TreeOK D) (s : Nat) :
    activeT D (Tile.Construction.Select.TraceTable.recTree D) s = true ↔
      s < D.n ∧ 4 ≤ D.keyOf s := by
  simp only [activeT,Bool.and_eq_true,decide_eq_true_eq,
    Tile.Construction.Select.TraceTable.keyT_eq D hTree]

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Select.PrefixLocal
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Select.PrefixEffect

theorem local_sound {opts : Nat → Bool → List (Bool × Nat)} {active : Nat → Bool}
    {ps : Plans} {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {n : Node}
    (h : localB opts active ps edge last b n = true) :
    active n.1 = true ∧
      (∀ o ∈ opts n.1 b, nonempty (next ps edge last n b o) = true) ∧
      (∀ a, enabled n a = true → ∃ o ∈ opts n.1 b, bitMatches ps edge last n.1 b o a = true) := by
  have hh : (active n.1 = true ∧
      (opts n.1 b).all (fun o => nonempty (next ps edge last n b o)) = true) ∧
      [false,true].all (fun a => !enabled n a ||
        (opts n.1 b).any (fun o => bitMatches ps edge last n.1 b o a)) = true := by
    simpa only [localB,Bool.and_eq_true] using h
  refine ⟨hh.1.1,fun o ho => List.all_eq_true.mp hh.1.2 o ho,?_⟩
  intro a ha
  have h := List.all_eq_true.mp hh.2 a (by cases a <;> simp)
  simp only [ha,Bool.not_true,Bool.false_or] at h
  exact List.any_eq_true.mp h

theorem next_mem {opts : Nat → Bool → List (Bool × Nat)} {ps : Plans}
    {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {nodes : List Node}
    {n : Node} (hn : n ∈ nodes) {o : Bool × Nat} (ho : o ∈ opts n.1 b) :
    next ps edge last n b o ∈ nextLevel opts ps edge last b nodes := by
  rw [nextLevel,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨o,ho,rfl⟩⟩

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.PrefixEffectBF
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF.data
    Tile.Construction.Select.Select.BF.selCodeS Tile.Construction.Select.Select.BF.selStart =
        true := by
  have he : namedTakeB = Tile.Construction.Select.PrefixNames.fastNamedTakeB := by
    funext s b bp t
    exact (Tile.Construction.Select.PrefixNames.fastNamedTakeB_eq s b bp t).symm
  unfold prefixLocalCheck
  rw [he]
  decide +kernel

end Tile.Construction.Select.PrefixEffectBF



end

-- source: Tile.Construction.Select.PrefixLocalTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.TraceTable (recTree optsT TreeOK optsT_eq keyT_eq)

/-- **A run from states outside `R` reads the table only outside `R`.** -/
theorem runCheck_congr {R : List ℕ} {opts opts' : ℕ → Bool → List (Bool × ℕ)}
    {active active' : ℕ → Bool}
    (hopts : ∀ s, R.contains s = false → ∀ b, opts s b = opts' s b)
    (hact : ∀ s, R.contains s = false → active s = active' s)
    (htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ opts s b, R.contains o.2 = false)
    (edge : ℕ → Bool → Bool → ℕ → Bool) :
    ∀ (input : List Bool) (ps : Plans) (nodes : List Node),
      (∀ n ∈ nodes, R.contains n.1 = false) →
      runCheck opts active edge ps input nodes = runCheck opts' active' edge ps input nodes
  | [], ps, nodes, _ => by simp only [runCheck]
  | b :: bs, ps, nodes, hn => by
      have hloc : nodes.all (localB opts active ps edge bs.isEmpty b) =
          nodes.all (localB opts' active' ps edge bs.isEmpty b) :=
        Data.all_congr_mem fun n hn' => by
          unfold localB
          rw [hact n.1 (hn n hn'), hopts n.1 (hn n hn') b]
      have hnext : nextLevel opts ps edge bs.isEmpty b nodes =
          nextLevel opts' ps edge bs.isEmpty b nodes := by
        unfold nextLevel
        congr 1
        apply List.flatMap_congr
        intro n hn'
        simp only [hopts n.1 (hn n hn') b]
      have hgood : ∀ n' ∈ nextLevel opts ps edge bs.isEmpty b nodes, R.contains n'.1 = false := by
        intro n' hn'
        rw [nextLevel, List.mem_eraseDups, List.mem_flatMap] at hn'
        obtain ⟨n, hn1, hn2⟩ := hn'
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn2
        exact htgt n.1 (hn n hn1) b o ho
      simp only [runCheck]
      rw [hloc, ← hnext, runCheck_congr hopts hact htgt edge bs (tails ps) _ hgood]

/-- **The local check moves to a table that agrees outside `R`**, when the SELECT codes
and start lie outside `R`. -/
theorem prefixLocalCheck_transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E)
    (hn : D.n = E.n) (hD : TreeOK D) (hE : TreeOK E) {ct : SelCode} {start : ℕ}
    (hc : ct.all (fun x => !R.contains x.2) = true) (hs : R.contains start = false) :
    prefixLocalCheck D ct start = prefixLocalCheck E ct start := by
  have hopts : ∀ s, R.contains s = false → ∀ b,
      optsT (recTree D) s b = optsT (recTree E) s b := by
    intro s hs' b
    rw [optsT_eq D hD, optsT_eq E hE]
    exact h.opts s hs' b
  have hact : ∀ s, R.contains s = false →
      activeT D (recTree D) s = activeT E (recTree E) s := by
    intro s _
    unfold activeT
    rw [keyT_eq D hD, keyT_eq E hE, hn, h.keyOf_eq]
  have htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ optsT (recTree D) s b,
      R.contains o.2 = false := by
    intro s hs' b o ho
    rw [optsT_eq D hD] at ho
    exact h.targets s hs' b o ho
  have hcp : ∀ s, R.contains s = false → ∀ (ps : Plans) (input : List Bool),
      checkPlans (optsT (recTree D)) (activeT D (recTree D)) namedTakeB ps s input =
        checkPlans (optsT (recTree E)) (activeT E (recTree E)) namedTakeB ps s input := by
    intro s hs' ps input
    exact runCheck_congr hopts hact htgt namedTakeB input ps [initial ps s] fun n hn' => by
      rw [List.mem_singleton] at hn'
      subst hn'
      exact hs'
  have hx : ∀ x ∈ ct, R.contains x.2 = false := fun x hx' => Data.out_of_all hc hx'
  unfold prefixLocalCheck
  dsimp only
  rw [hcp start hs]
  -- `congrArg₂` instead of `congr 1`: the conjuncts are closed by rewriting, not by a
  -- definitional-unfolding `rfl` attempt on the two different tables.
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl ?_) ?_
  · exact Data.all_congr_mem fun x hx' => Data.all_congr_mem fun s _ => by
      rw [hcp x.2 (hx x hx')]
  · exact Data.all_congr_mem fun x hx' => by rw [hcp x.2 (hx x hx')]

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.PrefixEffectBF2e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF2e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF2e.data
    Tile.Construction.Select.Select.BF2e.selCodeS Tile.Construction.Select.Select.BF2e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF2e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF2e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF2e
    (start := Tile.Construction.Select.Select.BF2e.selStart)
        Tile.Construction.Select.Select.BF2e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF2e



end

-- source: Tile.Construction.Select.PrefixEffectBF1e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF1e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF1e.data
    Tile.Construction.Select.Select.BF1e.selCodeS Tile.Construction.Select.Select.BF1e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF1e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF1e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF1e
    (start := Tile.Construction.Select.Select.BF1e.selStart)
        Tile.Construction.Select.Select.BF1e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF1e



end

-- source: Tile.Construction.Select.PrefixEffectBF3e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF3e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF3e.data
    Tile.Construction.Select.Select.BF3e.selCodeS Tile.Construction.Select.Select.BF3e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF3e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF3e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF3e
    (start := Tile.Construction.Select.Select.BF3e.selStart)
        Tile.Construction.Select.Select.BF3e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF3e



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Select.PrefixEffect

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- The representative-state check lifts back to the actual semantic state,
retaining its ordinal and its successor signature. -/
theorem step_of_canon (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) (canon (sig q)) s =
        some (s',q')) :
    ∃ r, Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧
        sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hf,Bool.false_eq_true,
          ↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨rfl,_⟩ := h
    rfl

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split evenCode prefixEffectFact_even)

theorem run_active (D : Data) (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool)
    (hOpts : ∀ s b, D.opts s b = opts s b) :
    ∀ input ps nodes, runCheck opts active edge ps input nodes = true →
      ∀ n ∈ nodes, ∀ k, k < input.length → ∀ out events t,
        EffectPath D edge n.1 (input.take k) out events t → active t = true := by
  intro input
  induction input with
  | nil => intro ps nodes _ n _ k hk; simp at hk
  | cons b bs ih =>
    intro ps nodes h n hn k hk out events t hp
    have hh : nodes.all (guardB ps) = true ∧
        (nodes.all (localB opts active ps edge bs.isEmpty b) = true ∧
        runCheck opts active edge (tails ps) bs (nextLevel opts ps edge bs.isEmpty b nodes) =
            true) := by
      simpa only [runCheck,Bool.and_eq_true] using h
    have hl := local_sound (List.all_eq_true.mp hh.2.1 n hn)
    cases k with
    | zero =>
      cases hp
      exact hl.1
    | succ k =>
      simp only [List.take_succ_cons] at hp
      cases hp with
      | cons s rb rest out events t r hr hs hb hkey hp =>
        have ho : (r.bp,r.t) ∈ opts n.1 b := by
          rw [← hOpts]
          simpa only [hs,hb] using ((D.mem_rows r).mp hr).2
        exact ih (tails ps) _ hh.2.2 _ (next_mem hn ho) k
          (by simp only [List.length_cons] at hk; omega) _ _ _ hp

/-- **A proper `E` prefix from a final-phase code ends in a keyed state.** -/
theorem terminal_active (D : Data) (ct : SelCode) (start : Nat)
    (hTree : Tile.Construction.Select.TraceTable.TreeOK D)
    (hCheck : prefixLocalCheck D ct start = true) :
    ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k <
        (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).length → ∀ out events t,
      EffectPath D namedTakeB x.2 ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take k) out
          events t →
      4 ≤ D.keyOf t := by
  let opts := Tile.Construction.Select.TraceTable.optsT
      (Tile.Construction.Select.TraceTable.recTree D)
  let active := activeT D (Tile.Construction.Select.TraceTable.recTree D)
  have hOpts : ∀ s b, D.opts s b = opts s b :=
    fun s b => (Tile.Construction.Select.TraceTable.optsT_eq D hTree s b).symm
  have hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s := activeT_spec D hTree
  -- the terminal conjunct of the local check
  have hh := (Bool.and_eq_true_iff.mp hCheck).2
  intro x hx hp k hk out events t hpath
  have h := List.all_eq_true.mp hh x hx
  have hn : ¬ x.1.1 ≠ phFin := fun hne => hne hp
  simp only [hn,decide_false,Bool.false_or] at h
  have := run_active D opts active namedTakeB hOpts _ _ [initial (singletonPlans terminalPlan) x.2]
    h (initial (singletonPlans terminalPlan) x.2) (List.mem_singleton_self _) k hk out events t
        hpath
  exact ((hActive t).mp this).2

/-- The four installed even tables pass the local check. -/
theorem prefixLocalCheck_even (i : Fin 4) :
    prefixLocalCheck (Tile.Construction.Family.Select.evenData i) (evenCode i) 3 = true := by
  fin_cases i
  · exact Tile.Construction.Select.PrefixEffectBF.check
  · exact Tile.Construction.Select.PrefixEffectBF1e.check
  · exact Tile.Construction.Select.PrefixEffectBF2e.check
  · exact Tile.Construction.Select.PrefixEffectBF3e.check

theorem treeOK_even (i : Fin 4) :
    Tile.Construction.Select.TraceTable.TreeOK (Tile.Construction.Family.Select.evenData i) := by
  fin_cases i
  · exact Tile.Construction.Select.TraceTable.treeOK_BF
  · exact Tile.Construction.Select.TraceTable.treeOK_BF1e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF2e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF3e

/-- **Options are told apart by the written bit**, so an actual path and an
act-uniform scan with the same output end in the same state. -/
theorem scan_eq {D : Data} (hW : D.WF) {edge : Nat → Bool → Bool → Nat → Bool} (a : Bool) :
    ∀ {s : Nat} {input out events : List Bool} {t : Nat},
      EffectPath D edge s input out events t →
      (D.tableScan s (input.map fun b => (b,a))).2 = out →
      (D.tableScan s (input.map fun b => (b,a))).1 = t := by
  intro s input out events t h
  induction h with
  | nil s => intro _; rfl
  | cons s b bs out events t r hr hs hb hk h ih =>
    intro hout
    simp only [List.map_cons,Data.tableScan,List.cons.injEq] at hout ⊢
    have hsn : s < D.n := by rw [← hs]; exact ((D.mem_rows r).mp hr).1
    have hrow := hW.rowOf_mem s hsn b a
    have heq := Data.row_eq_of_opts _ hW.optsFun_prop r (D.rowOf s b a) hr hrow hs.symm hb.symm
      hout.1
    have ht : (D.pick s b a).2 = r.t := congrArg Row.t heq
    rw [ht]
    exact ih (by rw [← ht]; exact hout.2)

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

theorem evenData_selEnd (i : Fin 4) :
    (Tile.Construction.Family.Select.evenData i).selEndCheckB (evenCode i)
        (Tile.Construction.Labels.SelExhaustion.tab i).base.keyALIGN =
      true := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).sel_end

theorem evenData_liveKeys (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).liveKeys =
    [0,1,2,3] :=
  (Tile.Construction.Passes.Cbp.Keys.liveKeyTables i false).2.2.2.1

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Select.Output
section

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.ExitTake

open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split step_encoding_length prefixEffectFact_even)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

theorem ARun.append {q q1 q2 : SState} {l1 l1' l2 l2' : List Sym} {u1 u2 : List (ℕ × Act)}
    (h1 : ARun q l1 l1' q1 u1) (h2 : ARun q1 l2 l2' q2 u2) :
    ARun q (l1 ++ l2) (l1' ++ l2') q2 (u1 ++ u2) := by
  induction h1 with
  | nil => simpa using h2
  | cons q s s' q1 l l' q3 used a h t ih =>
      rw [List.append_assoc]
      exact .cons q s s' q1 (l ++ l2) (l' ++ l2') q2 (used ++ u2) a h (ih h2)

/-- A step that the schedule agrees with at its LIVE flag is a step of the schedule. -/
theorem step_acts {acts : ℕ → Act} {q : SState} {s : Sym} {a : Act} {r : Sym × SState}
    (h : selectStep (fun _ => a) q s = some r) (hu : ∀ e ∈ liveEntry q s a, acts e.1 = e.2) :
    selectStep acts q s = some r := by
  cases s with
  | flag m e t =>
    by_cases hl : q.live = true
    · have ha : acts q.ord = a := hu (q.ord, a) (by simp [liveEntry, hl, isFlag])
      simpa [selectStep, hl, ha] using h
    · simpa [selectStep, hl] using h
  | _ => simpa [selectStep] using h

theorem scanO_of_arun {acts : ℕ → Act} {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hu : ∀ e ∈ used, acts e.1 = e.2) :
    scanO (selectStep acts) q w = some (w', q') := by
  induction h with
  | nil => rfl
  | cons q s s' q1 l l' q2 used a hs t ih =>
      exact Tile.Construction.Passes.Out.CarriedWord.scanO_cons_some _
        (step_acts hs fun e he => hu e (List.mem_append_left _ he))
        (ih fun e he => hu e (List.mem_append_right _ he))

/-- A step on a symbol other than `SEG true` from a non-LIVE state stays non-LIVE. -/
theorem step_live_false {a : Act} {q q1 : SState} {s s' : Sym}
    (h : selectStep (fun _ => a) q s = some (s', q1)) (hs : s ≠ Sym.SEG true)
    (hl : q.live = false) : q1.live = false := by
  cases s with
  | B st dg =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | SEG v =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    cases v
    · rfl
    · exact absurd rfl hs
  | flag m e t =>
    simp only [selectStep, hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [← h.2]
    exact hl
  | D x =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
  | cnt b x =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
  | S st =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
  | P x =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
  | E =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl

theorem liveEntry_of_live_false {q : SState} (s : Sym) (a : Act) (hl : q.live = false) :
    liveEntry q s a = [] := by
  simp [liveEntry, hl]

/-- A run from a non-LIVE state over a word without `SEG true` reads no act. -/
theorem arun_dead {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hseg : Sym.SEG true ∉ w) (hl : q.live = false) : used = [] := by
  induction h with
  | nil => rfl
  | cons q s s' q1 l l' q2 used a hs t ih =>
      have hne : s ≠ Sym.SEG true := fun he => hseg (by rw [he]; exact List.mem_cons_self)
      rw [liveEntry_of_live_false s a hl, ih (fun hm => hseg (List.mem_cons_of_mem _ hm))
        (step_live_false hs hne hl)]
      rfl

/-- Without `SEG true` the LIVE ordinals of a run increase strictly from the start ordinal. -/
theorem arun_inc {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hseg : Sym.SEG true ∉ w) :
    used.Pairwise (fun x y => x.1 < y.1) ∧ ∀ e ∈ used, q.ord ≤ e.1 := by
  induction h with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by simp at h⟩
  | cons q s s' q1 l l' q2 used a hs t ih =>
      have hne : s ≠ Sym.SEG true := fun he => hseg (by rw [he]; exact List.mem_cons_self)
      obtain ⟨ihp, ihl⟩ := ih (fun hm => hseg (List.mem_cons_of_mem _ hm))
      by_cases hl : q.live = true
      · cases s with
        | flag m e tb =>
          simp only [selectStep, hl, ↓reduceIte] at hs
          obtain ⟨r, -, he⟩ := Option.map_eq_some_iff.mp hs
          have hord : q1.ord = q.ord + 1 := by rw [← (Prod.mk.inj he).2]
          have hent : liveEntry q (Sym.flag m e tb) a = [(q.ord, a)] := by
            simp [liveEntry, hl, isFlag]
          rw [hent]
          refine ⟨List.pairwise_cons.mpr ⟨fun y hy => by have := ihl y hy; omega, ihp⟩, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · have := ihl x hx; omega
        | B st dg =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hs
          have hd := arun_dead t (fun hm => hseg (List.mem_cons_of_mem _ hm)) (by rw [← hs.2])
          subst hd
          simp [liveEntry, isFlag]
        | SEG v =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hs
          have hv : v = false := by cases v; rfl; exact absurd rfl hne
          subst hv
          have hd := arun_dead t (fun hm => hseg (List.mem_cons_of_mem _ hm)) (by rw [← hs.2])
          subst hd
          simp [liveEntry, isFlag]
        | _ =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨-, rfl⟩ := hs
          simpa [liveEntry, isFlag] using And.intro ihp ihl
      · have hl' : q.live = false := by simpa using hl
        rw [liveEntry_of_live_false s a hl', List.nil_append]
        have hq1 := step_live_false hs hne hl'
        have hd := arun_dead t (fun hm => hseg (List.mem_cons_of_mem _ hm)) hq1
        subst hd
        exact ⟨List.Pairwise.nil, fun _ h => by simp at h⟩

/-- On a word with at most one `SEG true`, from a non-LIVE state, LIVE ordinals increase. -/
theorem arun_pairwise {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hc : w.count (Sym.SEG true) ≤ 1) (hl : q.live = false) :
    used.Pairwise (fun x y => x.1 < y.1) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons q s s' q1 l l' q2 used a hs t ih =>
      rw [liveEntry_of_live_false s a hl, List.nil_append]
      by_cases he : s = Sym.SEG true
      · subst he
        rw [List.count_cons_self] at hc
        have h0 : Sym.SEG true ∉ l := fun hm => by
          have := List.count_pos_iff.mpr hm
          omega
        exact (arun_inc t h0).1
      · rw [List.count_cons_of_ne he] at hc
        exact ih hc (step_live_false hs he hl)

theorem pairwise_fst_inj : ∀ {l : List (ℕ × Act)}, l.Pairwise (fun x y => x.1 < y.1) →
    ∀ {x y : ℕ × Act}, x ∈ l → y ∈ l → x.1 = y.1 → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: l, hp, x, y, hx, hy, he => by
      obtain ⟨hz, hl⟩ := List.pairwise_cons.mp hp
      rcases List.mem_cons.mp hx with hx1 | hx1
      · rcases List.mem_cons.mp hy with hy1 | hy1
        · rw [hx1, hy1]
        · have := hz y hy1; rw [hx1] at he; omega
      · rcases List.mem_cons.mp hy with hy1 | hy1
        · have := hz x hx1; rw [hy1] at he; omega
        · exact pairwise_fst_inj hl hx1 hy1 he

/-- **One schedule for the whole run.** -/
theorem scanO_of_arun_pairwise {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hp : used.Pairwise (fun x y => x.1 < y.1)) :
    ∃ acts : ℕ → Act, scanO (selectStep acts) q w = some (w', q') := by
  classical
  refine ⟨fun i => if (i, Act.take) ∈ used then Act.take else Act.skip, scanO_of_arun h ?_⟩
  intro e he
  rcases e with ⟨i, a⟩
  cases a with
  | take => simp [he]
  | skip =>
      have hn : (i, Act.take) ∉ used := fun ht => by
        have := pairwise_fst_inj hp he ht rfl
        simp at this
      simp [hn]

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks)

theorem count_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List _),
    (flagSyms L em t i ms).count (Sym.SEG true) = 0
  | _, [] => rfl
  | i, m :: ms => by
      rw [flagSyms, List.count_cons_of_ne (by simp), count_flagSyms L em t (i + 1) ms]

theorem count_segSyms (c : Tile.Construction.Passes.Out.CarriedWord.Content)
    (live : Option (ℕ × Fin 4)) (em t : Option ℕ)
    (r : ℕ) (s : Fin 4) :
    (segSyms c live em t r s).count (Sym.SEG true) = if live = some (r, s) then 1 else 0 := by
  by_cases h : live = some (r, s)
  · subst h
    simp [segSyms, List.count_cons, count_flagSyms]
  · simp [segSyms, List.count_cons, count_flagSyms, h]

theorem count_recSyms (c : Tile.Construction.Passes.Out.CarriedWord.Content) (p : ℕ) (s : Fin 4)
    (r : ℕ) :
    (recSyms c (selInMarks (p, s)) r).count (Sym.SEG true) = if p = r then 1 else 0 := by
  rw [recSyms, List.count_cons_of_ne (by simp), segsOf, List.count_append, List.count_append,
    List.count_append, count_segSyms, count_segSyms, count_segSyms, count_segSyms]
  simp only [selInMarks, Option.some.injEq, Prod.mk.injEq]
  by_cases hp : p = r
  · subst hp
    fin_cases s <;> simp
  · simp [hp]

theorem count_recsFrom (c : Tile.Construction.Passes.Out.CarriedWord.Content) (p : ℕ)
    (s : Fin 4) : ∀ r k : ℕ,
    (recsFrom c (selInMarks (p, s)) r k).count (Sym.SEG true) =
      if r ≤ p ∧ p < r + k then 1 else 0
  | r, 0 => by simp [recsFrom]
  | r, k + 1 => by
      rw [show recsFrom c (selInMarks (p, s)) r (k + 1) =
          recSyms c (selInMarks (p, s)) r ++ recsFrom c (selInMarks (p, s)) (r + 1) k from rfl,
        List.count_append, count_recSyms, count_recsFrom c p s (r + 1) k]
      by_cases h1 : p = r
      · subst h1; simp
      · by_cases h2 : r + 1 ≤ p ∧ p < r + 1 + k
        · rw [if_neg h1, if_pos h2, if_pos (by omega)]
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem count_render_seg (c : Tile.Construction.Passes.Out.CarriedWord.Content) (p : ℕ)
    (s : Fin 4) :
    (render c (selInMarks (p, s))).count (Sym.SEG true) ≤ 1 := by
  have hpre : (preSyms c (selInMarks (p, s))).count (Sym.SEG true) = 0 :=
    List.count_eq_zero.mpr fun h => Tile.Construction.Passes.Out.CarriedWord.plain_preSyms c _ _ h
  have hpost : (postSyms c).count (Sym.SEG true) = 0 :=
    List.count_eq_zero.mpr fun h => Tile.Construction.Passes.Out.CarriedWord.plain_postSyms c _ h
  rw [render, List.count_append, List.count_append, hpre, hpost, List.count_cons_of_ne (by simp),
    count_recsFrom]
  split <;> omega

/-- **SelectPathSemantic, body part.** An option path along whole body symbols is explained by
a legal semantic run (`ARun`) whose output symbols are exactly the bits written. -/
theorem select_body_split (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Sym) (p : Ph) (q : SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body → lookupCode ct (p,sig q) = some c →
      ∀ (rest out events : List Bool) (t : Nat),
        EffectPath D namedTakeB c (body.flatMap encF ++ rest) out events t →
        ∃ (body' : List Sym) (used : List (ℕ × Act)) (q' : SState) (u : Nat)
          (o₂ e₁ e₂ : List Bool),
          ARun q body body' q' used ∧ out = body'.flatMap encF ++ o₂ ∧ events = e₁ ++ e₂ ∧
          lookupCode ct (body.foldl phStep p,sig q') = some u ∧
          EffectPath D namedTakeB u rest o₂ e₂ t := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hc rest out events t hpath
    exact ⟨[],[],q,c,out,[],events,.nil q,rfl,rfl,hc,by simpa using hpath⟩
  | cons s body ih =>
    intro p q c halpha hph hc rest out events t hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    rw [List.flatMap_cons,List.append_assoc] at hpath
    obtain ⟨u1,oa,ob,ea,eb,ho,he,h₁,h₂⟩ :=
      effectPath_split (encF s) (body.flatMap encF ++ rest) c t out events hpath
    have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) oa ea u1 := by
      simpa only [List.take_length] using h₁
    obtain ⟨a,s',q'',hstep,hoa,-,hcode⟩ := hFact.reverse ((p,sig q),c)
      (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u1 oa ea h₁'
    obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q'' hstep
    have hnext : lookupCode ct (phStep p s,sig qnext) = some u1 := by
      rw [hsig]
      exact hcode rfl
    have hout : oa = encF s' := by
      simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using hoa
    obtain ⟨body',used,q',u,o₂,e₁,e₂,hrun,ho',he',hcode',hpath'⟩ :=
      ih (phStep p s) qnext u1 (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hnext
        rest ob eb t h₂
    refine ⟨s' :: body',liveEntry q s a ++ used,q',u,o₂,ea ++ e₁,e₂,
      .cons q s s' qnext body body' q' used a hactual hrun,?_,
      by rw [he,he',List.append_assoc],by simpa only [List.foldl_cons] using hcode',hpath'⟩
    rw [ho,hout,ho',List.flatMap_cons,List.append_assoc]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **W5 on an actual option path.** The path reads all but the last bit of the SELECT input
`rowWord dig cb probe p s`; the exit row reads the last bit into a live key. The written bits,
with the exit row's bit, are the stage-0 word of the same content. -/
theorem path_output (i : Fin 4) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (v : List Bool) (hv : v = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s)
    (L : Nat) (hL : L + 1 = v.length) (out events : List Bool) (u : Nat)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 (v.take L) out
        events u)
    (r : Row) (hr : r ∈ (Tile.Construction.Family.Select.evenData i).rows) (hs : r.s = u)
        (hb : v[L]? = some r.b)
    (hlive : (Tile.Construction.Family.Select.evenData i).keyOf r.t < 4) :
    ∃ j, j < ((Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe).tab p s).length ∧
      out ++ [r.bp] = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) j code.tiles.length 0)) := by
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hFact := prefixEffectFact_even i
  have hE : (encF Sym.E).length = 6 := rfl
  have hflat : (body ++ [Sym.E]).flatMap encF = body.flatMap encF ++ encF Sym.E := by
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hlen : v.length = 1 + ((body.flatMap encF).length + 6) := by
    rw [hv',hflat,List.length_cons,List.length_append,hE]; omega
  have hLv : L = 1 + ((body.flatMap encF).length + 5) := by omega
  have htake : v.take L = true :: (body.flatMap encF ++ (encF Sym.E).take 5) := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.take_succ_cons]
    congr 1
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have hlast : (encF Sym.E)[5]? = some r.b := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.getElem?_cons_succ,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hb
    exact hb
  rw [htake] at hpath
  cases hpath with
  | cons _ _ _ out' events' _ r0 hr0 hs0 hb0 hk0 hrest =>
    have hhead : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 [true] [r0.bp]
        [namedTakeB 3 true r0.bp r0.t] r0.t :=
      .cons 3 true [] [] [] r0.t r0 hr0 hs0 hb0 hk0 (.nil r0.t)
    obtain ⟨hout0,-,hcode0⟩ := hFact.header_reverse r0.t [r0.bp] [namedTakeB 3 true r0.bp r0.t]
        hhead
    obtain ⟨body',used,q',u',o₂,e₁,e₂,hrun,ho,-,hcode',hE5⟩ :=
      select_body_split _ _ _ hFact body ph0 Tile.Construction.Select.Select.Data.q0 r0.t halpha hph
          hcode0
        ((encF Sym.E).take 5) out' events' u hrest
    rw [hfin] at hcode'
    have hx := mem_of_lookupCode hcode'
    have hku : 4 ≤ (Tile.Construction.Family.Select.evenData i).keyOf u :=
      terminal_active _ _ _ (treeOK_even i) (prefixLocalCheck_even i) _ hx rfl 5
        (by rw [hE]; omega) o₂ e₂ u hE5
    have hfull : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB u'
        ((encF Sym.E).take 6) (o₂ ++ [r.bp]) (e₂ ++ [namedTakeB u r.b r.bp r.t]) r.t := by
      have h6 : (encF Sym.E).take 6 = (encF Sym.E).take 5 ++ [r.b] := by
        rw [List.take_add_one,hlast,Option.toList_some]
      rw [h6]
      exact hE5.append (.cons u r.b [] [] [] r.t r hr hs rfl hku (.nil r.t))
    have h6E : (encF Sym.E).take 6 = encF Sym.E := by rw [← hE, List.take_length]
    obtain ⟨hout,-⟩ := hFact.terminal_reverse _ hx rfl 6 (by rw [hE]) r.t _ _ hfull
    rw [h6E] at hout hfull
    -- the end check at this final-phase code: something was taken
    have hend := List.all_eq_true.mp (evenData_selEnd i) _ hx
    have hend' := List.all_eq_true.mp hend false (by simp)
    simp only [Bool.and_eq_true,beq_iff_eq] at hend'
    obtain ⟨hscan,hkey⟩ := hend'
    have hst := scan_eq (evenData_wf i) false hfull (by rw [hscan,hout])
    rw [hst] at hkey
    have htk : (sig q').2.2.2 = true := by
      by_contra hne
      have hne' : (sig q').2.2.2 = false := by simpa using hne
      simp only [hne',Bool.false_eq_true,
        evenData_liveKeys] at hkey
      have : (Tile.Construction.Family.Select.evenData i).keyOf r.t = 0 ∨
          (Tile.Construction.Family.Select.evenData i).keyOf r.t = 1 ∨
          (Tile.Construction.Family.Select.evenData i).keyOf r.t = 2 ∨
              (Tile.Construction.Family.Select.evenData i).keyOf r.t = 3 := by
        omega
      rcases this with h | h | h | h <;> rw [h] at hkey <;> simp at hkey
    have htaken : q'.taken.isSome = true := htk
    -- the semantic run over the whole input, under one schedule
    have hrunE : ARun Tile.Construction.Select.Select.Data.q0 (body ++ [Sym.E]) (body' ++ [Sym.E])
        q'
        (used ++ (liveEntry q' Sym.E Act.skip ++ [])) :=
      hrun.append (.cons q' Sym.E Sym.E q' [] [] q' [] Act.skip rfl (.nil q'))
    have hrender : body ++ [Sym.E] = render cc (selInMarks (p, s)) := (render_eq_rowF _ _).symm
    rw [hrender] at hrunE
    obtain ⟨acts,hscanO⟩ := scanO_of_arun_pairwise hrunE
      (arun_pairwise hrunE (count_render_seg cc p s) rfl)
    have hpass : Tile.Construction.Passes.Out.CarriedWord.selectPass acts
        (render cc (selInMarks (p, s))) =
        some (body' ++ [Sym.E], Tile.Construction.Passes.Out.CarriedWord.selectKey q') := by
      rw [Tile.Construction.Passes.Out.CarriedWord.selectPass,
          show (⟨false, false, false, 0, none⟩ : SState) =
        Tile.Construction.Select.Select.Data.q0 from rfl, hscanO]
      rfl
    rw [Tile.Construction.Passes.Out.CarriedWord.select_pass acts cc p hp.1 hp.2 s] at hpass
    cases hsr : Tile.Construction.Passes.Out.CarriedWord.selRun acts 0 none (cc.tab p s) with
    | none => rw [hsr] at hpass; simp at hpass
    | some x =>
      rw [hsr] at hpass
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpass
      obtain ⟨hw', hk'⟩ := hpass
      have hxs : x.isSome = true := by
        by_contra hn
        simp only [Tile.Construction.Passes.Out.CarriedWord.selectKey, htaken, ↓reduceIte, hn,
            Bool.false_eq_true] at hk'
        exact absurd hk' (by decide)
      obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hxs
      have hj : j < (cc.tab p s).length := by
        rcases Tile.Construction.Passes.Out.CarriedWord.selRun_lt acts 0 none (cc.tab p s) j hsr
            with h | h
        · simp at h
        · omega
      refine ⟨j, hj, ?_⟩
      have hb0 : r0.bp = true := by simpa using hout0
      rw [hb0, ho, ← Tile.Construction.Passes.Out.CarriedWord.selOutMarks_some (p, s) j
          code.tiles.length, hw',
        Tile.Construction.Select.SiteIndex.bits_append]
      simp only [List.cons_append, List.append_assoc, hout]
      rfl

/-- **W5 (SelectPathSemantic).** The live exit of the even SELECT table on the SELECT input
`rowWord dig cb probe p s` of a framed content writes the stage-0 word of that content, with T
on some ordinal `j` of the LIVE segment. -/
theorem select_exit_output_proof {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) (p : ℕ) (s : Fin 4)
    (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s) :
    ∃ j, j < ((Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe).tab p s).length ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) j code.tiles.length 0)) := by
  subst hodd
  obtain ⟨events, hev⟩ := effectPath_of_outputPath namedTakeB exit.trace.path
  have hlive : (Tile.Construction.Family.Select.evenData side).keyOf exit.trace.row.t < 4 := by
    have h := exit.live
    change (Tile.Construction.Family.Select.evenData side).keyOf exit.trace.row.t = _ at h
    rw [h]
    cases exit.key <;> decide
  have hbL : word.bits[exit.column.val]? = some exit.trace.row.b := by
    rw [exit.trace.read_eq]
    exact List.getElem?_eq_getElem exit.column.isLt
  exact path_output code hcode side dig cb probe p s hp hfr word.bits hw exit.column.val
    exit.final _ events _ hev exit.trace.row exit.trace.row_mem exit.trace.source_eq hbL hlive

end Tile.Construction.Select.Output



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Output in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.PrefixEffect in
open Tile.Construction.Encoding.SelectionAutomaton (Act) in
open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO) in
open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks) in
theorem solution :
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid) {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) (p : ℕ) (s : Fin 4)
    (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s),
    ∃ j, j < ((Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe).tab p s).length ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) j code.tiles.length 0)) :=
  @Tile.Construction.Select.Output.select_exit_output_proof
end
