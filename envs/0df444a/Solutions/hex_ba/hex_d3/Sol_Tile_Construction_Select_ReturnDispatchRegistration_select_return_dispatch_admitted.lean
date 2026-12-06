-- Prove2me | solution 1 for Tile.Construction.Select.ReturnDispatchRegistration.select_return_dispatch_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:14:24.394154+00:00
-- url     : https://prove2.me/submissions/b9965b02-b7bd-4a60-b7d3-456b538e2cb2

import Definitions.hex_0b.hex_6e.Def_Tile_Construction_Tower_Ancestry_grp
import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
import Theorems.hex_13.hex_2d.Thm_Tile_Construction_Tower_Outputs_return_take_prior
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Theorems.hex_61.hex_3a.Thm_Tile_Construction_Odd_AlignInventory_star_odd_align_header
import Theorems.hex_20.hex_40.Thm_Tile_Construction_Align_RetainedAlignKey_select_exit_key_align
import Theorems.hex_57.hex_dc.Thm_Tile_Construction_Select_Output_select_exit_output
import Definitions.hex_94.hex_15.Def_Tile_Construction_Return_OrderedMerge_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

theorem qrun_append (s : QState) (u v : List Bool) :
    qrun s (u ++ v) = ((qrun s u).1 ++ (qrun (qrun s u).2 v).1, (qrun (qrun s u).2 v).2) := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih =>
      simp only [List.cons_append, qrun, ih, List.cons_append]

/-- In counter `i`, one digit pair `(β, α)` is written `(β, β)`. -/
theorem pair_table : ∀ i, i < 16 → 1 ≤ i → ∀ β α : Bool,
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) := by
  decide +kernel

theorem pair_step (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) (β α : Bool) :
    qrun (qB i) (bitSym β ++ bitSym α) = (bitSym β ++ bitSym β, qB i) :=
  pair_table i (by omega) hi β α

/-- A separator after counter `i < 15` is copied unmarked and opens counter `i + 1`. -/
theorem sep_table : ∀ i, i < 15 → 1 ≤ i → ∀ m : Bool,
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) := by
  decide +kernel

theorem sep_step (i : Nat) (hi : 1 ≤ i) (hi' : i < 15) (m : Bool) :
    qrun (qB i) (sepSym m) = (sepSym false, qB (i + 1)) :=
  sep_table i hi' hi m

/-- The first separator (read in the `MARK` state) is copied unmarked. -/
theorem mark_step : ∀ m : Bool, qrun qMark (sepSym m) = (sepSym false, qB 1) := by
  decide +kernel

/-- The unmarked separator after counter `15` closes the block. -/
theorem last_step : qrun (qB 15) (sepSym false) = (sepSym false, qBody) := by
  decide +kernel

/-- **One counter is restored**: from the state of counter `i`, any list of
digit pairs is written with every working digit equal to its pristine digit,
and the driver stays in counter `i`. -/
theorem counter_restore (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    ∀ c : List (Bool × Bool), qrun (qB i) (pairsIn c) = (pairsOut c, qB i) := by
  intro c
  induction c with
  | nil => rfl
  | cons p c ih =>
      have hin : pairsIn (p :: c) = (bitSym p.1 ++ bitSym p.2) ++ pairsIn c := by
        simp [pairsIn]
      have hout : pairsOut (p :: c) = (bitSym p.1 ++ bitSym p.1) ++ pairsOut c := by
        simp [pairsOut]
      rw [hin, hout, qrun_append, pair_step i hi hi' p.1 p.2]
      simp only [ih]

/-- Counters `i+1 .. i+k` (each a marked or unmarked separator and a counter),
read from the state of counter `i`, are written restored and unmarked. -/
theorem fields_restore :
    ∀ (fs : List (Bool × List (Bool × Bool))) (i : Nat), 1 ≤ i → i + fs.length ≤ 15 →
      qrun (qB i) (fieldsIn fs) = (fieldsOut fs, qB (i + fs.length)) := by
  intro fs
  induction fs with
  | nil => intro i _ _; rfl
  | cons f fs ih =>
      intro i hi hlen
      simp only [List.length_cons] at hlen
      have hin : fieldsIn (f :: fs) = sepSym f.1 ++ (pairsIn f.2 ++ fieldsIn fs) := by
        simp [fieldsIn]
      have hout : fieldsOut (f :: fs) = sepSym false ++ (pairsOut f.2 ++ fieldsOut fs) := by
        simp [fieldsOut]
      rw [hin, hout, qrun_append, sep_step i hi (by omega) f.1]
      simp only
      rw [qrun_append, counter_restore (i + 1) (by omega) (by omega) f.2]
      simp only
      rw [ih (i + 1) (by omega) (by omega)]
      simp only [List.length_cons]
      refine Prod.ext rfl ?_
      simp only
      congr 1
      omega

/-- **The counter block is restored (`a := b`, marks cleared).**  For every
first counter `c₁` with separator mark `m`, and every fourteen further counters
`fs` (each with its own separator mark), the Q6SER driver entering the block in
the `MARK` state writes the block with every separator unmarked and every
working digit equal to its pristine digit, and leaves it in the `BODY` state.
Widths and digits are arbitrary. -/
theorem counterBlock_restore (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    qrun qMark (sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false) =
      (sepSym false ++ pairsOut c ++ fieldsOut fs ++ sepSym false, qBody) := by
  rw [qrun_append, qrun_append, qrun_append, mark_step m]
  simp only
  rw [counter_restore 1 le_rfl (by omega) c]
  simp only
  rw [fields_restore fs 1 le_rfl (by omega), hfs]
  simp only
  rw [last_step]

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.SourceStateClass
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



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

theorem pfx_cb (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).map pfxSym = cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  | _, [] => rfl
  | i, c :: cs => by
      simp [cbSyms, pfx_cb ss (i + 1) cs, pfxSym, Function.comp_def]

theorem pfx_flags (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).map pfxSym = flagSyms L none none i ms
  | _, [] => rfl
  | i, m :: ms => by simp [flagSyms, pfx_flags L em t (i + 1) ms, pfxSym]

theorem pfx_recs (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).map pfxSym = recsFrom c.restore (pfxMarks mk) r k
  | 0, _ => rfl
  | k + 1, r => by
      simp only [recsFrom, List.map_append, List.map_cons, recSyms, segsOf, segSyms, pfx_flags,
        pfxSym, pfx_recs c mk k (r + 1)]
      rfl

/-- **PFX** (ROUND3 6.3 (a)): the working row is the delivered word with
`a := b` in every counter and every mark except `LIVE` cleared. -/
theorem pfx_pass (c : Content) (mk : Marks) :
    pfxPass (render c mk) = render c.restore (pfxMarks mk) := by
  simp [pfxPass, render, preSyms, postSyms, pfx_cb, pfx_recs, pfxSym, pfxMarks,
    Content.restore, Function.comp_def]

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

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

-- source: Tile.Construction.Transport.RenderFields
section

set_option autoImplicit false

namespace Tile.Construction.Transport.RenderFields

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem RenderedEq.symm {c c' : Content} (h : RenderedEq c c') : RenderedEq c' c := by
  obtain ⟨hn, hd, hcb, hp, ht⟩ := h
  exact ⟨hn.symm, hd.symm, hcb.symm, hp.symm, fun r s h1 h2 => (ht r s h1 (hn ▸ h2)).symm⟩

@[simp] theorem toks_nil : toks [] = [] := rfl

theorem toks_cons (x : Sym) (l : List Sym) : toks (x :: l) = symToks x ++ toks l := by
  simp [toks]

theorem toks_append (l l' : List Sym) : toks (l ++ l') = toks l ++ toks l' := by
  simp [toks, List.flatMap_append]

theorem decode_encF (x : Sym) (l : List Bool) : decode (encF x ++ l) = symToks x ++ decode l := by
  cases x with
  | D x => rfl
  | cnt b a => rfl
  | S st => rfl
  | B st dg => rfl
  | SEG v => rfl
  | flag m em t => cases m <;> rfl
  | P x => rfl
  | E => rfl

theorem decode_bits : ∀ l : List Sym, decode (bits l) = toks l
  | [] => rfl
  | x :: l => by rw [bits_cons, decode_encF, decode_bits l, toks_cons]

/-- Equal bit rows have equal chunk lists. -/
theorem toks_eq_of_bits {l l' : List Sym} (h : bits l = bits l') : toks l = toks l' := by
  rw [← decode_bits l, h, decode_bits]

theorem shape_eq_of_toks {l l' : List Sym} (h : toks l = toks l') : shape l = shape l' := by
  simp only [shape, h]

@[simp] theorem shape_nil : shape [] = [] := rfl

theorem shape_cons (x : Sym) (l : List Sym) :
    shape (x :: l) = (symToks x).map erase ++ shape l := by
  simp [shape, toks_cons]

theorem shape_append (l l' : List Sym) : shape (l ++ l') = shape l ++ shape l' := by
  simp [shape, toks_append]

theorem length_toks (l : List Sym) : (toks l).length = (shape l).length := by
  simp [shape]

theorem shape_cnts : ∀ k : List (Bool × Bool),
    shape (k.map fun x => Sym.cnt x.1 x.2) = pairToks k
  | [] => rfl
  | p :: k => by
      rw [List.map_cons, shape_cons, shape_cnts k]
      rfl

theorem shape_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    shape (cbSyms ss i cb) = cbShape cb
  | _, [] => rfl
  | i, k :: ks => by
      rw [cbSyms, shape_cons, shape_append, shape_cnts, shape_cbSyms ss (i + 1) ks]
      rfl

theorem shape_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    shape (flagSyms L em t i ms) = flagShape ms
  | _, [] => rfl
  | i, m :: ms => by
      rw [flagSyms, shape_cons, shape_flagSyms L em t (i + 1) ms]
      rfl

theorem shape_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) : shape (segSyms c live em t r s) = segShape (c.tab r s) := by
  rw [segSyms, shape_cons, shape_flagSyms]
  rfl

theorem shape_recSyms (c : Content) (mk : Marks) (r : ℕ) :
    shape (recSyms c mk r) = recShape c r := by
  rw [recSyms, shape_cons, segsOf, shape_append, shape_append, shape_append, shape_segSyms,
    shape_segSyms, shape_segSyms, shape_segSyms]
  simp [recShape, symToks, erase]

theorem shape_recsFrom (c : Content) (mk : Marks) : ∀ r k : ℕ,
    shape (recsFrom c mk r k) = recsShape c r k
  | _, 0 => rfl
  | r, k + 1 => by
      rw [recsFrom, shape_append, shape_recSyms, shape_recsFrom c mk (r + 1) k]
      rfl

theorem shape_preSyms (c : Content) (mk : Marks) :
    shape (preSyms c mk) = .D c.dig.1 :: .D c.dig.2 :: (cbShape c.cb ++ [.S false]) := by
  rw [preSyms, shape_append, shape_append, shape_cbSyms]
  rfl

theorem shape_postSyms (c : Content) :
    shape (postSyms c) = .S false :: (c.probe.map Tok.bit ++ [.S false, .E]) := by
  have hp : ∀ l : List Bool, shape (l.map Sym.P) = l.map Tok.bit := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, shape_cons, ih]; rfl
  rw [postSyms, shape_cons, shape_append, hp]
  rfl

/-- **The shape of a render depends on the content only.** -/
theorem shape_render (c : Content) (mk : Marks) : shape (render c mk) = renderShape c := by
  rw [render, shape_append, shape_append, shape_preSyms, shape_cons, shape_recsFrom,
    shape_postSyms]
  simp [renderShape, symToks, erase]

/-- Cancel a run of tokens drawn from one injective family, followed on both sides by a token
outside the family. -/
theorem map_append_cancel {α : Type} (f : α → Tok) (hf : Function.Injective f) (P : Tok → Prop)
    (hP : ∀ a, P (f a)) :
    ∀ (l l' : List α) (Y Y' : List Tok), (∀ t, Y.head? = some t → ¬ P t) →
      (∀ t, Y'.head? = some t → ¬ P t) → l.map f ++ Y = l'.map f ++ Y' → l = l' ∧ Y = Y'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], a :: l', Y, _, hY, _, h => by
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (hP a) (hY (f a) (by simp [h]))
  | a :: l, [], _, Y', _, hY', h => by
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (hP a) (hY' (f a) (by simp [← h]))
  | a :: l, b :: l', Y, Y', hY, hY', h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, h⟩ := h
      obtain ⟨hl, hYY⟩ := map_append_cancel f hf P hP l l' Y Y' hY hY' h
      exact ⟨by rw [hf hab, hl], hYY⟩

theorem pairToks_cancel : ∀ (k k' : List (Bool × Bool)) (Y Y' : List Tok),
    (∀ t, Y.head? = some t → ¬ IsBit t) → (∀ t, Y'.head? = some t → ¬ IsBit t) →
      pairToks k ++ Y = pairToks k' ++ Y' → k = k' ∧ Y = Y'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa [pairToks] using h⟩
  | [], p :: k', Y, _, hY, _, h => by
      simp only [pairToks, List.nil_append, List.cons_append] at h
      exact ((hY (Tok.bit p.1) (by simp [h])) trivial).elim
  | p :: k, [], _, Y', _, hY', h => by
      simp only [pairToks, List.nil_append, List.cons_append] at h
      exact ((hY' (Tok.bit p.1) (by simp [← h])) trivial).elim
  | p :: k, q :: k', Y, Y', hY, hY', h => by
      simp only [pairToks, List.cons_append, List.cons.injEq, Tok.bit.injEq] at h
      obtain ⟨h1, h2, h⟩ := h
      obtain ⟨hk, hYY⟩ := pairToks_cancel k k' Y Y' hY hY' h
      exact ⟨by rw [Prod.ext h1 h2, hk], hYY⟩

theorem head_S_notBit (st : Bool) (Y : List Tok) :
    ∀ t, (Tok.S st :: Y).head? = some t → ¬ IsBit t := by
  intro t ht
  simp only [List.head?_cons, Option.some.injEq] at ht
  subst ht; exact id

/-- `CB` followed by an `S` starts with an `S`. -/
theorem cbShape_append_S (cb : List (List (Bool × Bool))) (Z : List Tok) :
    ∃ Y, cbShape cb ++ (.S false :: Z) = .S false :: Y := by
  cases cb with
  | nil => exact ⟨Z, rfl⟩
  | cons k ks => exact ⟨pairToks k ++ cbShape ks ++ .S false :: Z, by simp [cbShape]⟩

theorem cbShape_cancel : ∀ (cb cb' : List (List (Bool × Bool))) (X X' : List Tok),
    cbShape cb ++ (.S false :: .B false false :: X) = cbShape cb' ++
        (.S false :: .B false false :: X') →
      cb = cb' ∧ X = X'
  | [], [], _, _, h => ⟨rfl, by simpa [cbShape] using h⟩
  | [], k :: ks, X, X', h => by
      exfalso
      simp only [cbShape, List.nil_append, List.cons_append, List.cons.injEq, eq_self_iff_true,
          true_and] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X')
      rw [List.append_assoc, hY] at h
      cases k with
      | nil => simp [pairToks] at h
      | cons p k => simp [pairToks] at h
  | k :: ks, [], X, X', h => by
      exfalso
      simp only [cbShape, List.nil_append, List.cons_append, List.cons.injEq, eq_self_iff_true,
          true_and] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X)
      rw [List.append_assoc, hY] at h
      cases k with
      | nil => simp [pairToks] at h
      | cons p k => simp [pairToks] at h
  | k :: ks, k' :: ks', X, X', h => by
      simp only [cbShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and,
          List.append_assoc] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X)
      obtain ⟨Y', hY'⟩ := cbShape_append_S ks' (.B false false :: X')
      rw [hY, hY'] at h
      obtain ⟨hk, hYY⟩ := pairToks_cancel k k' _ _ (head_S_notBit _ _) (head_S_notBit _ _) h
      rw [← hY, ← hY'] at hYY
      obtain ⟨hks, hX⟩ := cbShape_cancel ks ks' X X' hYY
      exact ⟨by rw [hk, hks], hX⟩

/-- Records followed by an `S` start with a `B` or an `S`, never a flag. -/
theorem recsShape_head (c : Content) (r k : ℕ) (Y : List Tok) :
    ∀ t, (recsShape c r k ++ (.S false :: Y)).head? = some t → ¬ IsF t := by
  intro t ht
  cases k with
  | zero =>
      simp only [recsShape, List.nil_append, List.head?_cons, Option.some.injEq] at ht
      subst ht; exact id
  | succ k =>
      simp only [recsShape, recShape, List.cons_append, List.head?_cons, Option.some.injEq] at ht
      subst ht; exact id

theorem flagShape_cancel (ms ms' : List Mark) (Y Y' : List Tok)
    (hY : ∀ t, Y.head? = some t → ¬ IsF t) (hY' : ∀ t, Y'.head? = some t → ¬ IsF t)
    (h : flagShape ms ++ Y = flagShape ms' ++ Y') : ms = ms' ∧ Y = Y' :=
  map_append_cancel (fun m => Tok.F m false false)
    (fun a b hab => by simpa using hab) IsF (fun _ => trivial) ms ms' Y Y' hY hY' h

theorem segShape_cancel (ms ms' : List Mark) (Y Y' : List Tok)
    (hY : ∀ t, Y.head? = some t → ¬ IsF t) (hY' : ∀ t, Y'.head? = some t → ¬ IsF t)
    (h : segShape ms ++ Y = segShape ms' ++ Y') : ms = ms' ∧ Y = Y' := by
  simp only [segShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and] at h
  exact flagShape_cancel ms ms' Y Y' hY hY' h

theorem segShape_head (ms : List Mark) (Y : List Tok) :
    ∀ t, (segShape ms ++ Y).head? = some t → ¬ IsF t := by
  intro t ht
  simp only [segShape, List.cons_append, List.head?_cons, Option.some.injEq] at ht
  subst ht; exact id

theorem recsShape_cancel {c c' : Content} : ∀ (r k k' : ℕ) (Y Y' : List Tok),
    recsShape c r k ++ (.S false :: Y) = recsShape c' r k' ++ (.S false :: Y') →
      k = k' ∧ (∀ i s, r ≤ i → i < r + k → c.tab i s = c'.tab i s) ∧ Y = Y'
  | _, 0, 0, _, _, h => ⟨rfl, fun _ _ h1 h2 => by omega, by simpa [recsShape] using h⟩
  | _, 0, k' + 1, _, _, h => by simp [recsShape, recShape] at h
  | _, k + 1, 0, _, _, h => by simp [recsShape, recShape] at h
  | r, k + 1, k' + 1, Y, Y', h => by
      simp only [recsShape, recShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and,
        List.append_assoc] at h
      obtain ⟨h0, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h1, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h2, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h3, h⟩ := segShape_cancel _ _ _ _ (recsShape_head _ _ _ _)
        (recsShape_head _ _ _ _) h
      obtain ⟨hk, ht, hY⟩ := recsShape_cancel (r + 1) k k' Y Y' h
      refine ⟨by rw [hk], fun i s hi1 hi2 => ?_, hY⟩
      rcases Nat.lt_or_ge r i with hri | hri
      · exact ht i s (by omega) (by omega)
      · obtain rfl : i = r := by omega
        fin_cases s
        · exact h0
        · exact h1
        · exact h2
        · exact h3

/-- **RenderFields** (`docs/r5-transport-proof.md` §1.7): the bit row of a render determines the
rendered fields of its content, in particular the record count. -/
theorem render_fields_injective (c c' : Content) (mk mk' : Marks)
    (h : bits (render c mk) = bits (render c' mk')) : RenderedEq c c' := by
  have hs := shape_eq_of_toks (toks_eq_of_bits h)
  rw [shape_render, shape_render] at hs
  simp only [renderShape, List.cons.injEq, Tok.D.injEq] at hs
  obtain ⟨hd1, hd2, hs⟩ := hs
  obtain ⟨hcb, hs⟩ := cbShape_cancel _ _ _ _ hs
  obtain ⟨hn, ht, hs⟩ := recsShape_cancel 1 c.n c'.n _ _ hs
  obtain ⟨hp, -⟩ := map_append_cancel Tok.bit (fun a b hab => by simpa using hab) IsBit
    (fun _ => trivial) c.probe c'.probe _ _ (head_S_notBit _ _) (head_S_notBit _ _) hs
  exact ⟨hn, Prod.ext hd1 hd2, hcb, hp, fun r s h1 h2 => ht r s h1 (by omega)⟩

/-- Split a token equation at pieces of equal shape. -/
theorem toks_split {A B A' B' : List Sym} (h : toks (A ++ B) = toks (A' ++ B'))
    (hs : shape A = shape A') : toks A = toks A' ∧ toks B = toks B' := by
  rw [toks_append, toks_append] at h
  exact List.append_inj h (by rw [length_toks, length_toks, hs])

theorem recsFrom_add (c : Content) (mk : Marks) : ∀ (r a b : ℕ),
    recsFrom c mk r (a + b) = recsFrom c mk r a ++ recsFrom c mk (r + a) b
  | r, 0, b => by simp [recsFrom]
  | r, a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by omega, recsFrom_succ, recsFrom_succ,
        recsFrom_add c mk (r + 1) a b, List.append_assoc, show r + 1 + a = r + (a + 1) by omega]

/-- Equal chunk lists of one record under two mark sets give equal chunk lists of each segment. -/
theorem segToks_of_recToks (c : Content) (mk mk' : Marks) (r : ℕ)
    (h : toks (recSyms c mk r) = toks (recSyms c mk' r)) (s : Fin 4) :
    toks (segSyms c mk.live mk.em mk.t r s) = toks (segSyms c mk'.live mk'.em mk'.t r s) := by
  simp only [recSyms, segsOf, toks_cons, List.append_assoc] at h
  have h := (List.append_inj h rfl).2
  have e : ∀ s : Fin 4, shape (segSyms c mk.live mk.em mk.t r s) =
      shape (segSyms c mk'.live mk'.em mk'.t r s) := fun s => by
    rw [shape_segSyms, shape_segSyms]
  obtain ⟨h0, h⟩ := toks_split h (e 0)
  obtain ⟨h1, h⟩ := toks_split h (e 1)
  obtain ⟨h2, h3⟩ := toks_split h (e 2)
  fin_cases s
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- In the LIVE segment, a T mark at ordinal `j` is seen at the same ordinal under the other
marks. -/
theorem flag_t_of_toks {em em' t' : Option ℕ} {L' : Bool} {j : ℕ} :
    ∀ (i : ℕ) (ms : List Mark),
      toks (flagSyms true em (some j) i ms) = toks (flagSyms L' em' t' i ms) →
        i ≤ j → j < i + ms.length → L' = true ∧ t' = some j
  | _, [], _, h1, h2 => by simp at h2; omega
  | i, m :: ms, h, h1, h2 => by
      rw [flagSyms, flagSyms, toks_cons, toks_cons] at h
      obtain ⟨hh, h⟩ := List.append_inj h rfl
      simp only [symToks] at hh
      injection hh with hh _
      injection hh with _ _ ht
      rcases Nat.lt_or_ge i j with hij | hij
      · exact flag_t_of_toks (i + 1) ms h (by omega) (by simp at h2; omega)
      · obtain rfl : i = j := by omega
        have e : (L' && decide (t' = some i)) = true := by simpa using ht.symm
        simpa using e

/-- **RenderMarks, general marks.** If `mk` has LIVE at a real record `lv` and T at an ordinal
of that segment, any `mk'` with the same bit row of the same content has the same LIVE and T. -/
theorem live_t_of_bits {c : Content} {mk mk' : Marks} {lv : ℕ × Fin 4} {j : ℕ}
    (h : bits (render c mk) = bits (render c mk')) (hl : mk.live = some lv) (ht : mk.t = some j)
    (h1 : 1 ≤ lv.1) (h2 : lv.1 ≤ c.n) (h3 : j < (c.tab lv.1 lv.2).length) :
    mk'.live = some lv ∧ mk'.t = some j := by
  have h := toks_eq_of_bits h
  have hsplit : ∀ m : Marks, render c m = (preSyms c m ++ (Sym.B (decide (m.bstar = some 0))
      (decide (m.bdag = some 0)) :: recsFrom c m 1 (lv.1 - 1))) ++
      (recSyms c m lv.1 ++ (recsFrom c m (lv.1 + 1) (c.n - lv.1) ++ postSyms c)) := by
    intro m
    have e : recsFrom c m 1 c.n = recsFrom c m 1 (lv.1 - 1) ++
        (recSyms c m lv.1 ++ recsFrom c m (lv.1 + 1) (c.n - lv.1)) := by
      have := recsFrom_add c m 1 (lv.1 - 1) ((c.n - lv.1) + 1)
      rw [show lv.1 - 1 + ((c.n - lv.1) + 1) = c.n by omega,
        show 1 + (lv.1 - 1) = lv.1 by omega, recsFrom_succ] at this
      exact this
    rw [render, e]
    simp only [List.append_assoc, List.cons_append]
  rw [hsplit, hsplit] at h
  have hA : shape (preSyms c mk ++ (Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) :: recsFrom c mk 1 (lv.1 - 1))) =
      shape (preSyms c mk' ++ (Sym.B (decide (mk'.bstar = some 0))
      (decide (mk'.bdag = some 0)) :: recsFrom c mk' 1 (lv.1 - 1))) := by
    rw [shape_append, shape_append, shape_preSyms, shape_preSyms, shape_cons, shape_cons,
      shape_recsFrom, shape_recsFrom]
    rfl
  obtain ⟨-, h⟩ := toks_split h hA
  obtain ⟨h, -⟩ := toks_split h (by rw [shape_recSyms, shape_recSyms])
  have hseg := segToks_of_recToks c mk mk' lv.1 h lv.2
  rw [segSyms, segSyms, toks_cons, toks_cons] at hseg
  obtain ⟨hh, hseg⟩ := List.append_inj hseg rfl
  simp only [symToks] at hh
  injection hh with hh _
  injection hh with hlv
  have e1 : decide (mk.live = some (lv.1, lv.2)) = true := by simp [hl]
  have hlv' : mk'.live = some lv := by
    rw [hlv] at e1
    simpa using e1
  refine ⟨hlv', ?_⟩
  rw [ht, decide_eq_true (by simp [hl] : mk.live = some (lv.1, lv.2))] at hseg
  exact (flag_t_of_toks 0 _ hseg (Nat.zero_le _) (by omega)).2

/-- **RenderMarks** (`docs/r5-transport-proof.md` §1.7): equal bit rows of two `stage … 0`
renders, with the first side's LIVE record and T ordinal in range, have the same LIVE position and
T ordinal. -/
theorem render_stage_marks {c c' : Content} {lv lv' : ℕ × Fin 4} {j j' : ℕ}
    (h : bits (render c (stage lv j c.n 0)) = bits (render c' (stage lv' j' c'.n 0)))
    (h1 : 1 ≤ lv.1) (h2 : lv.1 ≤ c.n) (h3 : j < (c.tab lv.1 lv.2).length) :
    lv = lv' ∧ j = j' := by
  have hc := render_fields_injective _ _ _ _ h
  rw [← render_congr hc] at h
  have hst : ∀ (l : ℕ × Fin 4) (i m : ℕ), stage l i m 0 =
      ⟨none, some 0, none, some l, some 0, some i⟩ := by
    intro l i m
    simp [stage, cursorMarks]
  obtain ⟨hl, ht⟩ := live_t_of_bits h (by rw [hst]) (by rw [hst]) h1 h2 h3
  rw [hst] at hl ht
  exact ⟨(Option.some.inj hl).symm, (Option.some.inj ht).symm⟩

end Tile.Construction.Transport.RenderFields



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Prefix.StationHandoffTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationHandoffTransition

open Q6serGen Tile.Construction.Prefix.Transition

/-- The typed source adapter commutes with the next-state component of the
numeric generator. The kernel checks each finite control branch once, over the constructor
indices of the generated states (`QState.ofNat`, `QState.ofNat_ctorIdx`); the elaborator never
reduces a branch. -/
theorem sourceState_next (q : QState) (b : Bool) :
    (step (sourceState q) b).2 = sourceState (qdelta q b).2 := by
  have key : ∀ n, n < 447 → ∀ b : Bool,
      (step (sourceState (QState.ofNat n)) b).2 = sourceState (qdelta (QState.ofNat n) b).2 := by
    decide +kernel
  have hlt : q.ctorIdx < 447 := by cases q <;> decide
  have h := key q.ctorIdx hlt b
  rw [QState.ofNat_ctorIdx] at h
  exact h

/-- Full one-step agreement, pairing the existing written-bit theorem with
the next-state bridge required by the inter-station parent bond. -/
theorem sourceState_step (q : QState) (b : Bool) :
    step (sourceState q) b = ((qdelta q b).1, sourceState (qdelta q b).2) := by
  exact Prod.ext (Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit q b)
    (sourceState_next q b)

end Tile.Construction.Prefix.StationHandoffTransition



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

end Spell

theorem launch_data (side : Fin 4) (odd : Bool) :
    (cbpData side odd).launchClass = 5 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).alignStart = 0 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).paceStart = 2 := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold NativeFrame.shift NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

end Tile.Construction.Return.KeyedReturnLinks



end

-- source: Tile.Construction.Prefix.Source
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Source

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace SelectStationRole

end SelectStationRole

namespace SelectReturnRole

end SelectReturnRole

/-- The arbitrary-word structural run agrees with the existing Q6 driver,
using the checked one-step bridge and list induction, without enumerating words. -/
theorem q6Run_sourceState (state : Q6serGen.QState) (word : List Bool) :
    q6Run (Q6serGen.sourceState state) word =
      ((Tile.Construction.Prefix.ReaderWord.qrun state word).1,
          Q6serGen.sourceState (Tile.Construction.Prefix.ReaderWord.qrun state word).2) := by
  induction word generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    simp only [q6Run,Tile.Construction.Prefix.ReaderWord.qrun,
        Tile.Construction.Prefix.StationHandoffTransition.sourceState_step,ih]

namespace ReceiverContext

variable {code : CanonicalTargetCode 2}

end ReceiverContext

namespace AuthSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end AuthSource

namespace SourceTransport

open Tile.Construction.Passes.Out.OutgoingSource

end SourceTransport

end

end Tile.Construction.Prefix.Source



end

-- source: Tile.Construction.Prefix.Encoding
section

set_option autoImplicit false

namespace Tile.Construction.Prefix

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Q6serGen

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

theorem restoreCounter_ne_nil
    {c : List (Bool × Bool)} (h : c ≠ []) : q6RestoreCounter c ≠ [] := by
  cases c with
  | nil => exact (h rfl).elim
  | cons x xs => simp [q6RestoreCounter]

theorem counterFields_length
    (ss : Option Nat) (i : Nat)
    (cs : List (List (Bool × Bool))) :
    (counterFields ss i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [counterFields, ih]

theorem pairsIn_restoreCounter
    (c : List (Bool × Bool)) :
    pairsIn (q6RestoreCounter c) = pairsOut c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
      change
        (bitSym x.1 ++ bitSym x.1) ++ pairsIn (q6RestoreCounter xs) =
          (bitSym x.1 ++ bitSym x.1) ++ pairsOut xs
      rw [ih]

theorem fieldsOut_counterFields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      fieldsOut (counterFields ss i cs) =
        fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
  | _, [] => rfl
  | i, c :: cs => by
      change
        (sepSym false ++ pairsOut c) ++
            fieldsOut (counterFields ss (i + 1) cs) =
          (sepSym false ++ pairsIn (q6RestoreCounter c)) ++
            fieldsIn ((cs.map q6RestoreCounter).map fun c => (false, c))
      rw [pairsIn_restoreCounter c,
        fieldsOut_counterFields ss (i + 1) cs]

theorem bits_cbSyms_fields
    (ss : Option Nat) :
    ∀ (i : Nat) (cs : List (List (Bool × Bool))),
      bits (cbSyms ss i cs) = fieldsIn (counterFields ss i cs)
  | _, [] => rfl
  | i, c :: cs => by
      rw [cbSyms, bits_cons, bits_append, Tile.Construction.Seed.Input.bits_cnts,
        bits_cbSyms_fields ss (i + 1) cs]
      simp [counterFields, fieldsIn, Tile.Construction.Select.Select.encF, sepSym]

theorem pfx_cb_restore
    (ss : Option Nat) (i : Nat)
    (cb : List (List (Bool × Bool))) :
    (cbSyms ss i cb).map pfxSym = cbSyms none i (q6RestoreCB cb) := by
  change
    (cbSyms ss i cb).map pfxSym =
      cbSyms none i (cb.map (List.map fun x => (x.1, x.1)))
  exact pfx_cb ss i cb

theorem qrun_append_eq
    {s s₁ s₂ : QState} {u v u' v' : List Bool}
    (hu : qrun s u = (u', s₁))
    (hv : qrun s₁ v = (v', s₂)) :
    qrun s (u ++ v) = (u' ++ v', s₂) := by
  rw [qrun_append, hu, hv]

theorem counter_input_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]) =
      sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
        fieldsIn (counterFields ss 1 cs) ++ sepSym false := by
  rw [bits_append, bits_cbSyms_fields ss 0 (c₀ :: cs)]
  simp [counterFields, fieldsIn, bits_cons, bits_nil,
    Tile.Construction.Select.Select.encF, sepSym, List.append_assoc]

theorem counter_output_bits
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) :
    sepSym false ++ pairsOut c₀ ++
        fieldsOut (counterFields ss 1 cs) ++ sepSym false =
      bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym) := by
  rw [fieldsOut_counterFields ss 1 cs]
  rw [List.map_append, pfx_cb_restore ss 0 (c₀ :: cs),
    bits_append, Tile.Construction.Seed.Input.bits_cbSyms_none]
  simp [q6RestoreCB, fieldsIn, pairsIn_restoreCounter,
    bits_cons, bits_nil, Tile.Construction.Select.Select.encF, sepSym, pfxSym,
    List.append_assoc]

theorem counter_bits_output
    (ss : Option Nat) (c₀ : List (Bool × Bool))
    (cs : List (List (Bool × Bool))) (hcs : cs.length = 14) :
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
      (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
       qBody) := by
  have hfields : (counterFields ss 1 cs).length = 14 := by
    calc
      (counterFields ss 1 cs).length = cs.length :=
        counterFields_length ss 1 cs
      _ = 14 := hcs
  calc
    qrun qMark (bits (cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false])) =
        qrun qMark
          (sepSym (decide (ss = some 0)) ++ pairsIn c₀ ++
            fieldsIn (counterFields ss 1 cs) ++ sepSym false) := by
      rw [counter_input_bits ss c₀ cs]
    _ = (sepSym false ++ pairsOut c₀ ++
          fieldsOut (counterFields ss 1 cs) ++ sepSym false,
         qBody) :=
      counterBlock_restore (decide (ss = some 0)) c₀
        (counterFields ss 1 cs) hfields
    _ = (bits ((cbSyms ss 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym),
         qBody) := by
      rw [counter_output_bits ss c₀ cs]

theorem header_output : ∀ d₀ d₁ : Bool,
    qrun qInitial (true :: bits [Sym.D d₀, Sym.D d₁]) =
      (true :: bits ([Sym.D d₀, Sym.D d₁].map pfxSym), qMark) := by
  decide +kernel

theorem body_symbol_output
    (x : Sym) (hx : Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (Tile.Construction.Select.Select.encF x) =
      (Tile.Construction.Select.Select.encF (pfxSym x), qBody) := by
  cases x with
  | D b =>
      cases b <;> decide +kernel
  | cnt b a =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | S mark =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | B star dagger =>
      cases star <;> cases dagger <;> decide +kernel
  | SEG live =>
      cases live <;> decide +kernel
  | flag mark em t =>
      cases mark <;> cases em <;> cases t <;> decide +kernel
  | P b =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx
  | E =>
      exfalso
      simpa [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
        Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
            bodySymbolBits] using hx

theorem body_output
    (l : List Sym) (h : ∀ x ∈ l, Tile.Construction.Seed.Input.BodyOK x) :
    qrun qBody (bits l) = (bits (l.map pfxSym), qBody) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      calc
        qrun qBody (bits (x :: l)) =
            qrun qBody (Tile.Construction.Select.Select.encF x ++ bits l) := by
          rw [bits_cons]
        _ = (Tile.Construction.Select.Select.encF (pfxSym x) ++ bits (l.map pfxSym),
             qBody) := by
          rw [qrun_append,
            body_symbol_output x (h x List.mem_cons_self),
            ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
        _ = (bits ((x :: l).map pfxSym), qBody) := by
          rw [List.map_cons, bits_cons]

theorem bodySyms_ok (c : Content) (mk : Marks) :
    ∀ x ∈ bodySyms c mk, Tile.Construction.Seed.Input.BodyOK x := by
  intro x hx
  simp only [bodySyms, List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [Tile.Construction.Seed.Input.BodyOK, Tile.Construction.Seed.Input.toBody,
      Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc, bodySymbolBits]
  · exact Tile.Construction.Seed.Input.recsFrom_body c mk 1 c.n x hx

theorem body_separator_output :
    qrun qBody (sepSym false) =
      (sepSym false, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_bit_output : ∀ b : Bool,
    qrun QState.q_P_15_0_p (bitSym b) =
      (bitSym b, QState.q_P_15_0_p) := by
  decide +kernel

theorem probe_separator_output :
    qrun QState.q_P_15_0_p (sepSym false) =
      (sepSym false, QState.q_E_15_0_p) := by
  decide +kernel

theorem end_output :
    qrun QState.q_E_15_0_p endSym =
      (endSym, QState.q_DONE_15_0_p) := by
  decide +kernel

theorem probeBits_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeBits ds) =
      (probeBits ds, QState.q_P_15_0_p) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds) =
        (bitSym b ++ probeBits ds, QState.q_P_15_0_p)
      rw [qrun_append, probe_bit_output b, ih]

theorem probeTail_output (ds : List Bool) :
    qrun QState.q_P_15_0_p (probeTail ds) =
      (probeTail ds, QState.q_DONE_15_0_p) := by
  unfold probeTail
  rw [qrun_append, qrun_append, probeBits_output,
    probe_separator_output, end_output]

theorem bits_probe (ds : List Bool) :
    bits (ds.map Sym.P) = probeBits ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      rw [List.map_cons, bits_cons, ih]
      simp [probeBits, Tile.Construction.Select.Select.encF, bitSym]

theorem post_bits (c : Content) :
    bits (postSyms c) = sepSym false ++ probeTail c.probe := by
  simp [postSyms, bits_cons, bits_append, bits_probe,
    Tile.Construction.Select.Select.encF, Tile.Construction.Select.Select.enc,
    probeTail, sepSym, endSym, List.append_assoc]

theorem post_map (c : Content) :
    (postSyms c).map pfxSym = postSyms c := by
  simp [postSyms, pfxSym]

theorem post_output (c : Content) :
    qrun qBody (bits (postSyms c)) =
      (bits ((postSyms c).map pfxSym), QState.q_DONE_15_0_p) := by
  calc
    qrun qBody (bits (postSyms c)) =
        qrun qBody (sepSym false ++ probeTail c.probe) := by
      rw [post_bits c]
    _ = (sepSym false ++ probeTail c.probe,
         QState.q_DONE_15_0_p) := by
      rw [qrun_append, body_separator_output, probeTail_output]
    _ = (bits ((postSyms c).map pfxSym),
         QState.q_DONE_15_0_p) := by
      rw [post_map c, post_bits c]

theorem render_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    true :: bits (render c mk) =
      (((true :: bits [Sym.D c.dig.1, Sym.D c.dig.2]) ++
          bits (cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false])) ++
        bits (bodySyms c mk)) ++
      bits (postSyms c) := by
  simp [render, preSyms, bodySyms, hcb, bits_append,
    bits_cons, bits_nil, List.append_assoc]

theorem pfx_bits_split
    (c : Content) (mk : Marks)
    (c₀ : List (Bool × Bool)) (cs : List (List (Bool × Bool)))
    (hcb : c.cb = c₀ :: cs) :
    (((true :: bits ([Sym.D c.dig.1, Sym.D c.dig.2].map pfxSym)) ++
          bits ((cbSyms mk.sstar 0 (c₀ :: cs) ++ [Sym.S false]).map pfxSym)) ++
        bits ((bodySyms c mk).map pfxSym)) ++
      bits ((postSyms c).map pfxSym) =
        true :: bits (render c.restore (pfxMarks mk)) := by
  rw [← pfx_pass c mk]
  simp [pfxPass, render, preSyms, bodySyms, hcb,
    List.map_append, bits_append, bits_cons, bits_nil,
    List.append_assoc]

theorem qrun_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    qrun qInitial (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       QState.q_DONE_15_0_p) := by
  cases hcb : c.cb with
  | nil =>
      simp [hcb] at h15
  | cons c₀ cs =>
      have hcs : cs.length = 14 := by
        rw [hcb] at h15
        simp only [List.length_cons] at h15
        omega
      have hhc :=
        qrun_append_eq
          (header_output c.dig.1 c.dig.2)
          (counter_bits_output mk.sstar c₀ cs hcs)
      have hhcb :=
        qrun_append_eq hhc
          (body_output (bodySyms c mk) (bodySyms_ok c mk))
      have hfull := qrun_append_eq hhcb (post_output c)
      rw [render_bits_split c mk c₀ cs hcb]
      rw [hfull]
      exact congrArg
        (fun w : List Bool => (w, QState.q_DONE_15_0_p))
        (pfx_bits_split c mk c₀ cs hcb)

theorem q6Run_render_pfx
    (c : Content) (mk : Marks) (h15 : c.cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      (true :: bits (render c.restore (pfxMarks mk)),
       Tile.Construction.Prefix.State.State.done) := by
  calc
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (true :: bits (render c mk)) =
      Tile.Construction.Prefix.Source.q6Run
        (Q6serGen.sourceState Q6serGen.qInitial)
        (true :: bits (render c mk)) := by
      rfl
    _ = ((Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
          (true :: bits (render c mk))).1,
         Q6serGen.sourceState
          (Tile.Construction.Prefix.ReaderWord.qrun Q6serGen.qInitial
            (true :: bits (render c mk))).2) :=
      Tile.Construction.Prefix.Source.q6Run_sourceState Q6serGen.qInitial _
    _ = (true :: bits (render c.restore (pfxMarks mk)),
         Tile.Construction.Prefix.State.State.done) := by
      rw [qrun_render_pfx c mk h15]
      rfl

theorem codeContent_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) :
    (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe).restore =
      Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig (q6RestoreCB cb)
          probe := by
  rfl

theorem pfxMarks_selInMarks (p : Nat) (seg : Fin 4) :
    pfxMarks (selInMarks (p, seg)) = selInMarks (p, seg) := by
  rfl

theorem q6Run_rowWord
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : Nat) (seg : Fin 4)
    (h15 : cb.length = 15) :
    Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head
        (Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p seg) =
      (Tile.Construction.Select.Payload.rowWord code hcode dig (q6RestoreCB cb)
         probe p seg,
       Tile.Construction.Prefix.State.State.done) := by
  simpa [Tile.Construction.Select.Payload.rowWord, codeContent_restore,
    pfxMarks_selInMarks] using
    q6Run_render_pfx
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
      (selInMarks (p, seg)) h15

theorem framed_restore
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool)
    (h : Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)) :
    Tile.Construction.Select.Select.Framed
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (q6RestoreCB cb) probe) := by
  change cb.length = 15 ∧ (∀ x ∈ cb, x ≠ []) ∧ probe ≠ [] at h
  change (q6RestoreCB cb).length = 15 ∧
    (∀ x ∈ q6RestoreCB cb, x ≠ []) ∧ probe ≠ []
  rcases h with ⟨hlen, hnonempty, hprobe⟩
  refine ⟨?_, ?_, hprobe⟩
  · simpa [q6RestoreCB] using hlen
  · intro x hx
    change x ∈ cb.map q6RestoreCounter at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact restoreCounter_ne_nil (hnonempty y hy)

theorem width_restore
    (W : Nat) (cb : List (List (Bool × Bool)))
    (h : ∀ x ∈ cb, x.length = W) :
    ∀ x ∈ q6RestoreCB cb, x.length = W := by
  intro x hx
  change x ∈ cb.map q6RestoreCounter at hx
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  calc
    (q6RestoreCounter y).length = y.length := by
      simp [q6RestoreCounter]
    _ = W := h y hy

/-- Q6 restores every working counter digit, clears the non-LIVE marks, and
therefore preserves the SELECT encoding represented by its restored counter
witness. -/
theorem q6Run_head_encodes
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (W : Nat) (v : List Bool) (p : Nat) (seg : Fin 4)
    (h : Tile.Construction.Select.Payload.Encodes code hcode W v p seg) :
    Tile.Construction.Select.Payload.Encodes code hcode W
      (Tile.Construction.Prefix.Source.q6Run Tile.Construction.Prefix.State.State.head v).1 p
          seg := by
  rcases h with
    ⟨hp, dig, cb, probe, hframed, hwidth, rfl⟩
  have h15 : cb.length = 15 := hframed.1
  refine ⟨hp, dig, q6RestoreCB cb, probe, ?_, ?_, ?_⟩
  · exact framed_restore code hcode dig cb probe hframed
  · exact width_restore W cb hwidth
  · simpa using
      congrArg Prod.fst
        (q6Run_rowWord code hcode dig cb probe p seg h15)

end Tile.Construction.Prefix



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Select.Input
section

set_option autoImplicit false

namespace Tile.Construction.Select.Input

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem parent_rank_lt (child parent : history.NonseedOccurrence)
    (href : (raw.parent child).atom.ref = .birth (history.rank parent)) :
    history.rank parent < history.rank child := by
  have h := (raw.parent child).atom.earlier
  rw [href] at h
  exact h

theorem fromReceiver_transfer (ancestry : AuthenticatedAncestry raw)
    {parent child : history.NonseedOccurrence}
    {word word' : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side side' : Fin 4}
        {odd odd' : Bool}
    {frame frame' : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame}
    (hlt : history.rank parent < history.rank child)
    (h : FromReceiver (hcode := hcode) (hseed := hseed) ancestry parent word side odd frame)
    (hw : word = word') (hs : side = side') (ho : odd = odd') (hf : frame = frame') :
    FromReceiver (hcode := hcode) (hseed := hseed) ancestry child word' side' odd' frame' := by
  subst hw hs ho hf
  obtain ⟨src, context, index, hr, rest⟩ := h
  exact ⟨src, context, index, lt_trans hr hlt, rest⟩

/-- Every local SELECT station edge keeps the input word, side, parity and frame. -/
theorem stationEdge_keeps {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame := by
  cases edge with
  | serial word side odd frame => exact ⟨word, side, odd, frame⟩
  | pending refinement => exact ⟨refinement.1, refinement.2.1, refinement.2.2.1,
      refinement.2.2.2.1⟩
  | nextColumn word side odd frame => exact ⟨word, side, odd, frame⟩

/-- **Every registered SELECT station reads its receiver's normalized word.** -/
theorem select_station_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, hlt, hps, word, side, parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf⟩ := stationEdge_keeps edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before oldChoice hps)
          hw hs ho hf

/-- **Every registered SELECT return reads its receiver's normalized word.** -/
theorem select_return_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, hf, -⟩ := edge
        exact fromReceiver_transfer ancestry hlt
          (select_station_input ancestry parent before (some choice) hps) hw hs ho hf
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before choice hps)
          hw hs ho hf

end

end Tile.Construction.Select.Input



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Select.Output
section

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **RootCanon.** A dispatch root whose word is the live exit output of SELECT on the seed-counter
input `rowWord dig (seedCB n) (seedProbe n) p s` renders like `codeContent dig (seedCB n)
(seedProbe n)`, has LIVE `(p, s)`, and its chosen record is the exit's T ordinal. -/
theorem rootContent_of_output (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s)
    (hρ : ρ.word.bits = exit.output) :
    Tile.Construction.Transport.RenderFields.RenderedEq ρ.content
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) ∧
      ρ.live = (p, s) ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) ρ.chosen.val code.tiles.length
            0)) := by
  have hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) :=
    Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  obtain ⟨j, hj, hout⟩ := select_exit_output code hcode exit hodd dig _ _ p s hp hfr hw
  have h := ρ.word_eq
  rw [hρ, hout] at h
  have h' := List.cons.inj h |>.2
  have hc := Tile.Construction.Transport.RenderFields.render_fields_injective _ _ _ _ h'
  obtain ⟨hlv, hjc⟩ := Tile.Construction.Transport.RenderFields.render_stage_marks h' hp.1 hp.2 hj
  refine ⟨hc.symm, hlv.symm, ?_⟩
  rw [hout, hjc]

/-- **RootCanon, consumer form**: such a root is a `CanonicalRoot`. -/
theorem canonicalRoot_of_output (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s)
    (hρ : ρ.word.bits = exit.output) :
    Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ ∧ ρ.live = (p, s) :=
  ⟨⟨dig, (rootContent_of_output code hcode ρ exit hodd dig p s hp hw hρ).1⟩,
    (rootContent_of_output code hcode ρ exit hodd dig p s hp hw hρ).2.1⟩

end Tile.Construction.Select.Output



end

-- source: Tile.Construction.Tower.Ancestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Ancestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.BirthChain

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

section Prefix

variable (raw : RawSkeleton history) (n : ℕ)

variable (T : Tower raw n)

theorem ancT_source (y : (K raw n).hist.NonseedOccurrence) :
    ((ancT raw n T).registration y).source =
      (T.1 ((K raw n).src y) ((K raw n).src_keep y)).source :=
  regT_source raw n T y

end Prefix

end

end Tile.Construction.Tower.Ancestry



end

-- source: Tile.Construction.Tower.Outputs
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Outputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.SenderPrime

open Tile.Construction.Tower.Ancestry Tile.Construction.Tower.BirthChain

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Complete

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end Complete

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

/-- **`S2PriorInputAndTake`** (review the source analysis §5.2): at a SELECT return `final`
registered in the tower, the return is even, its word bits are a pristine row word, and a strictly
earlier TAKE station of the tower is registered with its own birth as choice, the same word, written prefix
plus written bit a prefix of `final.exit.output`, and the same side, parity and frame. -/
theorem selectReturnPriorB (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (final : SelectReturnRole) (lastChoice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hs : (T.1 p hp).source = .selectReturn final lastChoice) :
    final.odd = false ∧
    (∃ (dig : Bool × Bool) (a : ℕ) (s : Fin 4) (_ha : 1 ≤ a ∧ a ≤ code.tiles.length),
      final.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
        a s) ∧
    ∃ (take : history.NonseedOccurrence) (role : SelectStationRole)
      (ht : history.rank take < n),
      history.rank take < history.rank p ∧
      (T.1 take ht).source = .selectStation role (some (.birth (history.rank take))) ∧
      role.IsTake ∧ role.word = final.word ∧
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output ∧
      role.side = final.side ∧ role.odd = final.odd ∧ role.frame = final.frame := by
  have hreg : ((ancT raw n T).registration ((K raw n).occ p hp)).source =
      .selectReturn final lastChoice := by
    rw [ancT_source, reg_congr raw n T ((K raw n).src_occ hp) _ hp]
    exact hs
  -- the receiver whose normalized word the return reads
  obtain ⟨src, context, index, -, hsrc, hwctx, -, hodd, -⟩ :=
    Tile.Construction.Select.Input.select_return_input (ancT raw n T) _ final lastChoice hreg
  have hinv := inv_all (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      (ancT raw n T) src
  rw [hsrc] at hinv
  obtain ⟨-, -, -, dig, a, s, ha, hEnc, hsel, -⟩ := hinv
  have hbits : final.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
      a s := by
    rw [hwctx]; exact hsel
  have hEncF : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      final.word.bits a s := by
    rw [hwctx]
    exact Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits a s hEnc
  refine ⟨hodd, ⟨dig, a, s, ha, hbits⟩, ?_⟩
  -- the TAKE on the prefix history, returned to the tower
  obtain ⟨take', sr, -, hlt, hreg', htake, hw, hpre, hside, ho, hf⟩ :=
    return_take_prior (ancT raw n T) _ final lastChoice hreg hodd _ a s hEncF
  rw [ancT_source, rank_src raw n take'] at hreg'
  rw [rank_src raw n take', rank_src raw n ((K raw n).occ p hp), (K raw n).src_occ hp] at hlt
  exact ⟨(K raw n).src take', sr, (K raw n).src_keep take', hlt, hreg', htake, hw, hpre, hside,
    ho, hf⟩

end Tower

end

end Tile.Construction.Tower.Outputs



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- At a newly registered dispatch occurrence with no choice, the only nontrivial reference
field is its own birth ref. -/
theorem dispatch_none_bound (d : DispatchOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.ChoiceBinding, hs,
          hnone]
  · intro ref h
    rw [hnone] at h
    cases h

/-- **S2**: the root and its prior TAKE/terminal witnesses are one chosen existential package. -/
theorem s2_lift (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (prev p hp).source = .selectReturn before oldChoice)
    (root : Root) (a : DispatchOccurrence)
    (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : a.source = .cbpStation root phase column trace)
    (body : before.extra = false) (last : before.index.val + 1 = before.moves.length)
    (word : root.word.bits = before.exit.output)
    (sender : root.word.sender = before.word.sender)
    (job : root.word.job = before.word.job)
    (version : root.word.version = before.word.version + 1)
    (anchor : root.word.anchor = root.selected)
    (side : root.side = before.side) (parity : root.parity = before.odd)
    (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0)
    (first : a.index.val = 0) (pending : a.choice = none)
    (self : a.ref = .birth (history.rank c))
    (parent : a.parent = .birth (history.rank p))
    (node : (a.position, a.tile) =
      ((history.placement c).position, (history.placement c).tile))
    (selected : SelectedRootBindingPrior prev root) : Admitted raw c prev := by
  apply admit_birth raw c p hp prev hpar (.dispatch a) node
    (dispatch_none_bound a c self pending) trivial parent
  · rw [hprev]
    exact AuthSourceEdge.selectDispatch before oldChoice a root phase column trace piece
      body last word sender job version anchor side parity frame phaseZero columnZero
      first pending
  · intro d hd
    have he : a = d := AuthSource.dispatch.inj hd
    subst d
    change SelectedRootBindingPrior prev a.source.root
    rw [piece]
    exact selected

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- **The root of a terminal return**, constructed from the actual exit output: canonical
(`RenderedEq` form), LIVE `(p, s)`, with every metadata equation of the `selectDispatch` edge. -/
theorem root_of_terminal_output
    (final : SelectReturnRole) (selected : EntryRef)
    (even : final.odd = false) (dig : Bool × Bool) (p : Nat) (s : Fin 4)
    (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (input : final.word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s) :
    ∃ root : Root,
      root.selected = selected ∧ root.word.bits = final.exit.output ∧
      root.word.sender = final.word.sender ∧ root.word.job = final.word.job ∧
      root.word.version = final.word.version + 1 ∧ root.word.anchor = root.selected ∧
      root.side = final.side ∧ root.parity = final.odd ∧ root.frame = final.frame ∧
      Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root ∧ root.live = (p, s) := by
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
    (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
    (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
  have hfr : Tile.Construction.Select.Select.Framed cc :=
    Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  have hwf : cc.WF := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig _
      _
  obtain ⟨j, hj, hout⟩ := Tile.Construction.Select.Output.select_exit_output code hcode
    final.exit even dig (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s hp hfr input
  have hlen : (cc.tab p s).length = cc.n := hwf p s hp.1 hp.2
  have hjn : j < cc.n := by
    change j < (cc.tab p s).length at hj
    rw [hlen] at hj
    exact hj
  let root : Root :=
    { selected := selected
      word := ⟨final.word.sender, selected, final.word.job,
        final.word.version + 1, final.exit.output⟩
      side := final.side
      parity := final.odd
      frame := final.frame
      frame_eq := final.frame_eq
      content := cc
      live := (p, s)
      chosen := ⟨j, hjn⟩
      firstLive := hp.1
      lastLive := hp.2
      framed := hfr
      wellFormed := hwf
      word_eq := hout }
  have hcanon := Tile.Construction.Select.Output.canonicalRoot_of_output code hcode root
    final.exit even dig p s hp input rfl
  exact ⟨root, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcanon.1, hcanon.2⟩

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

/-- **S2, source side, closed**: at an occurrence `c` of rank `n` whose parent `p` is registered
in the tower as a terminal SELECT return `final` (body, last index), there is a dispatch root with
the `selectDispatch` metadata equations, canonical, **and** `SelectedRootBindingPrior` against the
tower (TAKE with self-choice from `Tile.Construction.Tower.Outputs.selectReturnPriorB`).  With
`s2_lift`, the dispatch registration of `c` then needs only the physical first-dispatch
reification. -/
theorem s2_root_binding (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (final : SelectReturnRole) (lastChoice : EntryRef)
    (hprev : (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source = .selectReturn final
        lastChoice)
    (body : final.extra = false) (last : final.index.val + 1 = final.moves.length) :
    ∃ root : Root,
      root.word.bits = final.exit.output ∧ root.word.sender = final.word.sender ∧
      root.word.job = final.word.job ∧ root.word.version = final.word.version + 1 ∧
      root.word.anchor = root.selected ∧ root.side = final.side ∧ root.parity = final.odd ∧
      root.frame = final.frame ∧ Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root ∧
      SelectedRootBindingPrior (Tile.Construction.Tower.BirthStep.prevOf T c hc) root := by
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn final lastChoice := hprev
  obtain ⟨hodd, ⟨dig, a, s, ha, hbits⟩, take, role, ht, hlt, hreg, htake, hw, hpre, hside, ho,
    hf⟩ := Tile.Construction.Tower.Outputs.selectReturnPriorB raw n T p hp' final lastChoice hs
  obtain ⟨root, hsel, hwb, hsender, hjob, hver, hanchor, hsd, hpar, hfr, hcanon, -⟩ :=
    root_of_terminal_output (hcode := hcode) final (.birth (history.rank take)) hodd dig a s ha
      hbits
  refine ⟨root, hwb, hsender, hjob, hver, hanchor, hsd, hpar, hfr, hcanon, ?_⟩
  refine ⟨take, p, role, final, lastChoice, lt_trans hlt hp, hp, hsel, ?_, hprev, htake, hw,
    hpre, hwb, body, last, ?_, hside.trans hsd.symm, ho.trans hpar.symm, hf.trans hfr.symm,
    hsd.symm, hpar.symm, hfr.symm⟩
  · rw [hsel]
    exact hreg
  · rw [hw, hsender]

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Align.RetainedAlignKey
section

set_option autoImplicit false

namespace Tile.Construction.Align.RetainedAlignKey

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Passes.Out.CarriedWord (Sym render selInMarks)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

section Tower

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Source producer on the original Tower registration. The role's actual exit
is preserved; selectReturnPriorB supplies its original parity and pristine input.
Its prior-TAKE package is retained by the installed theorem, but no independent
assumption relating a replacement exit to this return is required. -/
theorem tower_selectReturn_key_align (raw : RawSkeleton history) (n : ℕ)
    (T : Tower raw n) (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hs : (T.1 p hp).source = .selectReturn before oldChoice) :
    before.exit.key = .align := by
  obtain ⟨hodd, ⟨dig, a, s, ha, hbits⟩, hprior⟩ :=
    Tile.Construction.Tower.Outputs.selectReturnPriorB raw n T p hp before oldChoice hs
  exact select_exit_key_align code hcode before.exit hodd dig
    (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
    (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) a s ha
    (Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length) hbits

/-- Exact terminal-return consumer context of SeamLifts.s2_root_binding.
Body and terminal-index hypotheses are accepted unchanged, though key alignment
already holds for every registered SELECT-return role on the same actual exit. -/
theorem retained_selectReturn_key_align (raw : RawSkeleton history) (n : ℕ)
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source =
      .selectReturn before oldChoice)
    (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    before.exit.key = .align := by
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn before oldChoice := hprev
  exact tower_selectReturn_key_align raw n T p hp' before oldChoice hs

end Tower

end Tile.Construction.Align.RetainedAlignKey



end

-- source: Tile.Construction.Odd.AlignHeaderAndEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory

set_option autoImplicit false

namespace Tile.Construction.Odd.InitialDispatchReification

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef cbpData cbpStationOrigin CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece Occurrence)

open Tile.Construction.Transport.TrunkTraces (phaseWord_pos phaseTrace scanColumn)

open Tile.Construction.Select.SeamReification (cbpHeader)

/-- Consume the original table WF certificate. The elbow changes only
slots and sites, so its LU kind, tile evaluator, and luTile are unchanged.
The finite split only exposes the side/parity selectors; it does not
traverse states, rows, stock, or station shapes. -/
theorem cbp_tile_lu (side : Fin 4) (odd : Bool) (row : Row) :
    (cbpData side odd).tile (cbpData side odd).luKind row =
      (cbpData side odd).luTile row.s := by
  have h := (Tile.Construction.Align.Chain.sideTable side odd).wf.tile_lu row
  fin_cases side <;> cases odd <;> exact h

/-- The retained root itself supplies a source occurrence at the first
post-SELECT station. The phaseTrace remains the original installed scan
trace, with no new path or source-word assumption.

This is the dispatch analogue of SeamReification.s1EntryReification.
The ref/parent arguments can later be the actual child/parent birth
references, but this theorem does not establish those bindings. -/
theorem initialDispatchReification (root : Root) (ref parent : EntryRef) :
    ∃ (phase : Fin (root.content.n + 1))
      (column : Fin (root.phaseWord phase.val).bits.length)
      (a : Occurrence),
      phase.val = 0 ∧ column.val = 0 ∧
      a.ref = ref ∧ a.parent = parent ∧
      a.source = SourcePiece.cbpStation root phase column (phaseTrace root phase column) ∧
      a.index.val = 0 ∧ a.choice = none ∧
      (a.position, a.tile) =
        ((root.phaseFrame 0).place (Tile.Checker.TreeStock.pos (-1) 1 1),
          cbpHeader root.side (root.phaseParity 0) (root.phaseStart 0)) := by
  let phase : Fin (root.content.n + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let column : Fin (root.phaseWord phase.val).bits.length :=
    ⟨0, phaseWord_pos root 0⟩
  let trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column := phaseTrace root phase column
  obtain ⟨rest, hslots⟩ := List.head?_eq_some_iff.mp
    (Tile.Construction.Return.KeyedReturnLinks.slots_head root.side (root.phaseParity phase.val)
      trace.row.b trace.row.bp)
  have hlen : 0 < (SourcePiece.cbpStation root phase column trace).moves.length := by
    simp only [SourcePiece.moves, List.length_map]
    rw [hslots]
    exact Nat.zero_lt_succ _
  let a : Occurrence :=
    { ref := ref
      parent := parent
      source := SourcePiece.cbpStation root phase column trace
      index := ⟨0, hlen⟩
      choice := none
      choice_eq := by
        show false = (((cbpData root.side (root.phaseParity phase.val)).slots
          trace.row.b trace.row.bp).take (0 + 1)).any
            (fun slot => decide (slot.2.2 = Tile.Construction.Select.Select.Mode.choice))
        rw [hslots]
        rfl }
  have hs : trace.row.s = root.phaseStart 0 := by
    rw [trace.source_eq]
    simp only [trace, phaseTrace, scanColumn, column, List.take_zero] <;> rfl
  have hmove : a.localMove =
      (Position.translate
        (cbpStationOrigin root.side (root.phaseParity phase.val)
          (root.phaseWord phase.val).bits.length column.val) (Tile.Checker.TreeStock.pos (-1) 1 1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            root.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
            (root.phaseParity phase.val, l))
            ((cbpData root.side (root.phaseParity phase.val)).tile
              (cbpData root.side (root.phaseParity phase.val)).luKind trace.row))) := by
    show (SourcePiece.cbpStation root phase column trace).moves[0]'hlen = _
    rw [List.getElem_eq_iff]
    simp only [SourcePiece.moves]
    rw [hslots]
    rfl
  refine ⟨phase, column, a, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change ((root.phaseFrame 0).place a.localMove.1, a.localMove.2) = _
  rw [hmove, Tile.Construction.Tower.PredCell.cbpStationOrigin_zero, cbp_tile_lu, hs]
  show ((root.phaseFrame 0).place (0 + Tile.Checker.TreeStock.pos (-1) 1 1), _) = _
  rw [zero_add]
  rfl

end Tile.Construction.Odd.InitialDispatchReification

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Select.ReturnDispatchRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.TerminalReturnGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Family.SelectKeyedRoute (Key Port Role sourceFaces spell launchSpell zm zp)

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef NativeFrame StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

open Tile.Construction.Prefix.Source (SelectReturnRole AuthSource)

/-- Only the final two literal head entries are exposed. The front is
the original headPiece front, not a replacement path or a generated table.
The final runs of headStep are two -x, seven -y, then one +z. -/
theorem headPiece_suffix :
    ∃ front : List (Tile.Construction.Passes.Out.BtermLiftJ.Pt ×
        Tile.Construction.Passes.Out.BtermLiftJ.RT),
    Tile.Construction.Passes.Out.BtermLiftJ.headPiece = front ++
      [(((0, 18, -1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
          Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 49)),
       (((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt),
           Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 50))] := by
  exact ⟨Tile.Construction.Passes.Out.BtermLiftJ.headPiece.take 49, rfl⟩

theorem head49_move :
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 0)
      ((0, 18, -1), Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 49)) =
      (pos (-1) 18 (-1), sourceFaces (.head 49)) := by
  rfl

theorem head50_move :
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh 0)
      ((0, 18, 0), Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.head 50)) =
      (pos (-1) 18 0, sourceFaces (.head 50)) := by
  rfl

/-- Every source return body has this exact whole-move suffix. The
parameter m and all of its preceding segments remain symbolic. -/
theorem bodyM_suffix (m : Nat) :
    ∃ front : List (PhysicalMove 3 Port), Tile.Construction.Passes.Out.BtermLiftJ.bodyM m = front ++
      [(pos (-1) 18 (-1), sourceFaces (.head 49)),
       (pos (-1) 18 0, sourceFaces (.head 50))] := by
  obtain ⟨headPrefix, headSuffix⟩ := headPiece_suffix
  refine ⟨Tile.Construction.Passes.Out.BtermLiftJ.tailPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
          (m + 1))) ++
    ((Tile.Construction.Passes.Out.BtermLiftJ.segPiece .first).map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
          (m + 1))) ++
      (Tile.Construction.Passes.Out.BtermLiftJ.segsM m ++ headPrefix.map
        (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
            0)))), ?_⟩
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [headSuffix, List.map_append]
  simp only [List.map_cons, List.map_nil, head49_move, head50_move, List.append_assoc]

theorem suffix_last {α : Type} {l front : List α} {a b : α}
    (suffix : l = front ++ [a, b]) (i : Nat) (last : i + 1 = l.length) :
    (l[i]'(by omega)) = b := by
  subst l
  have hi : i = front.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at last
    omega
  rw [List.getElem_append_right (by omega)]
  have offset : i - front.length = 1 := by omega
  simp only [offset, List.getElem_cons_succ, List.getElem_cons_zero]

theorem suffix_penultimate {α : Type} {l front : List α} {a b : α}
    (suffix : l = front ++ [a, b]) (i : Nat) (last : i + 1 = l.length) :
    0 < i ∧ (l[i - 1]'(by omega)) = a := by
  subst l
  have hi : i = front.length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at last
    omega
  refine ⟨by omega, ?_⟩
  rw [List.getElem_append_right (by omega)]
  have hz : i - 1 - front.length = 0 := by omega
  simp only [hz, List.getElem_cons_zero]

/-- Rendering the exact two-entry source suffix preserves both full tiles.
This does not reconstruct exit.key from any physical tile. -/
theorem return_moves_suffix (before : SelectReturnRole) (body : before.extra = false) :
    ∃ front : List StringMove, before.moves = front ++
      [(pos (-1) 18 (-1), Tile.Construction.Frames.Frozen.tile
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex before.side)
          (GlueLift.liftTile (spell before.side before.odd before.exit.key)
            (sourceFaces (.head 49)))),
       (pos (-1) 18 0, terminalTile before.side before.odd before.exit.key)] := by
  obtain ⟨front, suffix⟩ := bodyM_suffix (before.word.bits.length - 1)
  refine ⟨front.map (fun m => (m.1,
    Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        before.side)
      (GlueLift.liftTile (spell before.side before.odd before.exit.key) m.2))), ?_⟩
  simp only [SelectReturnRole.moves, body, Bool.false_eq_true, if_false,
    CbpExit.returnMoves, suffix, List.map_append, List.map_cons, List.map_nil, terminalTile]

theorem terminal_localMove (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    before.localMove =
      (pos (-1) 18 0, terminalTile before.side before.odd before.exit.key) := by
  obtain ⟨front, suffix⟩ := return_moves_suffix before body
  change (before.moves[before.index.val]'before.index.isLt) = _
  exact suffix_last suffix before.index.val last

/-- Exact position and original whole tile of the actual source role. -/
theorem terminal_node (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    (before.position, before.tile) =
      (before.frame.place (pos (-1) 18 0),
       Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
           before.side)
         (GlueLift.liftTile (spell before.side before.odd before.exit.key)
           (sourceFaces (.head 50)))) := by
  change (before.frame.place before.localMove.1, before.localMove.2) = _
  exact congrArg (fun m : StringMove => (before.frame.place m.1, m.2))
    (terminal_localMove before body last)

theorem terminal_predecessorLocal (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    before.predecessorLocal = pos (-1) 18 (-1) := by
  obtain ⟨front, suffix⟩ := return_moves_suffix before body
  obtain ⟨positive, previous⟩ := suffix_penultimate suffix before.index.val last
  unfold SelectReturnRole.predecessorLocal
  rw [dif_neg (by omega)]
  change (before.moves[before.index.val - 1]'_).1 = _
  rw [previous]

theorem terminal_predecessorPosition (before : SelectReturnRole)
    (body : before.extra = false) (last : before.index.val + 1 = before.moves.length) :
    before.predecessorPosition = before.frame.place (pos (-1) 18 (-1)) := by
  exact congrArg before.frame.place (terminal_predecessorLocal before body last)

/-- Only the four frame definitions and the two vertical directions are
unfolded here; no source roles, rows, stock, or tile states are traversed. -/
theorem turn_vertical (j : Fin 4) (sign : AxisSign) :
    Tile.Construction.Family.OwnedFrame.turnJ j ⟨2, sign⟩ = ⟨2, sign⟩ := by
  fin_cases j <;> cases sign <;> rfl

theorem pullback_vertical (j : Fin 4) (sign : AxisSign) :
    (Tile.Construction.Family.OwnedFrame.turnJ j).symm ⟨2, sign⟩ = ⟨2, sign⟩ := by
  apply (Tile.Construction.Family.OwnedFrame.turnJ j).injective
  rw [Equiv.apply_symm_apply, turn_vertical]

theorem pullback_eq_vertical (j : Fin 4) (sign : AxisSign) (d : Direction 3) :
    (Tile.Construction.Family.OwnedFrame.turnJ j).symm d = ⟨2, sign⟩ ↔ d = ⟨2, sign⟩ := by
  constructor
  · intro h
    exact (Tile.Construction.Family.OwnedFrame.turnJ j).symm.injective
      (h.trans (pullback_vertical j sign).symm)
  · intro h
    rw [h, pullback_vertical]

theorem terminal_input_neighbour (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    nbr before.position zm = before.predecessorPosition := by
  have node := congrArg Prod.fst (terminal_node before body last)
  change before.position = before.frame.place (pos (-1) 18 0) at node
  rw [node, terminal_predecessorPosition before body last]
  calc
    nbr (before.frame.place (pos (-1) 18 0)) zm =
        before.frame.place (nbr (pos (-1) 18 0) zm) := by
      simpa only [turn_vertical] using
        Tile.Construction.Return.KeyedReturnContact.place_nbr before.frame (pos (-1) 18 0) zm
    _ = before.frame.place (pos (-1) 18 (-1)) := by
      apply congrArg before.frame.place
      funext axis
      fin_cases axis <;> rfl

/-- The sole backward nonblank neighbour is the existing source predCell,
hence belongs to the existing Blk. No additional occupancy hypothesis is
introduced here. -/
theorem terminal_input_neighbour_mem_Blk
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
    (before : SelectReturnRole) (choice : EntryRef) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    nbr before.position zm ∈
      (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
        before choice).Blk := by
  rw [terminal_input_neighbour before body last]
  exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) before choice)

theorem head50_faces (d : Direction 3) :
    sourceFaces (.head 50) d =
      if d = zm then some (.headEdge 49) else if d = zp then some .launch else none := by
  rfl

/-- The full frozen-frame tile equation, not merely the existence of a
forward label. Quarter turns preserve the two vertical directions. -/
theorem terminalTile_faces (side : Fin 4) (odd : Bool) (key : Key) (d : Direction 3) :
    terminalTile side odd key d =
      if d = zm then some (inputLabel side odd key)
      else if d = zp then some (launchLabel side odd key) else none := by
  unfold terminalTile
  rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, head50_faces]
  change ((if (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)).symm d = zm
      then some (.headEdge 49)
      else if (Tile.Construction.Family.OwnedFrame.turnJ
              (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)).symm d = zp
        then some .launch else none).map (spell side odd key)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)) = _
  simp only [pullback_eq_vertical (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) .negative
      d,
    pullback_eq_vertical (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) .positive d]
  split_ifs <;> rfl

theorem terminal_faces (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (d : Direction 3) :
    before.tile d =
      if d = zm then some (inputLabel before.side before.odd before.exit.key)
      else if d = zp then some (launchLabel before.side before.odd before.exit.key)
      else none := by
  have tile := congrArg Prod.snd (terminal_node before body last)
  change before.tile = terminalTile before.side before.odd before.exit.key at tile
  rw [tile]
  exact terminalTile_faces before.side before.odd before.exit.key d

theorem terminal_nonblank_faces (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (d : Direction 3) (label : String)
    (face : before.tile d = some label) : d = zm ∨ d = zp := by
  rw [terminal_faces before body last d] at face
  split_ifs at face with hm hp
  · exact Or.inl hm
  · exact Or.inr hp

theorem terminal_launch (before : SelectReturnRole) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) :
    before.tile zp = some (launchLabel before.side before.odd before.exit.key) := by
  rw [terminal_faces before body last zp] <;> rfl

end Tile.Construction.Select.TerminalReturnGeometry

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Family.SelectKeyedRoute (zm zp launchSpell)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Select.TerminalReturnGeometry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The positive actual birth contact can only use the terminal source's
forward +z face. The other nonblank face meets its existing blocked predCell.
The actual tile, direction, and position are retained from birth_contact. -/
theorem actual_child_contact (raw : RawSkeleton history) (n : Nat)
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (prevOf T c hc p hp).source = .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length) :
    (raw.parent c).direction.opposite = zp ∧
      (history.placement c).position = before.frame.place (pos (-1) 18 1) ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      (history.placement c).tile zm = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex before.side)
            (launchSpell before.side false .align)) := by
  obtain ⟨position, stock, positive, fresh⟩ :=
    Tile.Construction.Select.InteriorLift.birth_contact T c hc p hp hpar
  rw [hprev] at position positive fresh
  change (history.placement c).position =
    nbr before.position (raw.parent c).direction.opposite at position
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
    (before.tile (raw.parent c).direction.opposite)
    ((history.placement c).tile (raw.parent c).direction.opposite.opposite) at positive
  obtain ⟨label, parentFace, childFace, _strength⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp positive
  have forward : (raw.parent c).direction.opposite = zp := by
    rcases terminal_nonblank_faces before body terminal
      (raw.parent c).direction.opposite label parentFace with backward | forward
    · exfalso
      apply fresh
      rw [position, backward]
      exact terminal_input_neighbour_mem_Blk before oldChoice body terminal
    · exact forward
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn before oldChoice := hprev
  have even : before.odd = false :=
    (Tile.Construction.Tower.Outputs.selectReturnPriorB raw n T p hp' before oldChoice hs).1
  have align := Tile.Construction.Align.RetainedAlignKey.retained_selectReturn_key_align
    raw n T c hc p hp before oldChoice hprev body terminal
  have labelEq : label = launchLabel before.side before.odd before.exit.key := by
    rw [forward] at parentFace
    exact Option.some.inj (parentFace.symm.trans (terminal_launch before body terminal))
  have face : (history.placement c).tile zm = some (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex before.side)
          (launchSpell before.side false .align)) := by
    rw [forward] at childFace
    change (history.placement c).tile zm = some label at childFace
    simpa only [labelEq, launchLabel, even, align] using childFace
  have place : (history.placement c).position =
      before.frame.place (pos (-1) 18 1) := by
    have node := congrArg Prod.fst (terminal_node before body terminal)
    change before.position = before.frame.place (pos (-1) 18 0) at node
    rw [position, forward, node]
    calc
      nbr (before.frame.place (pos (-1) 18 0)) zp =
          before.frame.place (nbr (pos (-1) 18 0) zp) := by
        simpa only [turn_vertical] using
          Tile.Construction.Return.KeyedReturnContact.place_nbr before.frame (pos (-1) 18 0) zp
      _ = before.frame.place (pos (-1) 18 1) := by
        apply congrArg before.frame.place
        funext axis
        fin_cases axis <;> rfl
  exact ⟨forward, place, stock, face⟩

/-- The complete node of the actual child, using only the original raw
parent, registered terminal return, and actual Tower birth assumptions.
The whole-U* inverse is applied to the tile supplied by birth_contact. -/
theorem actual_child_node (raw : RawSkeleton history) (n : Nat)
    (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (prevOf T c hc p hp).source = .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length) :
    ((history.placement c).position, (history.placement c).tile) =
      (before.frame.place (pos (-1) 18 1),
        Tile.Construction.Select.SeamReification.cbpHeader before.side true 0) := by
  obtain ⟨_direction, position, stock, face⟩ :=
    actual_child_contact raw n T c hc p hp hpar before oldChoice hprev body terminal
  exact Prod.ext position
    (Tile.Construction.Odd.AlignInventory.star_odd_align_header before.side
      (history.placement c).tile stock face)

end

end Tile.Construction.Select.ReturnDispatchRegistration

set_option autoImplicit false

namespace Tile.Construction.Select.ReturnDispatchRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Select.SeamReification (cbpHeader)

/-- Every root's phase zero starts at the existing ALIGN start state.
This consumes the installed symbolic launch-data theorem; it does not
scan states, rows, or stock. -/
theorem initial_phaseStart_zero (root : Root) : root.phaseStart 0 = 0 := by
  change ((Tile.Construction.Align.Chain.sideTable root.side (root.phaseParity 0)).phaseStart
    root.chosen.val 0).val = 0
  simp only [Tile.Construction.Select.Select.BFTable.phaseStart, Nat.zero_le, if_true,
    Tile.Construction.Select.Select.BFTable.alignS]
  exact (Tile.Construction.Return.KeyedReturnLinks.launch_data root.side (root.phaseParity 0)).2.1

/-- The first dispatch LU is one z-step beyond the terminal return node,
in the original return's coordinates. No history fact is needed here. -/
theorem initial_phaseFrame_place (root : Root) :
    (root.phaseFrame 0).place (pos (-1) 1 1) =
      root.frame.place (pos (-1) 18 1) := by
  change (root.frame.shift (pos 0 17 0)).place (pos (-1) 1 1) = _
  calc
    (root.frame.shift (pos 0 17 0)).place (pos (-1) 1 1) =
        root.frame.place (pos 0 17 0 + pos (-1) 1 1) :=
      Tile.Construction.Return.KeyedReturnLinks.shift_place _ _ _
    _ = root.frame.place (pos (-1) 18 1) := by
      congr 1
      funext axis
      fin_cases axis <;> rfl

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- S2 admission from the original corrected-tower and terminal-return
hypotheses. The actual child node is proved internally in this module.
The root, its prior binding, and its first occurrence are constructed
internally and kept in the same existential package throughout. -/
theorem select_return_dispatch_admitted_proof
    (raw : RawSkeleton history) (n : ℕ) (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source =
      .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length) :
    Tile.Construction.Select.SeamLifts.Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c
        hc) := by
  have hchild :
      ((history.placement c).position, (history.placement c).tile) =
        (before.frame.place (pos (-1) 18 1), cbpHeader before.side true 0) :=
    actual_child_node raw n T c hc p hp hpar before oldChoice hprev body terminal
  have hp' : history.rank p < n := hc ▸ hp
  have hs : (T.1 p hp').source = .selectReturn before oldChoice := hprev
  have hodd : before.odd = false :=
    (Tile.Construction.Tower.Outputs.selectReturnPriorB raw n T p hp' before oldChoice hs).1
  obtain ⟨root, hword, hsender, hjob, hversion, hanchor, hside, hparity, hframe,
      _hcanonical, hselected⟩ :=
    Tile.Construction.Select.SeamLifts.s2_root_binding raw n T c hc p hp before oldChoice hprev body
        terminal
  have hphaseParity : root.phaseParity 0 = true := by
    change Bool.not root.parity = true
    rw [hparity, hodd]
    decide
  obtain ⟨phase, column, a, hphase, hcolumn, hself, hparent, hpiece, hfirst, hpending,
      hmove⟩ :=
    Tile.Construction.Odd.InitialDispatchReification.initialDispatchReification root
      (.birth (history.rank c)) (.birth (history.rank p))
  have hnode : (a.position, a.tile) =
      ((history.placement c).position, (history.placement c).tile) := by
    calc
      (a.position, a.tile) =
          ((root.phaseFrame 0).place (pos (-1) 1 1),
            cbpHeader root.side (root.phaseParity 0) (root.phaseStart 0)) := hmove
      _ = (before.frame.place (pos (-1) 18 1), cbpHeader before.side true 0) := by
        rw [initial_phaseFrame_place, hframe, hphaseParity, initial_phaseStart_zero, hside]
      _ = ((history.placement c).position, (history.placement c).tile) := hchild.symm
  exact Tile.Construction.Select.SeamLifts.s2_lift raw c p hp
      (Tile.Construction.Tower.BirthStep.prevOf T c hc) hpar
    before oldChoice hprev root a phase column
    (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase column) hpiece body terminal
    hword hsender hjob hversion hanchor hside hparity hframe hphase hcolumn
    hfirst hpending hself hparent hnode hselected

end

end Tile.Construction.Select.ReturnDispatchRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.ReturnDispatchRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.TreeStock (pos) in
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile) in
open Tile.Construction.Family.SelectKeyedRoute (Key Port Role sourceFaces spell launchSpell zm zp) in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef NativeFrame StringMove) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit) in
open Tile.Construction.Prefix.Source (SelectReturnRole AuthSource) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Family.SelectKeyedRoute (zm zp launchSpell) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef) in
open Tile.Construction.Select.TerminalReturnGeometry in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Select.SeamReification (cbpHeader) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ) (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (before : SelectReturnRole) (oldChoice : EntryRef)
    (hprev : (Tile.Construction.Tower.BirthStep.prevOf T c hc p hp).source =
      .selectReturn before oldChoice)
    (body : before.extra = false)
    (terminal : before.index.val + 1 = before.moves.length),
    Tile.Construction.Select.SeamLifts.Admitted raw c (Tile.Construction.Tower.BirthStep.prevOf T c
        hc) :=
  @Tile.Construction.Select.ReturnDispatchRegistration.select_return_dispatch_admitted_proof
end
