-- Prove2me | solution 1 for Tile.Construction.Intake.ProspectiveWordCoupling.prospective_chosen_decoded
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:55:54.529009+00:00
-- url     : https://prove2.me/submissions/580595c7-3643-414f-9bf0-7f9e6449713b

import Theorems.hex_57.hex_dc.Thm_Tile_Construction_Select_Output_select_exit_output
import Theorems.hex_f6.hex_98.Thm_Tile_Construction_Transport_SenderCommit_take_commit
import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.SiteIndex
section

set_option autoImplicit false

namespace Tile.Construction.Select.SiteIndex

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem flagSyms_get (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms : List Mark) (j : ℕ), (flagSyms L em t i ms)[j]? =
      ms[j]?.map fun m => Sym.flag m (L && decide (em = some (i + j)))
          (L && decide (t = some (i + j)))
  | _, [], _ => by simp [flagSyms]
  | i, m :: ms, 0 => by simp [flagSyms]
  | i, m :: ms, j + 1 => by
      rw [flagSyms, List.getElem?_cons_succ, flagSyms_get L em t (i + 1) ms j,
        List.getElem?_cons_succ]
      simp only [show i + 1 + j = i + (j + 1) by omega]

/-- Bit `6j + q` of a row of six-bit symbols is bit `q` of symbol `j`. -/
theorem bits_get6 : ∀ (l : List Sym), (∀ x ∈ l, (encF x).length = 6) →
    ∀ (j q : ℕ), q < 6 → (bits l)[6 * j + q]? = l[j]?.bind fun x => (encF x)[q]?
  | [], _, j, q, _ => by simp
  | x :: l, h, 0, q, hq => by
      rw [bits_cons, List.getElem?_append_left (by rw [h x (by simp)]; omega)]
      simp
  | x :: l, h, j + 1, q, hq => by
      rw [bits_cons, List.getElem?_append_right (by rw [h x (by simp)]; omega), h x (by simp)]
      rw [show 6 * (j + 1) + q - 6 = 6 * j + q by omega,
        bits_get6 l (fun y hy => h y (by simp [hy])) j q hq]
      simp

theorem flagSyms_six (L : Bool) (em t : Option ℕ) (i : ℕ) (ms : List Mark) :
    ∀ x ∈ flagSyms L em t i ms, (encF x).length = 6 := by
  induction ms generalizing i with
  | nil => simp [flagSyms]
  | cons m ms ih =>
      intro x hx
      rw [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact ih (i + 1) x hx

theorem recsFrom_split (c : Content) (mk : Marks) :
    ∀ (k a l : ℕ), recsFrom c mk a (k + l) = recsFrom c mk a k ++ recsFrom c mk (a + k) l
  | 0, a, l => by simp [recsFrom]
  | k + 1, a, l => by
      rw [show k + 1 + l = (k + l) + 1 by omega, recsFrom, recsFrom_split c mk k (a + 1) l,
        recsFrom]
      simp [show a + 1 + k = a + (k + 1) by omega]

/-- The segments of a record before segment `s`, and the ones after. -/
theorem segsOf_split (c : Content) (hwf : c.WF) (live : Option (ℕ × Fin 4)) (em t : Option ℕ)
    (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4) :
    ∃ X Y, segsOf c live em t r = X ++ segSyms c live em t r s ++ Y ∧
      (bits X).length = s.val * (6 + 6 * c.n) := by
  have hl : ∀ s', (bits (segSyms c live em t r s')).length = 6 + 6 * c.n := fun s' => by
    rw [len_segSyms, hwf r s' hr.1 hr.2]
  fin_cases s
  · exact ⟨[], segSyms c live em t r 1 ++ segSyms c live em t r 2 ++ segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp⟩
  · exact ⟨segSyms c live em t r 0, segSyms c live em t r 2 ++ segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp [hl]⟩
  · exact ⟨segSyms c live em t r 0 ++ segSyms c live em t r 1, segSyms c live em t r 3,
      by simp [segsOf, List.append_assoc], by simp [bits_append, hl]; ring⟩
  · exact ⟨segSyms c live em t r 0 ++ segSyms c live em t r 1 ++ segSyms c live em t r 2, [],
      by simp [segsOf, List.append_assoc], by simp [bits_append, hl]; ring⟩

/-- The word around the flags of segment `s` of record `r`. -/
theorem render_split (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4) :
    ∃ A R, render c mk = A ++ flagSyms (decide (mk.live = some (r, s))) mk.em mk.t 0 (c.tab r s) ++
        R ∧
      (bits A).length = 126 + 180 * w + (r - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) := by
  obtain ⟨X, Y, hXY, hX⟩ := segsOf_split c hwf mk.live mk.em mk.t r hr s
  have hsplit : recsFrom c mk 1 c.n =
      recsFrom c mk 1 (r - 1) ++ (recSyms c mk r ++ recsFrom c mk (r + 1) (c.n - r)) := by
    have h1 := recsFrom_split c mk (r - 1) 1 (c.n - r + 1)
    rw [show r - 1 + (c.n - r + 1) = c.n by omega, show 1 + (r - 1) = r by omega] at h1
    rw [h1, recsFrom]
  refine ⟨preSyms c mk ++ [Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))] ++
      recsFrom c mk 1 (r - 1) ++ [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))] ++
      X ++ [Sym.SEG (decide (mk.live = some (r, s)))],
    Y ++ recsFrom c mk (r + 1) (c.n - r) ++ postSyms c, ?_, ?_⟩
  · rw [render, hsplit, recSyms, hXY, segSyms]
    simp [List.append_assoc]
  · simp only [bits_append, List.length_append, hX,
      len_recsFrom c hwf mk (r - 1) 1 le_rfl (by omega), preSyms,
      len_cbSyms mk.sstar w 0 c.cb hw, hcb]
    simp [bits, encF, enc]
    ring

/-- **The site formula on the word.**  Bit `siteBit n w k` of the station row is the T mark
of flag site `k = 4n(r-1) + ns + j`. -/
theorem written_site (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (r : ℕ) (hr : 1 ≤ r ∧ r ≤ c.n) (s : Fin 4)
    (j : ℕ) (hj : j < c.n) :
    (true :: bits (render c mk))[Tile.Construction.Select.Sites.siteBit c.n w
        (4 * c.n * (r - 1) + c.n * s.val + j)]? =
      some (decide (mk.live = some (r, s)) && decide (mk.t = some j)) := by
  obtain ⟨A, R, hAR, hA⟩ := render_split c hwf w hcb hw mk r hr s
  have hn : 0 < c.n := by omega
  have hs := s.isLt
  have hk1 : (4 * c.n * (r - 1) + c.n * s.val + j) / c.n = 4 * (r - 1) + s.val := by
    rw [show 4 * c.n * (r - 1) + c.n * s.val + j = j + c.n * (4 * (r - 1) + s.val) by ring,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  have hk2 : (4 * c.n * (r - 1) + c.n * s.val + j) / (4 * c.n) = r - 1 := by
    rw [show 4 * c.n * (r - 1) + c.n * s.val + j = (c.n * s.val + j) + 4 * c.n * (r - 1) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
  have hpos : Tile.Construction.Select.Sites.siteBit c.n w (4 * c.n * (r - 1) + c.n * s.val + j) =
      (bits A).length + (6 * j + 4) + 1 := by
    unfold Tile.Construction.Select.Sites.siteBit
    rw [hk1, hk2, hA]
    ring
  rw [hpos, List.getElem?_cons_succ, hAR, bits_append, bits_append,
    List.getElem?_append_left (by
      rw [List.length_append, len_flagSyms, hwf r s hr.1 hr.2]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    bits_get6 _ (flagSyms_six _ _ _ _ _) j 4 (by norm_num), flagSyms_get]
  have hjl : j < (c.tab r s).length := by rw [hwf r s hr.1 hr.2]; exact hj
  rw [List.getElem?_eq_getElem hjl]
  simp [encF, enc]

end Tile.Construction.Select.SiteIndex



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

-- source: Tile.Construction.Transport.WitnessTransport
section

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

end Tile.Construction.Transport.WitnessTransport



end

-- source: Tile.Construction.Select.Trace
section

set_option autoImplicit false

namespace Tile.Construction.Select.Trace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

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

/-- The written prefix of a station has its column's length. -/
theorem writtenPrefix_length (r : SelectStationRole) :
    r.trace.writtenPrefix.length = r.column.val := by
  rw [r.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt r.column.isLt)]

end

end Tile.Construction.Select.Trace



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

end Tile.Construction.Select.Output



end

-- source: Tile.Construction.Transport.SenderCommit
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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

/-- The positional candidate of site `k` is the record `k % n + 1`. -/
theorem cand_eq_recTile {n : Nat} (hn : n = code.tiles.length) (d : Fin 4) {k : Nat}
    (hk : k < Tile.Construction.Select.Sites.siteCount n) {t : TileType 2 (GluePort code.Label)}
    (h : Tile.Construction.Select.Sites.cand code n d k = some t) :
    ∃ hr : 1 ≤ k % n + 1 ∧ k % n + 1 ≤ code.tiles.length,
      t = Tile.Construction.Select.CarriedWordSelection.recTile code (k % n + 1) hr := by
  subst hn
  have hn0 : 0 < code.tiles.length := by
    rcases Nat.eq_zero_or_pos code.tiles.length with h0 | h0
    · rw [h0] at hk; simp [Tile.Construction.Select.Sites.siteCount] at hk
    · exact h0
  have hmod : k % code.tiles.length < code.tiles.length := Nat.mod_lt _ hn0
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  unfold Tile.Construction.Select.Sites.cand at h
  rw [if_pos hk, List.getElem?_eq_getElem hmod] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [← h]
  unfold Tile.Construction.Select.CarriedWordSelection.recTile
      Tile.Construction.Encoding.SideEncoder.tileAt
  simp only [Nat.add_sub_cancel]

end

end Tile.Construction.Transport.SenderCommit



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

/-- The pristine counters have the native width. -/
theorem seedCB_widths (n : ℕ) :
    ∀ x ∈ Tile.Construction.Seed.MacroSeedWord.seedCB n, x.length =
        (Tile.Construction.Model.Scale.widths n).1 := by
  intro x hx
  simp only [Tile.Construction.Seed.MacroSeedWord.seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-- `Framed` does not read the digits. -/
theorem framed_seed (dig : Bool × Bool) :
    Tile.Construction.Select.Select.Framed
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) := by
  have h := Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **ChosenTie.** If the stage-0 word of the root (`stage (p, s) j n 0`) reads `true` at the site
bit of site `k`, then `k % n = j`: the T mark sits at ordinal `j` of the LIVE segment and the
written bit at site `k` is set iff `k`'s record, side and ordinal are `(p, s, j)`. -/
theorem chosen_of_site (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (j k : ℕ)
    (hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length)
    (hbit : (true :: bits (render
      (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
        (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
      (stage (p, s) j code.tiles.length 0)))[Tile.Construction.Select.Sites.siteBit
          code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 k]? = some true) :
    k % code.tiles.length = j := by
  set n := code.tiles.length with hn
  set c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (Tile.Construction.Seed.MacroSeedWord.seedProbe n) with hc
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hk; simp [Tile.Construction.Select.Sites.siteCount] at hk
    · exact h0
  set a := k / n / 4 with ha
  set b := k / n % 4 with hb
  set j' := k % n with hj'
  have h1 : k = n * (k / n) + j' := (Nat.div_add_mod k n).symm
  have h2 : k / n = 4 * a + b := (Nat.div_add_mod (k / n) 4).symm
  have h3 : k / (4 * n) = a := by
    rw [ha, Nat.div_div_eq_div_mul, mul_comm]
  have hb4 : b < 4 := Nat.mod_lt _ (by norm_num)
  have hjn : j' < n := Nat.mod_lt _ hn0
  have han : a < n := by
    rw [← h3]
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    unfold Tile.Construction.Select.Sites.siteCount at hk
    calc k < 4 * n * n := hk
      _ = n * (4 * n) := by ring
  have hkey : 4 * n * (a + 1 - 1) + n * (⟨b, hb4⟩ : Fin 4).val + j' = k := by
    simp only [Nat.add_sub_cancel]
    rw [h1, h2]; ring
  have hW := Tile.Construction.Select.SiteIndex.written_site c
      (Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode _ _ _)
    (Tile.Construction.Model.Scale.widths n).1 (framed_seed (code := code) (hcode := hcode) dig).1
    (seedCB_widths n) (stage (p, s) j n 0) (a + 1) ⟨by omega, by
      show a + 1 ≤ code.tiles.length; omega⟩ ⟨b, hb4⟩ j' hjn
  have hcn : c.n = n := rfl
  rw [hcn, hkey, hbit] at hW
  have hW' := Option.some.inj hW
  have ht : (stage (p, s) j n 0).t = some j := by
    simp [stage, Tile.Construction.Passes.Out.CarriedWord.cursorMarks]
  rw [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ht] at hW'
  exact (Option.some.inj hW'.2).symm

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Intake.SourceSelection
section

set_option autoImplicit false

namespace Tile.Construction.Intake.SourceSelection

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root)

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

/-- The TAKE writes `1`. -/
theorem take_bp (role : SelectStationRole) (htake : role.IsTake) : role.trace.row.bp = true := by
  have h := htake.2
  unfold Tile.Construction.Select.PrefixEffect.namedTakeB at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

end

end Tile.Construction.Intake.SourceSelection



end

-- source: Tile.Construction.Intake.ProspectiveWordCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveWordCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The selected record is decoded in the same final state, as a consequence
of the actual TAKE. No decoded-value premise is added to SourceSelection. -/
theorem prospective_chosen_decoded_proof (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    ∃ hp : 1 ≤ sel.root.chosen.val+1 ∧ sel.root.chosen.val+1≤code.tiles.length,
      alpha.1 x=some (Tile.Construction.Select.CarriedWordSelection.recTile code
          (sel.root.chosen.val+1) hp) := by
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
    ⟨sel.hp,sel.dig,Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
      Tile.Construction.Transport.SenderPrime.framed_seed sel.dig,
          Tile.Construction.Transport.SenderPrime.seedCB_widths code.tiles.length,sel.input⟩
  obtain ⟨ctx,hw,hs,hf,k,hk,t,hcol,hcand,hmem,w,hback⟩ :=
    Tile.Construction.Transport.SenderCommit.take_commit cert.ancestry sel.take_reg sel.is_take
        sel.even hEnc
  have hrecv : ctx.receiver=x := by
    calc
      ctx.receiver=ctx.selectWord.sender := rfl
      _=sel.role.word.sender := (congrArg WordVersion.sender hw).symm
      _=sel.context.receiver := by rw [sel.word_eq]; rfl
      _=x := sel.receiver_eq
  obtain ⟨-, -, hout⟩ := Tile.Construction.Select.Output.rootContent_of_output code hcode
    sel.root sel.exit sel.even sel.dig sel.p sel.s sel.hp sel.input sel.root_word
  have hbit : sel.exit.output[sel.role.column.val]?=some true := by
    obtain ⟨tl,htl⟩ := sel.exit_prefix
    rw [←htl,
        List.getElem?_append_left (by simp [Tile.Construction.Select.Trace.writtenPrefix_length]),
      List.getElem?_append_right (by rw [Tile.Construction.Select.Trace.writtenPrefix_length]),
      Tile.Construction.Select.Trace.writtenPrefix_length,Nat.sub_self,
      Tile.Construction.Intake.SourceSelection.take_bp sel.role sel.is_take]
    rfl
  have htie : k%code.tiles.length=sel.root.chosen.val := by
    apply Tile.Construction.Transport.SenderPrime.chosen_of_site sel.dig sel.p sel.s
        sel.root.chosen.val k hk
    rw [←hout,←hcol]
    exact hbit
  obtain ⟨hb,ht⟩ := Tile.Construction.Transport.SenderCommit.cand_eq_recTile
    (code := code) rfl (2+ctx.side) hk hcand
  have hd := w.represented_eq
  rw [cert.decode_eq,hrecv,ht] at hd
  refine ⟨by omega,?_⟩
  simpa only [Tile.Construction.Select.CarriedWordSelection.recTile,
      Tile.Construction.Encoding.SideEncoder.tileAt,htie] using hd

end

end Tile.Construction.Intake.ProspectiveWordCoupling



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.ProspectiveWordCoupling in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u),
    ∃ hp : 1 ≤ sel.root.chosen.val+1 ∧ sel.root.chosen.val+1≤code.tiles.length,
      alpha.1 x=some (Tile.Construction.Select.CarriedWordSelection.recTile code
          (sel.root.chosen.val+1) hp) :=
  @Tile.Construction.Intake.ProspectiveWordCoupling.prospective_chosen_decoded_proof
end
