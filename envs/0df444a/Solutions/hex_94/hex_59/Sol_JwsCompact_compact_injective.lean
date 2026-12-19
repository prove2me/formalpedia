-- Prove2me | solution 1 for JwsCompact.compact_injective
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:54:45.412933+00:00
-- url     : https://prove2.me/submissions/392f595d-7ac9-4af8-87a1-407cafddd04d

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

theorem aux_sym_val (n : ℕ) : (sym n).val = n % 64 := by simp [sym, Fin.ofNat]
theorem aux_byteOf_val (n : ℕ) : (byteOf n).val = n % 256 := by simp [byteOf, Fin.ofNat]

theorem aux_symOf_charOf : ∀ i : Fin 64, symOf (charOf i) = some i := by decide

theorem aux_charOf_symOf {c : Char} {i : Fin 64} (h : symOf c = some i) : charOf i = c := by
  unfold symOf at h
  have := List.find?_some h
  simpa using this

theorem aux_symsOf_map : ∀ l : List (Fin 64), symsOf (l.map charOf) = some l
  | [] => rfl
  | i :: l => by simp [symsOf, aux_symsOf_map l, aux_symOf_charOf]

theorem aux_map_symsOf : ∀ (s : List Char) (l : List (Fin 64)), symsOf s = some l → l.map charOf = s
  | [], l, h => by simp [symsOf] at h; subst h; rfl
  | c :: cs, l, h => by
      simp only [symsOf] at h
      cases hs : symOf c with
      | none => simp [hs] at h
      | some i =>
        cases ht : symsOf cs with
        | none => simp [hs, ht] at h
        | some t =>
          simp [hs, ht] at h
          subst h
          simp [aux_charOf_symOf hs, aux_map_symsOf cs t ht]

theorem aux_decode_encodeSyms : ∀ bs : List Byte, decodeSyms (encodeSyms bs) = some bs
  | [] => rfl
  | [a] => by
      have := a.isLt
      simp only [encodeSyms, decodeSyms, aux_sym_val]
      rw [if_pos (by omega)]
      congr 2
      apply Fin.ext
      simp only [aux_byteOf_val]
      omega
  | [a, b] => by
      have := a.isLt
      have := b.isLt
      simp only [encodeSyms, decodeSyms, aux_sym_val]
      rw [if_pos (by omega)]
      congr 1
      simp only [List.cons.injEq, and_true]
      constructor
      · apply Fin.ext; simp only [aux_byteOf_val]; omega
      · apply Fin.ext; simp only [aux_byteOf_val]; omega
  | a :: b :: c :: rest => by
      have := a.isLt
      have := b.isLt
      have := c.isLt
      simp only [encodeSyms, decodeSyms, aux_decode_encodeSyms rest, aux_sym_val, Option.map_some]
      congr 1
      simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · apply Fin.ext; simp only [aux_byteOf_val]; omega
      · apply Fin.ext; simp only [aux_byteOf_val]; omega
      · apply Fin.ext; simp only [aux_byteOf_val]; omega

theorem aux_encode_decodeSyms : ∀ (ss : List (Fin 64)) (bs : List Byte),
    decodeSyms ss = some bs → encodeSyms bs = ss
  | [], bs, h => by simp [decodeSyms] at h; subst h; rfl
  | [w], bs, h => by simp [decodeSyms] at h
  | [w, x], bs, h => by
      simp only [decodeSyms] at h
      split_ifs at h with hx
      · simp at h; subst h
        have := w.isLt
        have := x.isLt
        simp only [encodeSyms]
        congr 1 <;> [skip; congr 1]
        all_goals (apply Fin.ext; simp only [aux_sym_val, aux_byteOf_val]; omega)
  | [w, x, y], bs, h => by
      simp only [decodeSyms] at h
      split_ifs at h with hy
      · simp at h; subst h
        have := w.isLt
        have := x.isLt
        have := y.isLt
        simp only [encodeSyms]
        simp only [List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_⟩
        all_goals (apply Fin.ext; simp only [aux_sym_val, aux_byteOf_val]; omega)
  | w :: x :: y :: z :: rest, bs, h => by
      simp only [decodeSyms] at h
      cases hr : decodeSyms rest with
      | none => simp [hr] at h
      | some r =>
        simp [hr] at h
        subst h
        have := w.isLt
        have := x.isLt
        have := y.isLt
        have := z.isLt
        simp only [encodeSyms, aux_encode_decodeSyms rest r hr]
        simp only [List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩
        all_goals (apply Fin.ext; simp only [aux_sym_val, aux_byteOf_val]; omega)

theorem aux_symsOf_length : ∀ (s : List Char) (l : List (Fin 64)), symsOf s = some l → l.length = s.length
  | [], l, h => by simp [symsOf] at h; subst h; rfl
  | c :: cs, l, h => by
      simp only [symsOf] at h
      cases hs : symOf c with
      | none => simp [hs] at h
      | some i =>
        cases ht : symsOf cs with
        | none => simp [hs, ht] at h
        | some t =>
          simp [hs, ht] at h
          subst h
          simp [aux_symsOf_length cs t ht]

theorem aux_decodeSyms_mod_one : ∀ l : List (Fin 64), l.length % 4 = 1 → decodeSyms l = none
  | [], h => by simp at h
  | [_], _ => rfl
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | w :: x :: y :: z :: rest, h => by
      simp only [decodeSyms]
      rw [aux_decodeSyms_mod_one rest (by simp at h; omega)]
      rfl

theorem aux_mem_encode {bs : List Byte} {c : Char} (h : c ∈ encode bs) :
    c ∈ alphabet ∧ c ≠ '.' ∧ c ≠ '=' := by
  have key : ∀ i : Fin 64, charOf i ∈ alphabet ∧ charOf i ≠ '.' ∧ charOf i ≠ '=' := by decide
  simp only [encode, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h
  exact key i

theorem aux_inj_dot : ∀ (l1 l2 r1 r2 : List Char), (∀ c ∈ l1, c ≠ '.') → (∀ c ∈ l2, c ≠ '.') →
    l1 ++ '.' :: r1 = l2 ++ '.' :: r2 → l1 = l2 ∧ r1 = r2
  | [], [], r1, r2, _, _, h => by simpa using h
  | [], c :: l2, r1, r2, _, h2, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (h2 c (by simp))
  | c :: l1, [], r1, r2, h1, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (h1 c (by simp))
  | c :: l1, d :: l2, r1, r2, h1, h2, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h'⟩ := h
      have := aux_inj_dot l1 l2 r1 r2 (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h'
      exact ⟨by rw [this.1], this.2⟩

theorem aux_takeWhile : ∀ (l r : List Char), (∀ c ∈ l, c ≠ '.') →
    (l ++ '.' :: r).takeWhile (· != '.') = l
  | [], r, _ => by simp
  | c :: l, r, h => by
      have hc : (c != '.') = true := by simpa using h c (by simp)
      simp [hc, aux_takeWhile l r (fun x hx => h x (by simp [hx]))]

theorem aux_dropWhile : ∀ (l r : List Char), (∀ c ∈ l, c ≠ '.') →
    (l ++ '.' :: r).dropWhile (· != '.') = '.' :: r
  | [], r, _ => by simp
  | c :: l, r, h => by
      have hc : (c != '.') = true := by simpa using h c (by simp)
      simp [hc, aux_dropWhile l r (fun x hx => h x (by simp [hx]))]

theorem aux_main_decode_encode (bs : List Byte) : decode (encode bs) = some bs := by
  simp [decode, encode, aux_symsOf_map, aux_decode_encodeSyms]

theorem aux_main_encode_decode (s : List Char) (bs : List Byte) (h : decode s = some bs) :
    encode bs = s := by
  unfold decode at h
  cases hs : symsOf s with
  | none => simp [hs] at h
  | some l =>
    simp [hs] at h
    unfold encode
    rw [aux_encode_decodeSyms l bs h]
    exact aux_map_symsOf s l hs

theorem aux_main_decode_length_mod_four (s : List Char) (h : s.length % 4 = 1) : decode s = none := by
  unfold decode
  cases hs : symsOf s with
  | none => rfl
  | some l =>
    simp only [Option.bind_some]
    exact aux_decodeSyms_mod_one l (by rw [aux_symsOf_length s l hs]; exact h)

theorem aux_main_encode_chars (bs : List Byte) :
    ∀ c ∈ encode bs, c ∈ alphabet ∧ c ≠ '.' ∧ c ≠ '=' := fun _ hc => aux_mem_encode hc

theorem aux_main_noncanonical_example :
    decode ['Q', 'R'] = none ∧ decode ['Q', 'Q'] = some [65] ∧ encode [65] = ['Q', 'Q'] := by
  decide

theorem aux_main_signingInput_injective (h p h' p' : List Byte)
    (e : signingInput h p = signingInput h' p') : h = h' ∧ p = p' := by
  unfold signingInput at e
  have := aux_inj_dot _ _ _ _ (fun c hc => (aux_mem_encode hc).2.1)
    (fun c hc => (aux_mem_encode hc).2.1) e
  have hh := aux_main_decode_encode h
  have hp := aux_main_decode_encode p
  rw [this.1] at hh
  rw [this.2] at hp
  rw [aux_main_decode_encode] at hh hp
  simp at hh hp
  exact ⟨hh.symm, hp.symm⟩

theorem aux_main_parse_compact (h p s : List Byte) : parse (compact h p s) = some (h, p, s) := by
  have e : compact h p s = encode h ++ '.' :: (encode p ++ '.' :: encode s) := by
    simp [compact, signingInput]
  have hh : ∀ c ∈ encode h, c ≠ '.' := fun c hc => (aux_mem_encode hc).2.1
  have hp : ∀ c ∈ encode p, c ≠ '.' := fun c hc => (aux_mem_encode hc).2.1
  rw [e]
  simp only [parse, aux_dropWhile _ _ hh, aux_takeWhile _ _ hh, aux_dropWhile _ _ hp,
    aux_takeWhile _ _ hp, aux_main_decode_encode]
  rfl

theorem aux_main_compact_of_parse (t : List Char) (h p s : List Byte) (e : parse t = some (h, p, s)) :
    compact h p s = t := by
  unfold parse at e
  have h1 := List.takeWhile_append_dropWhile (p := (· != '.')) (l := t)
  generalize t.dropWhile (· != '.') = u at e h1
  cases u with
  | nil => simp at e
  | cons c rest1 =>
    by_cases hc : c = '.'
    · subst hc
      simp only at e
      have h2 := List.takeWhile_append_dropWhile (p := (· != '.')) (l := rest1)
      generalize rest1.dropWhile (· != '.') = v at e h2
      cases v with
      | nil => simp at e
      | cons d rest2 =>
        by_cases hd : d = '.'
        · subst hd
          cases ha : decode (t.takeWhile (· != '.')) with
          | none => simp [ha] at e
          | some a =>
            cases hb : decode (rest1.takeWhile (· != '.')) with
            | none => simp [ha, hb] at e
            | some b =>
              cases hc' : decode rest2 with
              | none => simp [ha, hb, hc'] at e
              | some c' =>
                simp [ha, hb, hc'] at e
                obtain ⟨rfl, rfl, rfl⟩ := e
                have ea := aux_main_encode_decode _ _ ha
                have eb := aux_main_encode_decode _ _ hb
                have ec := aux_main_encode_decode _ _ hc'
                have : compact a b c' = t.takeWhile (· != '.') ++ '.' :: (rest1.takeWhile (· != '.') ++ '.' :: rest2) := by
                  simp [compact, signingInput, ea, eb, ec]
                have h2' : rest1.takeWhile (· != '.') ++ '.' :: rest2 = rest1 := h2
                have h1' : t.takeWhile (· != '.') ++ '.' :: rest1 = t := h1
                rw [this, h2', h1']
        · simp [hd] at e
    · simp [hc] at e

theorem aux_main_compact_injective (h p s h' p' s' : List Byte)
    (e : compact h p s = compact h' p' s') : h = h' ∧ p = p' ∧ s = s' := by
  have := aux_main_parse_compact h p s
  rw [e, aux_main_parse_compact] at this
  simpa using this.symm

end JwsCompact

open JwsCompact

theorem solution (h p s h' p' s' : List Byte)
    (e : compact h p s = compact h' p' s') : h = h' ∧ p = p' ∧ s = s' :=
  JwsCompact.aux_main_compact_injective h p s h' p' s' e
