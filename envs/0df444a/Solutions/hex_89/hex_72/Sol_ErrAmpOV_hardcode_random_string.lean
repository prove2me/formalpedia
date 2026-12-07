-- Prove2me | solution 1 for ErrAmpOV.hardcode_random_string
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:03:33.228926+00:00
-- url     : https://prove2.me/submissions/196bc1c0-fab1-4543-b7bc-5bcbebb6d771

import Mathlib
import Definitions.hex_ad.hex_cf.Def_ErrAmpOV_SizeDecides
import Definitions.hex_ce.hex_61.Def_ErrAmpOV_ZPDecides

set_option autoImplicit false

namespace ErrAmpOV.HRSLib

def V {ι : Type} (x : ι → Bool) (gs : List (Gate ι)) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) []

lemma V_append {ι : Type} (x : ι → Bool) (gs : List (Gate ι)) (g : Gate ι) :
    V x (gs ++ [g]) = V x gs ++ [g.eval x (V x gs)] := by
  simp [V, List.foldl_append]

lemma values_eq {ι : Type} (C : Circuit ι) (x : ι → Bool) : C.values x = V x C.gates := rfl

variable {ι : Type} {p : ℕ}

def sw (r : Fin p → Bool) : Wire (ι ⊕ Fin p) → Wire ι
  | .inp (.inl i) => .inp i
  | .inp (.inr j) => .gate (if r j then 1 else 0)
  | .gate k => .gate (k + 2)

def sg (r : Fin p → Bool) : Gate (ι ⊕ Fin p) → Gate ι
  | .const b => .const b
  | .not a => .not (sw r a)
  | .and a b => .and (sw r a) (sw r b)
  | .or a b => .or (sw r a) (sw r b)

lemma sw_read (r : Fin p → Bool) (x : ι → Bool) (vals : List Bool) (w : Wire (ι ⊕ Fin p)) :
    (sw r w).read x (false :: true :: vals) = w.read (Sum.elim x r) vals := by
  rcases w with (i | j) | k
  · simp [sw, Wire.read]
  · by_cases h : r j <;> simp [sw, Wire.read, h]
  · simp only [sw, Wire.read]
    simp

lemma sg_eval (r : Fin p → Bool) (x : ι → Bool) (vals : List Bool) (g : Gate (ι ⊕ Fin p)) :
    (sg r g).eval x (false :: true :: vals) = g.eval (Sum.elim x r) vals := by
  rcases g with b | a | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [sg, Gate.eval, sw_read]

lemma V_hard (r : Fin p → Bool) (x : ι → Bool) (gs : List (Gate (ι ⊕ Fin p))) :
    V x ([Gate.const false, Gate.const true] ++ gs.map (sg r)) =
      [false, true] ++ V (Sum.elim x r) gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [V, Gate.eval]
  | append_singleton gs g ih =>
    rw [List.map_append, ← List.append_assoc, List.map_singleton, V_append, ih, V_append]
    simp only [List.cons_append, List.nil_append, sg_eval]

theorem main {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool) (δ S : ℝ)
    (h : ZPDecides δ S f) (hδ : (2 : ℝ) ^ Fintype.card ι * δ < 1) :
    SizeDecides (S + 2) f := by
  classical
  obtain ⟨p, C, hS, hz, hgood⟩ := h
  -- bad sets
  set B : (ι → Bool) → Finset (Fin p → Bool) := fun x =>
    Finset.univ.filter (fun r => C.eval (Sum.elim x r) ≠ [false, f x]) with hB
  have hBx : ∀ x, ((B x).card : ℝ) ≤ δ * 2 ^ p := by
    intro x
    have h1 := hgood x
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p → Bool)))
      (fun r => C.eval (Sum.elim x r) = [false, f x])
    have hcard : (Finset.univ : Finset (Fin p → Bool)).card = 2 ^ p := by
      simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard] at hsum
    have : ((Finset.univ.filter (fun r : Fin p → Bool => C.eval (Sum.elim x r) = [false, f x])).card : ℝ)
        + ((B x).card : ℝ) = 2 ^ p := by
      rw [hB]; exact_mod_cast hsum
    linarith
  have hU : ((Finset.univ.biUnion B).card : ℝ) < 2 ^ p := by
    calc ((Finset.univ.biUnion B).card : ℝ) ≤ ∑ x : ι → Bool, ((B x).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _x : ι → Bool, δ * 2 ^ p := Finset.sum_le_sum (fun x _ => hBx x)
      _ = (2 : ℝ) ^ Fintype.card ι * δ * 2 ^ p := by
          simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]; ring
      _ < 1 * 2 ^ p := by gcongr
      _ = 2 ^ p := one_mul _
  have hex : ∃ r : Fin p → Bool, r ∉ Finset.univ.biUnion B := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin p → Bool)) ⊆ Finset.univ.biUnion B := fun r _ => hcon r
    have h2 := Finset.card_le_card this
    have hcard : (Finset.univ : Finset (Fin p → Bool)).card = 2 ^ p := by
      simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard] at h2
    have : (2 : ℝ) ^ p ≤ ((Finset.univ.biUnion B).card : ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨r, hr⟩ := hex
  have hall : ∀ x, C.eval (Sum.elim x r) = [false, f x] := by
    intro x
    by_contra hne
    apply hr
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨x, by simp [hB, hne]⟩
  -- shape of outputs
  have h0 := hall (fun _ => false)
  unfold Circuit.eval at h0
  obtain ⟨w0, w1, hout⟩ : ∃ w0 w1, C.outs = [w0, w1] := by
    match hm : C.outs, h0 with
    | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
    | [], h0 => simp [hm] at h0
    | [_], h0 => simp [hm] at h0
    | _ :: _ :: _ :: _, h0 => simp [hm] at h0
  refine ⟨⟨[Gate.const false, Gate.const true] ++ C.gates.map (sg r), [sw r w1]⟩, ?_, ?_⟩
  · simp only [Circuit.size, List.length_append, List.length_map]
    simp only [Circuit.size] at hS
    push_cast; simp; linarith
  · intro x
    have hx := hall x
    unfold Circuit.eval at hx ⊢
    rw [hout] at hx
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hx
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [values_eq, V_hard]
    simp only [List.cons_append, List.nil_append]
    rw [sw_read]
    exact hx.2.1

end ErrAmpOV.HRSLib

open ErrAmpOV in
theorem solution {ι : Type} [Fintype ι] (f : (ι → Bool) → Bool) (δ S : ℝ)
    (h : ZPDecides δ S f) (hδ : (2 : ℝ) ^ Fintype.card ι * δ < 1) :
    SizeDecides (S + 2) f :=
  ErrAmpOV.HRSLib.main f δ S h hδ
