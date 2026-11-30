-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cert.flow_certificate_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:27:30.213255+00:00
-- url     : https://prove2.me/submissions/71e10f77-e544-4d03-8b0f-7f11e273d767

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (N Src : Finset V) (hcover : ∀ v, v ∈ N ∨ v ∈ Src) (hdisj : Disjoint N Src)
    (b : V → ℕ) (L Cd t : ℝ) (hCt : 0 < Cd * t) :
    -- in the auxiliary network (original arcs plus an arc v → sink of capacity L b(v)/(Cd t)
    -- for every remaining vertex v ∈ N), a cut whose sink side Y contains the sink and no source
    -- has capacity f(X) + w(N \ X), where X is the set of remaining vertices on the sink side ...
    (∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (∀ v ∈ Src, (Sum.inl v : V ⊕ Unit) ∉ Y) →
      ((arcs.disjSum N).sum fun a =>
        if Sum.elim (fun e => (Sum.inl (tl e) : V ⊕ Unit)) (fun v => (Sum.inl v : V ⊕ Unit)) a ∉ Y ∧
           Sum.elim (fun e => (Sum.inl (hd e) : V ⊕ Unit)) (fun _ => (Sum.inr () : V ⊕ Unit)) a ∈ Y
        then Sum.elim c (fun v => L * b v / (Cd * t)) a else 0) =
      (arcs.sum fun e =>
          if tl e ∉ N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) ∧
             hd e ∈ N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) then c e else 0) +
        (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∉ Y).sum fun v => L * b v / (Cd * t)) ∧
    -- ... so every such cut has capacity at least the total demand iff inequality (2) holds
    ((∀ X ⊆ N, L * (X.sum fun v => (b v : ℝ)) ≤
        Cd * t * arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ↔
      ∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (∀ v ∈ Src, (Sum.inl v : V ⊕ Unit) ∉ Y) →
        (N.sum fun v => L * b v / (Cd * t)) ≤
          (arcs.disjSum N).sum fun a =>
            if Sum.elim (fun e => (Sum.inl (tl e) : V ⊕ Unit)) (fun v => (Sum.inl v : V ⊕ Unit)) a ∉ Y ∧
               Sum.elim (fun e => (Sum.inl (hd e) : V ⊕ Unit)) (fun _ => (Sum.inr () : V ⊕ Unit)) a ∈ Y
            then Sum.elim c (fun v => L * b v / (Cd * t)) a else 0) := by
  -- the cut identity
  have hid : ∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (∀ v ∈ Src, (Sum.inl v : V ⊕ Unit) ∉ Y) →
      ((arcs.disjSum N).sum fun a =>
        if Sum.elim (fun e => (Sum.inl (tl e) : V ⊕ Unit)) (fun v => (Sum.inl v : V ⊕ Unit)) a ∉ Y ∧
           Sum.elim (fun e => (Sum.inl (hd e) : V ⊕ Unit)) (fun _ => (Sum.inr () : V ⊕ Unit)) a ∈ Y
        then Sum.elim c (fun v => L * b v / (Cd * t)) a else 0) =
      (arcs.sum fun e =>
          if tl e ∉ N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) ∧
             hd e ∈ N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) then c e else 0) +
        (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∉ Y).sum fun v => L * b v / (Cd * t) := by
    intro Y hsink hsrc
    have hmem : ∀ v, ((Sum.inl v : V ⊕ Unit) ∈ Y ↔ v ∈ N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y)) := by
      intro v
      rw [mem_filter]
      constructor
      · intro h
        refine ⟨?_, h⟩
        rcases hcover v with hv | hv
        · exact hv
        · exact absurd h (hsrc v hv)
      · exact fun h => h.2
    rw [sum_disjSum]
    congr 1
    · refine sum_congr rfl fun e _ => ?_
      have h1 := hmem (tl e)
      have h2 := hmem (hd e)
      simp only [Sum.elim_inl, ← h1, ← h2]
      exact if_congr Iff.rfl rfl rfl
    · rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      simp only [Sum.elim_inr, hsink, and_true]
  refine ⟨hid, ?_⟩
  -- weights
  have hw : ∀ X : Finset V, (X.sum fun v => L * b v / (Cd * t)) =
      L * (X.sum fun v => (b v : ℝ)) / (Cd * t) := by
    intro X
    rw [← sum_div, mul_sum]
  constructor
  · intro h2 Y hsink hsrc
    rw [hid Y hsink hsrc]
    set X := N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) with hXdef
    have hsplit := sum_filter_add_sum_filter_not N (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y)
      (fun v => L * b v / (Cd * t))
    rw [← hsplit]
    have hX := h2 X (filter_subset _ _)
    have : (X.sum fun v => L * b v / (Cd * t)) ≤
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0 := by
      rw [hw, div_le_iff₀ hCt]
      linarith
    linarith
  · intro hcut X hX
    set Y : Finset (V ⊕ Unit) := X.image Sum.inl ∪ {Sum.inr ()} with hYdef
    have hsink : Sum.inr () ∈ Y := by simp [hYdef]
    have hinl : ∀ v, ((Sum.inl v : V ⊕ Unit) ∈ Y ↔ v ∈ X) := by
      intro v; simp [hYdef]
    have hsrc : ∀ v ∈ Src, (Sum.inl v : V ⊕ Unit) ∉ Y := by
      intro v hv hvY
      rw [hinl] at hvY
      exact disjoint_left.mp hdisj (hX hvY) hv
    have h := hcut Y hsink hsrc
    rw [hid Y hsink hsrc] at h
    have hf1 : N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) = X := by
      ext v
      rw [mem_filter, hinl]
      exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
    have hf2 : N.filter (fun v => (Sum.inl v : V ⊕ Unit) ∉ Y) = N.filter (fun v => v ∉ X) := by
      apply filter_congr
      intro v _
      rw [hinl]
    rw [hf1, hf2] at h
    have hsplit := sum_filter_add_sum_filter_not N (fun v => v ∈ X) (fun v => L * b v / (Cd * t))
    have hfX : N.filter (fun v => v ∈ X) = X := by
      ext v; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
    rw [hfX] at hsplit
    have : (X.sum fun v => L * b v / (Cd * t)) ≤
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0 := by linarith
    rw [hw, div_le_iff₀ hCt] at this
    linarith
