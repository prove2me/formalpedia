-- Prove2me | solution 1 for UnequalHuffman.NPC.suppression
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:01:32.119429+00:00
-- url     : https://prove2.me/submissions/caefc92d-1e36-47be-8bed-021c2d19babd

import Mathlib
import Definitions.hex_a5.hex_bb.Def_UnequalHuffman_NPC_Coding

open FuchsThesis.Coding UnequalHuffman.NPC

namespace UnequalHuffmanSuppressionAux

theorem ext_head {v x : List Bool} (a : Bool) (h : v <+: x) (hl : v.length < x.length) :
    v ++ [a] <+: x ∨ v ++ [!a] <+: x := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hl
  | cons b t =>
    cases a <;> cases b <;> simp [List.prefix_append_right_inj]

theorem affected_eq {v x : List Bool} {a : Bool} (h : v ++ [a] <+: x) :
    ∃ s, x = v ++ [a] ++ s ∧ x.drop (v.length + 1) = s := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s, rfl, by simp⟩

theorem suppress_inst {m : ℕ} (C : Fin m → List Bool) (hC : IsInstantaneous C)
    (v : List Bool) (a : Bool) (hv : IsOneChildVertex C v a) :
    IsInstantaneous (suppress C v a) := by
  obtain ⟨_, hna⟩ := hv
  intro i j hij
  simp only [suppress]
  by_cases hi : v ++ [a] <+: C i <;> by_cases hj : v ++ [a] <+: C j <;> simp only [hi, hj, if_true, if_false]
  · obtain ⟨s, hs, hd⟩ := affected_eq hi
    obtain ⟨t, ht, he⟩ := affected_eq hj
    rw [hd, he, List.prefix_append_right_inj]
    intro hst
    apply hC i j hij
    rw [hs, ht]
    exact (List.prefix_append_right_inj _).2 hst
  · obtain ⟨s, hs, hd⟩ := affected_eq hi
    rw [hd]
    intro hp
    have hvj : v <+: C j := (List.prefix_append v s).trans hp
    rcases Nat.lt_or_ge v.length (C j).length with hl | hl
    · rcases ext_head a hvj hl with h | h
      · exact hj h
      · exact hna ⟨j, h⟩
    · have heq : C j = v := (hvj.eq_of_length (le_antisymm hvj.length_le hl)).symm
      apply hC j i (Ne.symm hij)
      rw [heq, hs]
      exact List.prefix_append_of_prefix (List.prefix_append _ _)
  · obtain ⟨t, ht, he⟩ := affected_eq hj
    rw [he]
    intro hp
    have hvt : v <+: v ++ t := List.prefix_append v t
    rcases List.prefix_or_prefix_of_prefix hp hvt with h | h
    · apply hC i j hij
      rw [ht]
      exact h.trans (List.prefix_append_of_prefix (List.prefix_append _ _))
    · rcases Nat.lt_or_ge v.length (C i).length with hl | hl
      · rcases ext_head a h hl with h' | h'
        · exact hi h'
        · exact hna ⟨i, h'⟩
      · have heq : C i = v := (h.eq_of_length (le_antisymm h.length_le hl)).symm
        apply hC i j hij
        rw [heq, ht]
        exact List.prefix_append_of_prefix (List.prefix_append _ _)
  · exact hC i j hij

theorem suppress_lt (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x) (f : List Bool → ℕ)
    (C : Fin w.length → List Bool) (v : List Bool) (a : Bool) (hv : IsOneChildVertex C v a)
    (hf : ∀ s, f (v ++ s) < f (v ++ [a] ++ s)) :
    ∑ i, w.get i * f (suppress C v a i) < ∑ i, w.get i * f (C i) := by
  obtain ⟨⟨k, hk⟩, _⟩ := hv
  apply Finset.sum_lt_sum
  · intro i _
    simp only [suppress]
    split_ifs with h
    · obtain ⟨s, hs, hd⟩ := affected_eq h
      rw [hd, hs]
      exact Nat.mul_le_mul_left _ (hf s).le
    · exact le_rfl
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    simp only [suppress, hk, if_true]
    obtain ⟨s, hs, hd⟩ := affected_eq hk
    rw [hd, hs]
    exact Nat.mul_lt_mul_of_pos_left (hf s) (hw _ (List.get_mem _ _))

theorem suppress_wl (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x)
    (C : Fin w.length → List Bool) (v : List Bool) (a : Bool) (hv : IsOneChildVertex C v a) :
    weightedLength w (suppress C v a) < weightedLength w C :=
  suppress_lt w hw List.length C v a hv (fun s => by simp)

theorem suppress_cost (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x) (c0 c1 : ℕ) (hc0 : 1 ≤ c0) (hc1 : 1 ≤ c1)
    (C : Fin w.length → List Bool) (v : List Bool) (a : Bool) (hv : IsOneChildVertex C v a) :
    cost c0 c1 w (suppress C v a) < cost c0 c1 w C :=
  suppress_lt w hw (fun s => c0 * zeros s + c1 * ones s) C v a hv (fun s => by
    cases a <;> simp [zeros, ones, List.count_append] <;> nlinarith)

theorem one_child_of_not_full {m : ℕ} (C : Fin m → List Bool) (h : ¬ IsFullCode C) :
    ∃ v a, IsOneChildVertex C v a := by
  simp only [IsFullCode, not_forall] at h
  obtain ⟨v, _, hv⟩ := h
  by_cases h0 : IsCodeVertex C (v ++ [false])
  · exact ⟨v, false, h0, fun h1 => hv ⟨fun _ => h1, fun _ => h0⟩⟩
  · have h1 : IsCodeVertex C (v ++ [true]) := by
      by_contra h1; exact hv ⟨fun h => absurd h h0, fun h => absurd h h1⟩
    exact ⟨v, true, h1, h0⟩

end UnequalHuffmanSuppressionAux

open UnequalHuffmanSuppressionAux in
theorem solution (w : List ℕ) (c0 c1 : ℕ) (hN : 2 ≤ w.length) (hw : ∀ x ∈ w, 1 ≤ x)
    (hc0 : 1 ≤ c0) (hc1 : 1 ≤ c1) :
    (∀ C : Fin w.length → List Bool, IsInstantaneous C →
      ∀ (v : List Bool) (a : Bool), IsOneChildVertex C v a →
        IsInstantaneous (suppress C v a) ∧
        weightedLength w (suppress C v a) < weightedLength w C ∧
        cost c0 c1 w (suppress C v a) < cost c0 c1 w C) ∧
    (∀ C : Fin w.length → List Bool, IsInstantaneous C → ¬ IsFullCode C →
      ∃ C' : Fin w.length → List Bool, IsInstantaneous C' ∧ IsFullCode C' ∧
        weightedLength w C' < weightedLength w C ∧ cost c0 c1 w C' < cost c0 c1 w C) ∧
    (∀ C : Fin w.length → List Bool, IsCostOptimal c0 c1 w C → IsFullCode C) ∧
    (∀ C : Fin w.length → List Bool, IsLengthOptimal w C → IsFullCode C) := by
  have P1 : ∀ C : Fin w.length → List Bool, IsInstantaneous C →
      ∀ (v : List Bool) (a : Bool), IsOneChildVertex C v a →
        IsInstantaneous (suppress C v a) ∧
        weightedLength w (suppress C v a) < weightedLength w C ∧
        cost c0 c1 w (suppress C v a) < cost c0 c1 w C := fun C hC v a hv =>
    ⟨suppress_inst C hC v a hv, suppress_wl w hw C v a hv, suppress_cost w hw c0 c1 hc0 hc1 C v a hv⟩
  have P2 : ∀ n, ∀ C : Fin w.length → List Bool, weightedLength w C = n → IsInstantaneous C →
      ¬ IsFullCode C →
      ∃ C' : Fin w.length → List Bool, IsInstantaneous C' ∧ IsFullCode C' ∧
        weightedLength w C' < weightedLength w C ∧ cost c0 c1 w C' < cost c0 c1 w C := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C hn hC hnf
      obtain ⟨v, a, hv⟩ := one_child_of_not_full C hnf
      obtain ⟨hi, hl, hc⟩ := P1 C hC v a hv
      by_cases hf : IsFullCode (suppress C v a)
      · exact ⟨_, hi, hf, hl, hc⟩
      · obtain ⟨C', h1, h2, h3, h4⟩ := ih _ (hn ▸ hl) _ rfl hi hf
        exact ⟨C', h1, h2, h3.trans hl, h4.trans hc⟩
  refine ⟨P1, fun C hC hnf => P2 _ C rfl hC hnf, ?_, ?_⟩
  · intro C ⟨hC, hopt⟩
    by_contra hnf
    obtain ⟨C', h1, _, _, h4⟩ := P2 _ C rfl hC hnf
    exact absurd (hopt C' h1) (not_le.2 h4)
  · intro C ⟨hC, hopt⟩
    by_contra hnf
    obtain ⟨C', h1, _, h3, _⟩ := P2 _ C rfl hC hnf
    exact absurd (hopt C' h1) (not_le.2 h3)
