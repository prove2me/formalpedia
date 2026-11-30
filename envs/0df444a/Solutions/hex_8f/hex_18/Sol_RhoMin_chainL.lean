-- Prove2me | solution 1 for RhoMin.chainL
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T13:10:41.59677+00:00
-- url     : https://prove2.me/submissions/407562a3-06d4-41ba-9bf5-3f43ca6cbe9f

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Theorems.hex_0e.hex_46.Thm_RhoMin_pass
import Theorems.hex_29.hex_4f.Thm_RhoMin_endp
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RhoMin

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

variable {A : V → V → Prop}

theorem cnt_append (S : Finset V) (l₁ l₂ : List V) : cnt S (l₁ ++ l₂) = cnt S l₁ + cnt S l₂ := by
  simp [cnt, List.countP_append]

theorem cnt_cons (S : Finset V) (x : V) (l : List V) :
    cnt S (x :: l) = cnt S l + if x ∈ S then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem cnt_le_one_of_subsingleton {S : Finset V} {l : List V} (hnd : l.Nodup) (x : V)
    (h : ∀ y ∈ l, y ∈ S → y = x) : cnt S l ≤ 1 := by
  have : cnt S l = (l.filter (fun y => decide (y ∈ S))).length := by
    simp [cnt, List.countP_eq_length_filter]
  rw [this]
  have hnd' : (l.filter (fun y => decide (y ∈ S))).Nodup := hnd.filter _
  have hsub : ∀ y ∈ l.filter (fun y => decide (y ∈ S)), y = x := by
    intro y hy; simp only [List.mem_filter, decide_eq_true_eq] at hy; exact h y hy.1 hy.2
  rcases hf : l.filter (fun y => decide (y ∈ S)) with _ | ⟨u, _ | ⟨v, r⟩⟩
  · simp
  · simp
  · exfalso
    rw [hf] at hnd' hsub
    have hu := hsub u (by simp)
    have hv := hsub v (by simp)
    exact (List.nodup_cons.1 hnd').1 (by simp [hu, hv])
end RhoMin

namespace RhoMin

variable {A : ℕ → ℕ → Prop} {C : ChainData}

/-- The ends of a list (first, last). -/
def ends (Q : List ℕ) : List ℕ := Q.head?.toList ++ Q.getLast?.toList

theorem isEnd_iff_mem_ends {x : ℕ} {Q : List ℕ} : IsEnd x Q ↔ x ∈ ends Q := by
  simp [IsEnd, ends]

/-- Covering: every vertex of the chain is z₀, in some `M j`, or some `z (j+1)`. -/
theorem length_le_sum (hC : IsChain A C) :
    ∀ Q : List ℕ, (∀ x ∈ Q, x ∈ C.X) →
      Q.length ≤ cnt {C.z 0} Q + ∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + cnt {C.z (j + 1)} Q)
  | [], _ => by simp
  | x :: Q, hX => by
    have ih := length_le_sum hC Q (fun y hy => hX y (by simp [hy]))
    have hx : 1 ≤ (if x ∈ ({C.z 0} : Finset ℕ) then 1 else 0) + ∑ j ∈ Finset.range C.K,
        ((if x ∈ C.M j then 1 else 0) + (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) := by
      rcases hC.cover x (hX x (by simp)) with h | ⟨j, hj, h⟩
      · simp [h]
      · have : 1 ≤ (if x ∈ C.M j then 1 else 0) + (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0) := by
          rcases h with h | h <;> simp [h]
        have h2 := Finset.single_le_sum (f := fun j => (if x ∈ C.M j then 1 else 0) +
          (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hj)
        omega
    simp only [cnt_cons, List.length_cons]
    rw [show (∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + (if x ∈ C.M j then 1 else 0) +
        (cnt {C.z (j + 1)} Q + if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0))) =
        ∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + cnt {C.z (j + 1)} Q) +
        ∑ j ∈ Finset.range C.K, ((if x ∈ C.M j then 1 else 0) +
          (if x ∈ ({C.z (j + 1)} : Finset ℕ) then 1 else 0)) by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; omega]
    omega

/-- Each vertex lies in at most one `M j`. -/
theorem sum_ind_le_one (hC : IsChain A C) (x : ℕ) :
    ∑ j ∈ Finset.range C.K, (if x ∈ C.M j then 1 else 0) ≤ 1 := by
  suffices h : ∀ k ≤ C.K, ∑ j ∈ Finset.range k, (if x ∈ C.M j then 1 else 0) ≤ 1 from h _ le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    by_cases hxk : x ∈ C.M k
    · have h0 : ∑ j ∈ Finset.range k, (if x ∈ C.M j then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.1 hj
        simp [hC.Mdisj k (by omega) j (by omega) (by omega) x hxk]
      rw [h0]; simp [hxk]
    · simp only [hxk, ite_false, Nat.add_zero]; exact ih (by omega)

theorem sum_cnt_le_length (hC : IsChain A C) :
    ∀ l : List ℕ, ∑ j ∈ Finset.range C.K, cnt (C.M j) l ≤ l.length
  | [] => by simp [cnt]
  | x :: l => by
    have ih := sum_cnt_le_length hC l
    have h1 := sum_ind_le_one hC x
    simp only [cnt_cons, Finset.sum_add_distrib, List.length_cons]
    omega

theorem sum_cnt_zero_of_out (hC : IsChain A C) {x : ℕ} (hx : ∀ j < C.K, x ∉ C.M j) :
    ∑ j ∈ Finset.range C.K, cnt (C.M j) [x] = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [cnt, hx j (Finset.mem_range.1 hj)]

theorem cnt_single_le_one {Q : List ℕ} (hnd : Q.Nodup) (y : ℕ) : cnt {y} Q ≤ 1 :=
  cnt_le_one_of_subsingleton hnd y (fun x _ hx => by simpa using hx)

/-- The per-piece count for one path. -/
theorem piece_le (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L)
    {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q) (hX : ∀ x ∈ Q, x ∈ C.X)
    (hnot : ∀ j < C.K, ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j)))
    {j : ℕ} (hj : j < C.K) :
    cnt (C.M j) Q + cnt {C.z (j + 1)} Q ≤ 2 + (L + 2) * cnt (C.M j) (ends Q) := by
  have hz := cnt_single_le_one hnd (C.z (j + 1))
  by_cases he : cnt (C.M j) (ends Q) = 0
  · have hout : ∀ x, IsEnd x Q → x ∉ C.M j := by
      intro x hx hxM
      rw [isEnd_iff_mem_ends] at hx
      simp only [cnt, List.countP_eq_zero, decide_eq_true_eq] at he
      exact he x hx hxM
    have := (pass hC hj hnd hw hX hout).1
    rw [he]; omega
  · have := (endp hC hj (hL j hj) hnd hw hX (hnot j hj)).2
    have h1 : 1 ≤ cnt (C.M j) (ends Q) := Nat.one_le_iff_ne_zero.2 he
    have h2 : (L + 2) * 1 ≤ (L + 2) * cnt (C.M j) (ends Q) := Nat.mul_le_mul_left _ h1
    omega

theorem sum_piece (K L : ℕ) (e : ℕ → ℕ) :
    ∑ j ∈ Finset.range K, (2 + (L + 2) * e j) = 2 * K + (L + 2) * ∑ j ∈ Finset.range K, e j := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.mul_add (L + 2)]; omega

/-- The core count. -/
theorem count_core (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L)
    {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q) (hX : ∀ x ∈ Q, x ∈ C.X)
    (hnot : ∀ j < C.K, ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j))) :
    Q.length ≤ 1 + 2 * C.K + (L + 2) * ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) := by
  have h1 := length_le_sum hC Q hX
  have h2 : ∑ j ∈ Finset.range C.K, (cnt (C.M j) Q + cnt {C.z (j + 1)} Q) ≤
      ∑ j ∈ Finset.range C.K, (2 + (L + 2) * cnt (C.M j) (ends Q)) :=
    Finset.sum_le_sum (fun j hj => piece_le hC hL hnd hw hX hnot (Finset.mem_range.1 hj))
  rw [sum_piece] at h2
  have h3 := cnt_single_le_one hnd (C.z 0)
  omega

theorem I_sub_M (j : ℕ) {x : ℕ} (h : x ∈ C.I j) : x ∈ C.M j := by
  unfold ChainData.M; simp [h]

/-- A path with an end outside every `M j` has at most one end in the pieces. -/
theorem sum_ends_le_one (hC : IsChain A C) {Q : List ℕ} {z : ℕ} (hz : ∀ j < C.K, z ∉ C.M j)
    (hzQ : IsEnd z Q) : ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) ≤ 1 := by
  have hsplit : ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) =
      ∑ j ∈ Finset.range C.K, cnt (C.M j) Q.head?.toList +
      ∑ j ∈ Finset.range C.K, cnt (C.M j) Q.getLast?.toList := by
    simp only [ends, cnt_append, Finset.sum_add_distrib]
  have hlen : ∀ o : Option ℕ, o.toList.length ≤ 1 := fun o => by cases o <;> simp
  rcases hzQ with h | h
  · rw [hsplit, h]
    have h1 : ∑ j ∈ Finset.range C.K, cnt (C.M j) (some z).toList = 0 := sum_cnt_zero_of_out hC hz
    have h2 := (sum_cnt_le_length hC Q.getLast?.toList).trans (hlen _)
    omega
  · rw [hsplit, h]
    have h1 : ∑ j ∈ Finset.range C.K, cnt (C.M j) (some z).toList = 0 := sum_cnt_zero_of_out hC hz
    have h2 := (sum_cnt_le_length hC Q.head?.toList).trans (hlen _)
    omega

/-- A path with an end outside every `I j` does not have both ends in one interior. -/
theorem not_both_of_end {Q : List ℕ} {z : ℕ} (hz : ∀ j < C.K, z ∉ C.M j) (hzQ : IsEnd z Q) :
    ∀ j < C.K, ¬ ((∃ x ∈ Q.head?, x ∈ C.I j) ∧ (∃ y ∈ Q.getLast?, y ∈ C.I j)) := by
  rintro j hj ⟨⟨x, hx, hxI⟩, ⟨y, hy, hyI⟩⟩
  rcases hzQ with h | h
  · rw [Option.mem_def, h] at hx; cases hx; exact hz j hj (I_sub_M j hxI)
  · rw [Option.mem_def, h] at hy; cases hy; exact hz j hj (I_sub_M j hyI)
end RhoMin

open RhoMin
variable {A : ℕ → ℕ → Prop} {C : ChainData}

theorem solution (hC : IsChain A C) {L : ℕ} (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L) :
    BoundL A C.X (C.z 0) (C.z C.K) (2 * C.K + L + 3) := by
  intro Q hnd hw hX hend
  obtain ⟨z, hz, hzQ⟩ : ∃ z, (∀ j < C.K, z ∉ C.M j) ∧ IsEnd z Q := by
    rcases hend with h | h
    · exact ⟨_, fun j hj => hC.zM 0 (Nat.zero_le _) j hj, h⟩
    · exact ⟨_, fun j hj => hC.zM C.K le_rfl j hj, h⟩
  have h := count_core hC hL hnd hw hX (not_both_of_end hz hzQ)
  have hs := sum_ends_le_one hC hz hzQ
  have : (L + 2) * ∑ j ∈ Finset.range C.K, cnt (C.M j) (ends Q) ≤ (L + 2) * 1 :=
    Nat.mul_le_mul_left _ hs
  omega
