-- Prove2me | solution 1 for UnequalHuffman.NPC.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:47:44.804654+00:00
-- url     : https://prove2.me/submissions/fb8ea027-e8cc-4025-94b6-5e45c79d9589

import Definitions.hex_e8.hex_d2.Def_UnequalHuffman_NPC_Gadgets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace UnequalHuffman.NPC
open LeafData
namespace WaitMove

def cost (D : LeafData) (X : Fin (D.length + 1) → Multiset ℤ) (i : Fin D.length) : ℤ :=
  (List.zipWith (fun (p : ℤ × ℤ × ℤ) (z : ℤ) => p.2.2 * z) (D.get i) (D.levelLeaves X i)).sum

variable {D : LeafData} {X : Fin (D.length + 1) → Multiset ℤ} {s x l u c : ℤ}

lemma step (h : D.IsFeasibleSeq {s} X) (i : Fin D.length)
    (row : D.get i = [(l,u,c)]) (hx : X i.castSucc = {x}) :
    ∃ y z : ℤ, X i.succ = {y} ∧ cost D X i = c*z ∧ l ≤ z ∧ z ≤ u ∧
      ((y = x ∧ z = x+1) ∨ (y = x+1 ∧ z = x)) := by
  obtain ⟨le, card⟩ := h.1.2 i
  rw [row] at card
  obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp card
  have eq := Multiset.sub_add_cancel le
  rw [hz,hx,E,Multiset.map_singleton] at eq
  have mem : z ∈ ({x} + {x+1} : Multiset ℤ) := eq ▸ (by simp : z ∈ ({z} : Multiset ℤ) + X i.succ)
  rw [Multiset.mem_add,Multiset.mem_singleton,Multiset.mem_singleton] at mem
  have leaves : D.levelLeaves X i = [z] := by rw [levelLeaves,hz,Multiset.sort_singleton]
  have bounds := h.2 i
  rw [row,leaves,List.forall₂_cons] at bounds
  have hc : cost D X i = c*z := by rw [cost,row,leaves];simp
  rcases mem with rfl | rfl
  · exact ⟨_,_,add_left_cancel eq,hc,bounds.1.1,bounds.1.2,Or.inr ⟨rfl,rfl⟩⟩
  · rw [add_comm ({x} : Multiset ℤ)] at eq
    exact ⟨_,_,add_left_cancel eq,hc,bounds.1.1,bounds.1.2,Or.inl ⟨rfl,rfl⟩⟩

lemma build (start : X 0 = {s})
    (rows : ∀ i : Fin D.length, ∃ l u c z : ℤ, D.get i = [(l,u,c)] ∧
      E (X i.castSucc) = {z} + X i.succ ∧ l ≤ z ∧ z ≤ u) : D.IsFeasibleSeq {s} X := by
  refine ⟨⟨start,fun i => ?_⟩,fun i => ?_⟩
  · obtain ⟨_,_,_,_,hr,he,_⟩ := rows i
    rw [hr,he,Multiset.add_sub_cancel_right]
    exact ⟨Multiset.le_add_left _ _,by simp⟩
  · obtain ⟨_,_,_,_,hr,he,hl,hu⟩ := rows i
    rw [hr,levelLeaves,he,Multiset.add_sub_cancel_right,Multiset.sort_singleton]
    exact .cons ⟨hl,hu⟩ .nil

lemma wrow (d : ℕ) (r : ℤ) (i : Fin (waitData d r).length) :
    (waitData d r).get i = [(r+1,r+2,if i.val = 0 then (d : ℤ)-1 else -1)] := by
  rw [List.get_eq_getElem]
  simp [waitData]

lemma waitProof (d : ℕ) (r b : ℤ) (hd : 3 ≤ d) (hb : b = 0 ∨ b = 1) :
    let D := waitData d r
    let X : Fin (D.length + 1) → Multiset ℤ := fun _ => {r+b}
    D.IsFeasibleSeq {r+b} X ∧ D.score X = 0 ∧
    ∀ Y, D.IsFeasibleSeq {r+b} Y → Y ≠ X → 1 ≤ D.score Y := by
  intro D X
  have len : D.length = d := by simp [D,waitData]
  let a : Fin D.length := ⟨0,by omega⟩
  let f := cost D X
  have fx (i : Fin D.length) :
      f i = (if i.val = 0 then (d : ℤ)-1 else -1)*(r+b+1) := by
    unfold f cost
    rw [wrow,levelLeaves]
    simp only [X,E,Multiset.map_singleton]
    rw [add_comm ({r+b} : Multiset ℤ),Multiset.add_sub_cancel_right,Multiset.sort_singleton]
    simp
  have zero : ∑ i, f i = 0 := by
    have e (i : Fin D.length) :
        f i = (if i = a then (d : ℤ)*(r+b+1) else 0) - (r+b+1) := by
      simp only [fx,Fin.ext_iff]
      change _ = (if i.val = 0 then _ else _) - _
      split <;> ring
    simp only [e,Finset.sum_sub_distrib]
    simp [len]
  refine ⟨build rfl ?_,zero,?_⟩
  · intro i
    refine ⟨_,_,_,r+b+1,wrow d r i,?_,by omega,by omega⟩
    simp only [X,E,Multiset.map_singleton,add_comm]
  intro Y h ne
  have st := h.1.1
  obtain ⟨y,z,hy,hz,hl,hu,ht⟩ := step h a (wrow d r a) st
  obtain ⟨v,w,hv,_,hl',hu',ht'⟩ := step h (⟨1,by omega⟩ : Fin D.length) (wrow d r _) hy
  obtain ⟨_,_,_,_,hl'',_,ht''⟩ := step h (⟨2,by omega⟩ : Fin D.length) (wrow d r _) hv
  have first : z = r+b+1 := by omega
  have state (j : Fin (D.length+1)) : ∃ t : ℤ, Y j = {t} ∧ (b = 0 → t = r) := by
    induction j using Fin.induction with
    | zero => exact ⟨_,st,by omega⟩
    | succ i ih =>
      obtain ⟨t,he,htb⟩ := ih
      obtain ⟨t',_,he',_,hlo,_,tr⟩ := step h i (wrow d r i) he
      exact ⟨t',he',by omega⟩
  have bound (i : Fin D.length) : f i ≤ cost D Y i ∧
      (f i = cost D Y i → Y i.castSucc = {r+b} → Y i.succ = {r+b}) := by
    rw [fx]
    by_cases hi : i.val = 0
    · have eq : i = a := Fin.ext hi
      subst i
      rw [hz,first,hy,show y = r+b by omega]
      exact ⟨le_rfl,fun _ _ => rfl⟩
    obtain ⟨t,he,htb⟩ := state i.castSucc
    obtain ⟨t',u,he',hc,hlo,hup,tr⟩ := step h i (wrow d r i) he
    rw [hc,if_neg hi,he,he',Multiset.singleton_inj,Multiset.singleton_inj]
    omega
  change 1 ≤ ∑ i, cost D Y i
  by_contra! low
  apply ne
  have eq (i : Fin D.length) : f i = cost D Y i := by
    by_contra hn
    have lt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (bound j).1)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (bound i).1 hn⟩
    omega
  funext j
  induction j using Fin.induction with
  | zero => exact st
  | succ i ih => exact (bound i).2 (eq i) ih

lemma three (r : ℤ) (Y : Fin ((moveData r).length + 1) → Multiset ℤ) :
    (moveData r).score Y = cost (moveData r) Y (0 : Fin 3) + (cost (moveData r) Y (1 : Fin 3) +
      cost (moveData r) Y (2 : Fin 3)) := by
  have sum3 (f : Fin 3 → ℤ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  exact sum3 (cost (moveData r) Y)

lemma moveProof (r b : ℤ) (hb : b = 0 ∨ b = 1) :
    ∃ X : Fin ((moveData r).length + 1) → Multiset ℤ,
      (moveData r).IsFeasibleSeq {r+b} X ∧ X (Fin.last _) = {r+1+b} ∧
      (moveData r).score X = -1 ∧
      ∀ Y, (moveData r).IsFeasibleSeq {r+b} Y → Y ≠ X → 0 ≤ (moveData r).score Y := by
  let X : Fin ((moveData r).length + 1) → Multiset ℤ := fun i => if i.val = 3 then {r+b+1} else {r+b}
  have stay : E {r+b} = {r+b+1} + ({r+b} : Multiset ℤ) := by
    rw [E,Multiset.map_singleton,add_comm]
  have jump : E {r+b} = {r+b} + ({r+b+1} : Multiset ℤ) := by
    rw [E,Multiset.map_singleton]
  refine ⟨X,build rfl ?_,?_,?_,?_⟩
  · intro i
    change Fin 3 at i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨r+1,r+2,-1,r+b+1,rfl,stay,by omega,by omega⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨r+1,r+2,0,r+b+1,rfl,stay,by omega,by omega⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact ⟨r,r+1,1,r+b,rfl,jump,by omega,by omega⟩
  · change ({r+b+1} : Multiset ℤ) = _
    rw [show r+b+1 = r+1+b by omega]
  · rw [three]
    have a : E {r+b} - ({r+b} : Multiset ℤ) = {r+b+1} := by
      rw [stay,Multiset.add_sub_cancel_right]
    have c : E {r+b} - ({r+b+1} : Multiset ℤ) = {r+b} := by
      rw [jump,Multiset.add_sub_cancel_right]
    simp [cost,levelLeaves,moveData,X,a,c]
    omega
  intro Y h ne
  have st := h.1.1
  obtain ⟨t,z,h1,c1,l1,u1,tr1⟩ := step h (0 : Fin 3)
    (l := r+1) (u := r+2) (c := -1) rfl st
  obtain ⟨v,w,h2,c2,l2,u2,tr2⟩ := step h (1 : Fin 3)
    (l := r+1) (u := r+2) (c := 0) rfl h1
  obtain ⟨p,q,h3,c3,l3,u3,tr3⟩ := step h (2 : Fin 3)
    (l := r) (u := r+1) (c := 1) rfl h2
  rw [three,c1,c2,c3]
  by_contra! low
  apply ne
  rw [show t = r+b by omega] at h1
  rw [show v = r+b by omega] at h2
  rw [show p = r+b+1 by omega] at h3
  funext i
  change Fin 4 at i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact st
  · exact h1
  · exact h2
  · exact h3

end WaitMove
end UnequalHuffman.NPC

open UnequalHuffman.NPC UnequalHuffman.NPC.WaitMove
theorem solution :
    (∀ (d : ℕ) (r b : ℤ), 3 ≤ d → (b = 0 ∨ b = 1) →
      ∃ X : Fin ((waitData d r).length + 1) → Multiset ℤ,
        (waitData d r).IsFeasibleSeq {r + b} X ∧ (∀ j, X j = {r + b}) ∧
        (waitData d r).score X = 0 ∧
        ∀ Y : Fin ((waitData d r).length + 1) → Multiset ℤ,
          (waitData d r).IsFeasibleSeq {r + b} Y → Y ≠ X → 0 + 1 ≤ (waitData d r).score Y) ∧
    (∀ r b : ℤ, (b = 0 ∨ b = 1) →
      ∃ X : Fin ((moveData r).length + 1) → Multiset ℤ,
        (moveData r).IsFeasibleSeq {r + b} X ∧ X (Fin.last _) = {r + 1 + b} ∧
        (moveData r).score X = -1 ∧
        ∀ Y : Fin ((moveData r).length + 1) → Multiset ℤ,
          (moveData r).IsFeasibleSeq {r + b} Y → Y ≠ X → -1 + 1 ≤ (moveData r).score Y) := by
  refine ⟨?_,moveProof⟩
  intro d r b hd hb
  obtain ⟨h,z,g⟩ := waitProof d r b hd hb
  exact ⟨_,h,fun _ => rfl,z,g⟩
