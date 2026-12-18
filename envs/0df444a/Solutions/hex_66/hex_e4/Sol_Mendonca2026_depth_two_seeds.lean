-- Prove2me | solution 1 for Mendonca2026.depth_two_seeds
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:50:05.900512+00:00
-- url     : https://prove2.me/submissions/b741be75-43c7-4977-b8bd-17a56346ee94

import Theorems.hex_2a.hex_15.Thm_Mendonca2026_defect_one
import Theorems.hex_01.hex_25.Thm_Mendonca2026_defect_zero
import Theorems.hex_3a.hex_8d.Thm_Mendonca2026_card_cls_succ
import Mathlib

open Mendonca2026
open Finset hiding val

private lemma inf_copies (n : ℕ) (hn : n ≠ 0) (a : WithTop ℕ) :
    (Multiset.replicate n a).inf = a := by
  apply le_antisymm (Multiset.inf_le (Multiset.mem_replicate.mpr ⟨hn,rfl⟩))
  exact Multiset.le_inf.mpr fun _ h => (Multiset.mem_replicate.mp h).2.symm.le

theorem solution (q j : ℕ) (hq : 2 ≤ q) :
    A q 2 j = if j < q then 1 else if j = q then 2 else if j = q + 1 then q else 0 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A q 1 1 by rw [defect_one q 1 hq (by decide)]; decide)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A q 1 0 by rw [defect_zero q 1 hq]; decide)
  have hx' : val q 1 x = 1 := by have := (mem_filter.mp hx).2; simp at this; omega
  have hy' : val q 1 y = q := by simpa using (mem_filter.mp hy).2
  let s (k : Fin (q+1)) : Sym (Cls q 1) q :=
    ⟨Multiset.replicate k.val x + Multiset.replicate (q-k.val) y, by simp; omega⟩
  have plus (k : Fin (q+1)) : val q 2 (Op.plus,s k) + (q-1) * k.val = q^2 := by
    rw [val]
    simp [s, hx',hy']
    have hk : k.val ≤ q := by omega
    rw [Nat.sub_mul, Nat.sub_mul]
    have h1 := Nat.mul_le_mul_left q hk
    rw [sq, mul_comm k.val q, one_mul]
    have h2 : k.val ≤ q*k.val := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have min (k : Fin (q+1)) : val q 2 (Op.min,s k) + (q-1) * (if k = 0 then q else q+1) = q^2 := by
    rw [val]
    simp only [s, Multiset.map_add, Multiset.map_replicate, hx', hy', Multiset.inf_add]
    by_cases hk : k = 0
    · subst k
      simp [inf_copies q (by omega), Nat.sub_mul, sq]
      exact Nat.add_sub_of_le (show q ≤ q*q by nlinarith)
    · rw [if_neg hk, inf_copies k.val (fun h => hk (Fin.ext h))]
      have hle : ((1 : ℕ) : WithTop ℕ) ≤ (Multiset.replicate (q-k.val) (q : WithTop ℕ)).inf := by
        refine Multiset.le_inf.mpr ?_
        intro z hz
        rw [(Multiset.mem_replicate.mp hz).2]
        exact_mod_cast (show 1 ≤ q by omega)
      rw [inf_eq_left.mpr hle]
      change 1 + (q-1)*(q+1) = q^2
      rw [Nat.sub_mul, sq, mul_add, mul_one, one_mul]
      have : 1 ≤ q*q := by nlinarith
      omega
  have bij : Function.Bijective s := by
    apply (Fintype.bijective_iff_injective_and_card s).mpr
    constructor
    · intro a b h
      have ha := plus a
      rw [h] at ha
      exact Fin.ext ((Nat.mul_right_inj (show q-1 ≠ 0 by omega)).mp (Nat.add_left_cancel (ha.trans (plus b).symm)))
    · rw [Fintype.card_fin, Sym.card_sym_eq_multichoose, card_cls_succ]
      have hleaf : Fintype.card (Cls q 0) = 1 := Fintype.card_unit
      rw [hleaf,Nat.multichoose_one,mul_one,Nat.multichoose_eq,show 2+q-1=q+1 by omega,Nat.choose_succ_self_right]
  let S : Finset (Cls q 2) := univ.filter (fun c => val q 2 c + (q-1)*j = q^2)
  let roots (op : Op) := S.filter (fun c => (show Op × Sym (Cls q 1) q from c).1 = op)
  have count (op : Op) (f : Fin (q+1) → ℕ)
      (h : ∀ k, val q 2 (op,s k) + (q-1)*f k = q^2) :
      #(roots op) = #{k | f k = j} := by
    symm
    refine card_bij (fun k _ => (op,s k)) ?_ ?_ ?_
    · intro k hk
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [← (mem_filter.mp hk).2]; exact h k⟩,rfl⟩
    · exact fun _ _ _ _ e => bij.1 (Prod.mk.inj e).2
    · rintro ⟨p,t⟩ ht
      obtain ⟨ht, hp⟩ := mem_filter.mp ht
      change p = op at hp
      subst p
      obtain ⟨k,rfl⟩ := bij.2 t
      refine ⟨k, mem_filter.mpr ⟨mem_univ _, ?_⟩,rfl⟩
      exact (Nat.mul_right_inj (show q-1 ≠ 0 by omega)).mp
        (Nat.add_left_cancel ((h k).trans (mem_filter.mp ht).2.symm))
  have tot : A q 2 j = #(roots Op.plus) + #(roots Op.min) := by
    have e : roots Op.min = S.filter (fun c => ¬ (show Op × Sym (Cls q 1) q from c).1 = Op.plus) := by
      ext ⟨op,t⟩
      exact Iff.trans mem_filter (Iff.trans (and_congr_right fun _ => by
        change op = Op.min ↔ ¬ op = Op.plus
        cases op <;> simp) mem_filter.symm)
    rw [e]; exact (card_filter_add_card_filter_not _).symm
  rw [tot, count _ _ plus, count _ _ min]
  have hP : #{k : Fin (q+1) | k.val = j} = if j ≤ q then 1 else 0 := by
    split_ifs with h
    · refine card_eq_one.mpr ⟨⟨j,by omega⟩, ?_⟩
      ext k; simp [Fin.ext_iff]
    · exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun k hk => by
        have := (mem_filter.mp hk).2; omega)
  rw [hP]
  by_cases h : j = q
  · subst j
    have H : #{k : Fin (q+1) | (if k = 0 then q else q+1) = q} = 1 := by
      refine card_eq_one.mpr ⟨0,?_⟩
      ext k; by_cases hk : k = 0 <;> simp [hk]
    rw [H]; simp
  by_cases h' : j = q+1
  · subst j
    have H : (univ : Finset (Fin (q+1))).filter (fun k => (if k = 0 then q else q+1) = q+1) =
        (univ : Finset (Fin (q+1))).erase 0 := by
      ext k; by_cases hk : k = 0 <;> simp [hk]
    rw [H, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp
  have H : #{k : Fin (q+1) | (if k = 0 then q else q+1) = j} = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun k hk => by
      have e := (mem_filter.mp hk).2; split at e <;> omega
  rw [H]; split_ifs <;> omega
