-- Prove2me | solution 1 for UnaryDiagonal.one_tally_query_defeats_sublinear_advice
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:31:02.908012+00:00
-- url     : https://prove2.me/submissions/b4945dfa-5df8-4c08-93dc-8b6308664abf

import Definitions.hex_3a.hex_0b.Def_B66P0404

import Mathlib.Tactic.Linarith
open UnaryDiagonal
private theorem counts {n : ℕ} (h : 10≤n) : n*adviceCodes n < 2^n := by
  have exp (k : ℕ) : 4*(k+5)+2 < 2^(k+5) := by
    induction k with
    | zero => decide
    | succ k ih => rw [show k+1+5=(k+5)+1 by omega,pow_succ]; omega
  have s := exp (n/2-5); rw [Nat.sub_add_cancel (by omega : 5≤n/2)] at s
  calc
    _ = (n*2)*2^(n/2) := by simp [adviceCodes,pow_succ,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm]
    _ < 2^(n/2)*2^(n/2) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    _ ≤ 2^n := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
private theorem allTables {n : ℕ} (t : Table n) : t∈tables n := by
  induction n with
  | zero => simp [tables,show t=(fun _ => false) by funext i; exact Fin.elim0 i]
  | succ n ih =>
    have hx := ih (Fin.tail t)
    have eq := Fin.cons_self_tail (q:=t)
    cases h : t 0 <;> rw [h] at eq
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hx,eq⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hx,eq⟩)
private theorem fresh_iff (D : DecoderFamily) (n : ℕ) (t : Table n) :
    fresh D n t=true ↔ ∀ m<n, ∀ a<adviceCodes n, ∃ j, t j≠decoderTable D n m a j := by
  simp [fresh,List.mem_finRange]
private theorem chosen_ok (D : DecoderFamily) {n : ℕ} (hn : 10≤n) : fresh D n (chosen D n)=true := by
  obtain ⟨t,ht⟩ := exists_avoiding_table D n (counts hn)
  have hf : fresh D n t = true := (fresh_iff _ _ _).2 fun m hm a ha => by
    by_contra! none; exact ht m hm a ha (funext none)
  cases h : (tables n).find? (fresh D n) with
  | none => exact False.elim (by have H := List.find?_eq_none.mp h t (allTables t); simp [hf] at H)
  | some v => simpa [chosen,h] using List.find?_some h
private theorem reads (D : DecoderFamily) (n : ℕ) (j : Fin n) : tally D (address n j.val)=chosen D n j := by
  apply Bool.eq_iff_iff.mpr
  simp only [tally,List.any_eq_true,List.mem_range,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨m,_,k,he,hc⟩; obtain ⟨rfl,eq⟩ := address_injective _ _ _ _ k.isLt j.isLt he
    exact Fin.ext eq ▸ hc
  · intro h; have jlt := j.isLt
    have mul := Nat.mul_le_mul_left n (show 1≤n by omega)
    simp only [Nat.mul_one] at mul
    exact ⟨n,by dsimp [address]; omega,j,rfl,h⟩
private theorem codeBound (bs : List Bool) : code bs<2^(bs.length+1) := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp only [code,Bool.toNat_false,Bool.toNat_true,List.length_cons,pow_succ] at * <;> omega

theorem solution (D : UnaryDiagonal.DecoderFamily) :
    (∀ x, UnaryDiagonal.language D x=UnaryDiagonal.tally D (UnaryDiagonal.request x) ∧
      UnaryDiagonal.request x ≤ x.length*x.length+x.length) ∧
    (∀ n, ∀ j : Fin n, UnaryDiagonal.tally D (UnaryDiagonal.address n j.val)=UnaryDiagonal.chosen D n j) ∧
    (∀ n, 10≤n → ∀ m<n, ∀ advice : List Bool, advice.length≤n/2 →
      ∃ x : List Bool, x.length=n ∧ UnaryDiagonal.language D x≠D m (UnaryDiagonal.code advice) x) := by
  refine ⟨?_,reads D,?_⟩
  · intro x; refine ⟨rfl,?_⟩
    simp only [request,address,Nat.add_le_add_iff_left]; by_cases z : x.length=0
    · simp_all
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero z)).le
  · intro n hn m hm bs hb
    have ha := (codeBound bs).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_right hb 1))
    obtain ⟨j,hj⟩ := (fresh_iff _ _ _).1 (chosen_ok D hn) m hm _ ha
    have len : (word n j.val).length=n := by simp [word]
    have cnt : (word n j.val).count true=j.val := by simp [word,List.count_replicate]
    refine ⟨word n j.val,len,?_⟩
    simpa only [language,request,len,cnt,Nat.mod_eq_of_lt j.isLt,reads,decoderTable] using hj
