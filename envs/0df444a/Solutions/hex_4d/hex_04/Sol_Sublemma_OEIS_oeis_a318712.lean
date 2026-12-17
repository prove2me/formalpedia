-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a318712
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:47.274021+00:00
-- url     : https://prove2.me/submissions/a49f746b-909c-405e-98f0-b63e3d2ae25e

import Mathlib
import Definitions.hex_76.hex_f1.Def_Sublemma_Rem_oeis_a318712

set_option autoImplicit false

open Problem

open Problem
theorem OMA.I (m s : ℕ) (h : 3 ≤ m*s) (t) : (shuffle m s)^[t] 1 = m ^ t % (m*s-1) := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < m*s-1)]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ,← Nat.mod_mul_mod]
    obtain ⟨K,hK⟩ : ∃ K,m*s = K+1 := ⟨m*s-1,by omega⟩
    have := Nat.mod_lt (m ^ t) (by omega : 0 < m*s-1)
    generalize m ^ t % _ = x at *
    obtain ⟨a,b,hb,rfl⟩ : ∃ a b,b < s ∧ x = s*a+b := ⟨_,_,Nat.mod_lt x (by nlinarith), (Nat.div_add_mod x s).symm⟩
    rw [hK,Nat.add_sub_cancel] at this ⊢
    simp only [shuffle,Nat.mul_add_div (by omega : 0 < s),Nat.mul_add_mod,Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt hb,add_zero]
    have : a < m := by nlinarith
    rw [show (s*a+b)*m = b*m+a+K*a by nlinarith,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    rcases Nat.lt_or_ge (b+1) s with h | h
    · nlinarith [Nat.mul_le_mul_right m h]
    · obtain rfl : s = b+1 := by omega
      have : a+1 < m := Nat.lt_of_mul_lt_mul_left (a := b+1) (by nlinarith)
      nlinarith
theorem OMA.K (k : ℕ) : isTerm k ↔ 4 ≤ k ∧ isA225184 (k-1) := by
  have H : ∀ m ∈ k.divisors,2 ≤ m → m < k → ∀ t, (shuffle m (k / m))^[t] 1 = m ^ t % (k-1) := by
    rintro m hm h2 h3 t
    obtain ⟨⟨s,rfl⟩,-⟩ := Nat.mem_divisors.1 hm
    rw [Nat.mul_div_cancel_left _ (by omega),OMA.I m _ (by omega)]
  constructor
  · rintro ⟨m,hm,h2,h3,h4,h5⟩
    have : 4 ≤ k := by
      obtain ⟨⟨s,rfl⟩,-⟩ := Nat.mem_divisors.1 hm
      have := Nat.lt_of_mul_lt_mul_left (a := m) (by omega : m*1 < m*s)
      nlinarith
    simp only [H m hm h2 h3] at h4 h5
    have C e : (m : ZMod (k-1)) ^ e = 1 ↔ m ^ e % (k-1) = 1 := by
      rw [← ZMod.val_eq_one (by omega),← Nat.cast_pow,ZMod.val_natCast]
    rw [isA225184,Nat.sub_add_cancel (by omega)]
    exact ⟨this,lucas_primality _ m ((C _).2 h4) fun q hq hd he => h5 _ (Finset.mem_Ico.2 ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq.pos,Nat.div_lt_self (by omega) hq.one_lt⟩) ((C _).1 he),m,hm,h4,h5⟩
  · rintro ⟨h4,-,r,hr,h1,h2⟩
    rw [Nat.sub_add_cancel (by omega)] at hr
    have m1 : 1 ∈ Finset.Ico 1 (k-1-1) := by simp;omega
    have := Nat.mod_eq_of_lt (by omega : 1 < k-1)
    have : r ≠ 1 := by rintro rfl;exact h2 1 m1 (by simpa)
    have : r ≠ k := by
      rintro rfl
      exact h2 1 m1 (by rwa [pow_one,Nat.mod_eq_sub_mod (by omega),Nat.sub_sub_self (by omega)])
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hr)
    have := Nat.pos_of_mem_divisors hr
    exact ⟨r,hr,by omega,by omega,by rwa [H r hr (by omega) (by omega)],fun t ht => by rw [H r hr (by omega) (by omega)];exact h2 t ht⟩
theorem solution : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    (isTerm k ∧ Nat.count isTerm k = n - 1) ↔
      ∃ p, k = p + 1 ∧ isA225184 p ∧ Nat.count isA225184 p = n := by
  intro n hn k
  have c j : Nat.count isTerm (j+4)+1 = Nat.count isA225184 (j+3) := by
    rw [Nat.count_add',Nat.count_add']
    simp [OMA.K,show Nat.count isA225184 3 = 1 by decide,show Nat.count isTerm 4 = 0 by decide]
  constructor
  · rintro ⟨h,hc⟩
    obtain ⟨j,rfl⟩ : ∃ j,k = j+4 := ⟨k-4,by have := ((OMA.K k).1 h).1;omega⟩
    exact ⟨j+3,rfl, ((OMA.K _).1 h).2,by have := c j;omega⟩
  · rintro ⟨p,rfl,hp,rfl⟩
    obtain ⟨j,rfl⟩ : ∃ j,p = j+3 := ⟨p-3,by
      have : ¬p < 3 := fun _ => by interval_cases p <;> revert hn <;> decide
      omega⟩
    exact ⟨(OMA.K (j+4)).2 ⟨by omega,hp⟩,by simp [← c j]⟩
