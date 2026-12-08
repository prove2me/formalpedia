-- Prove2me | solution 1 for collatz_escaping_units_have_polynomially_many_27_mod32_ancestors
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T20:07:01.318717+00:00
-- url     : https://prove2.me/submissions/51715623-eba5-4b33-8bd5-e6b6a447686e

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Theorems.hex_23.hex_4f.Thm_collatz_nonperiodic_units_have_many_ancestors_in_double_size_bands
import Theorems.hex_75.hex_48.Thm_collatz_unit_reaches_by_dyadic_lift_in_27_mod32

set_option autoImplicit false

private theorem stepEven (n : ℕ) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr h)]

private theorem stepOdd (n : ℕ) (h : n % 2 = 1) : collatzStep n = 3*n+1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff, h]; decide)]

private theorem halvePow (e z : ℕ) : collatzStep^[e] (2^e*z) = z := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ, show (2^e*2)*z = 2*(2^e*z) by ring,
      stepEven _ (by omega)]
    rw [show 2*(2^e*z)/2=2^e*z by omega]
    exact ih

private def Escapes (n : ℕ) : Prop :=
  ∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u ≤ t → H < collatzStep^[t] n

private theorem escapeOfHit {x y t : ℕ} (h : collatzStep^[t] x = y)
    (hy : Escapes y) : Escapes x := by
  intro H
  obtain ⟨u,hu⟩ := hy H
  refine ⟨u+t,?_⟩
  intro v hv
  have hvEq : v = (v-t)+t := by omega
  have hreach : collatzStep^[v] x = collatzStep^[v-t] y := by
    conv_lhs => rw [hvEq,Function.iterate_add_apply,h]
  rw [hreach]
  exact hu _ (by omega)

private theorem escapingNoReturn {y d : ℕ} (hy : Escapes y) (hd : 0 < d) :
    collatzStep^[d] y ≠ y := by
  intro h
  have hloop (u : ℕ) : collatzStep^[d*u] y = y := by
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.mul_succ,Function.iterate_add_apply,h,ih]
  obtain ⟨u,hu⟩ := hy y
  have hlt := hu (d*u) (Nat.le_mul_of_pos_left u hd)
  rw [hloop] at hlt
  exact (Nat.lt_irrefl y) hlt

private def F (n : ℕ) : ℕ := if n%2=0 then n/2 else (3*n+1)/2

private theorem shortcutToOrdinary (t x : ℕ) :
    ∃ d : ℕ, t ≤ d ∧ collatzStep^[d] x = F^[t] x := by
  have single (z : ℕ) : ∃ d : ℕ, 1 ≤ d ∧ collatzStep^[d] z = F z := by
    by_cases he : z%2=0
    · exact ⟨1,le_rfl,by rw [Function.iterate_one, F, if_pos he, stepEven z he]⟩
    · refine ⟨2,by decide,?_⟩
      have hp : (3*z+1)%2=0 := by omega
      rw [show 2=1+1 by decide,Function.iterate_succ_apply,Function.iterate_one,
        stepOdd z (by omega),stepEven _ hp,F,if_neg he]
  induction t with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    obtain ⟨d,hd,heq⟩ := ih
    obtain ⟨i,hi,hs⟩ := single (F^[t] x)
    refine ⟨i+d,by omega,?_⟩
    rw [Function.iterate_add_apply,heq,hs,Function.iterate_succ_apply']

private theorem sameBandNoDyadicCollision
    (X u v a b : ℕ) (hu : X<u ∧ u≤2*X) (hv : X<v ∧ v≤2*X)
    (h : 2^a*u=2^b*v) : u=v := by
  have forward (x z i j : ℕ) (hx : x≤2*X) (hz : X<z) (hij : i≤j)
      (hEq : 2^i*x=2^j*z) : x=z := by
    let d := j-i
    have hd : 2^j = 2^i * 2^d := by rw [←pow_add,Nat.add_sub_of_le hij]
    have heq' : x=2^d*z := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i)
      rwa [←mul_assoc,←hd]
    by_cases hzero : d=0
    · simpa [hzero] using heq'
    · have hpow : 2 ≤ (2:ℕ)^d :=
        Nat.pow_le_pow_right Nat.zero_lt_two (Nat.pos_of_ne_zero hzero)
      have hbig := Nat.mul_le_mul_right z hpow
      omega
  rcases le_total a b with ha | hb
  · exact forward _ _ _ _ hu.2 hv.1 ha h
  · exact (forward _ _ _ _ hv.2 hu.1 hb h.symm).symm

theorem solution (y X : ℕ) (hy : 0 < y) (hyX : y ≤ X) (hunit : y%3≠0)
    (hescape : ∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u≤t → H < collatzStep^[t] y) :
    ∃ A : Finset ℕ,
      (475:ℝ)*(X:ℝ)^(3/4:ℝ) ≤ 10000*(A.card:ℝ)*(y:ℝ)^(3/4:ℝ) ∧
      ∀ x ∈ A, x%32=27 ∧ x≤2^53*X ∧
        (∃ t : ℕ, collatzStep^[t] x=y) ∧
        (∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u≤t → H < collatzStep^[t] x) := by
  classical
  have hnop (t : ℕ) (ht : 0 < t) : F^[t] y ≠ y := by
    intro heq
    obtain ⟨d,hd,hs⟩ := shortcutToOrdinary t y
    exact escapingNoReturn hescape (ht.trans_le hd) (hs.trans heq)
  obtain ⟨base, hbase, hcount⟩ :=
    collatz_nonperiodic_units_have_many_ancestors_in_double_size_bands y X hy hyX hunit hnop
  have hlifts (z : {x : ℕ // x ∈ base}) :
      ∃ x e : ℕ, 0<x ∧ x%32=27 ∧ x≤2^52*z.val ∧ e≤53 ∧ collatzStep^[9] x=2^e*z.val := by
    have h := (hbase z.val z.property).2.2.1
    exact collatz_unit_reaches_by_dyadic_lift_in_27_mod32 _
      (fun d => h (Nat.mod_eq_zero_of_dvd d))
  choose lift e cert using hlifts
  have hinj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext
    have hEq : 2^(e a)*a.val=2^(e b)*b.val := by
      rw [←(cert a).2.2.2.2,←(cert b).2.2.2.2,hab]
    have ha := hbase a.val a.property
    have hb := hbase b.val b.property
    exact sameBandNoDyadicCollision X a.val b.val (e a) (e b)
      ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ hEq
  refine ⟨base.attach.image lift,?_,?_⟩
  · rwa [Finset.card_image_of_injective _ hinj,Finset.card_attach]
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_,hclass,hsize,_,hEq⟩ := cert a
    obtain ⟨k,hk⟩ := (hbase a.val a.property).2.2.2
    change F^[k] a.val = y at hk
    obtain ⟨j,_,hj⟩ := shortcutToOrdinary k a.val
    have hbound : lift a ≤ 2^53*X := by
      calc
        _ ≤ 2^52*a.val := hsize
        _ ≤ 2^52*(2*X) := Nat.mul_le_mul_left _ (hbase a.val a.property).2.1
        _ = 2^53*X := by rw [pow_succ (2:ℕ) 52,mul_assoc]
    have hreach : collatzStep^[j+(e a+9)] (lift a)=y := by
      rw [Function.iterate_add_apply,Function.iterate_add_apply,hEq,halvePow,hj,hk]
    exact ⟨hclass,hbound,⟨_,hreach⟩,escapeOfHit hreach hescape⟩

