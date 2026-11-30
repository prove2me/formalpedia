-- Prove2me | solution 1 for GRH.large_sieve_for_prime_residue_deviations_on_translated_intervals
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:00:54.6478+00:00
-- url     : https://prove2.me/submissions/79aa6d45-e66c-47d1-befb-731a1ae16852

import Definitions.hex_37.hex_5d.Def_GRH_MaximalMoebius
import Definitions.hex_a8.hex_cb.Def_GRH_AdditiveMoebiusSpectrum
import Theorems.hex_05.hex_ab.Thm_LargeSieve_analytic_large_sieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset GRH.AdditiveMoebiusSpectrum GRH.MaximalMoebius

local instance primeNonzero (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

/- Fourier orthogonality and Farey separation follow the accepted progression proofs
https://prove2.me/submissions/fce99dad-3a58-411e-96c6-57fd5088a0df and
https://prove2.me/submissions/365f47be-8496-474e-89c4-fe5124c4b0cc. -/
private theorem phaseAt {q : ℕ} [NeZero q] (h : ZMod q) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (angle h : ℝ))) =
      ZMod.stdAddChar ((n : ZMod q)*h) := by
  have e := ZMod.stdAddChar_coe (N:=q) ((n * h.val : ℕ) : ℤ)
  push_cast at e
  rw [ZMod.natCast_zmod_val] at e
  rw [e]
  unfold angle
  push_cast
  congr 1
  ring

private theorem orthogonal {q : ℕ} [NeZero q] (t : ZMod q) :
    ∑ k : ZMod q, ZMod.stdAddChar (t*k) = if t=0 then (q : ℂ) else 0 := by
  classical
  by_cases h : t=0
  · simp [h,ZMod.card]
  · rw [if_neg h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)
private noncomputable def fft {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (h : ZMod q) : ℂ :=
  ∑ a : ZMod q, (f a : ℂ)*ZMod.stdAddChar (a*h)

private theorem invertTable {q : ℕ} [NeZero q] (f : ZMod q → ℝ) (a : ZMod q) :
    (q : ℂ)*(f a : ℂ) = ∑ h : ZMod q, ZMod.stdAddChar (-(a*h))*fft f h := by
  classical
  simp_rw [fft,mul_sum]
  rw [sum_comm]
  have prod (b h : ZMod q) :
      ZMod.stdAddChar (-(a*h))*((f b : ℂ)*ZMod.stdAddChar (b*h)) =
      (f b : ℂ)*ZMod.stdAddChar ((b-a)*h) := by
    rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [prod,← mul_sum,orthogonal,sub_eq_zero,mul_ite,mul_zero]
  simp [mul_comm]

open scoped ComplexConjugate

private theorem parseval {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    ∑ h : ZMod q, ‖fft f h‖^2 = (q : ℝ)*∑ a : ZMod q, (f a)^2 := by
  classical
  have cj (t : ZMod q) : conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  have cs (h : ZMod q) : conj (fft f h) = ∑ a : ZMod q, (f a : ℂ)*ZMod.stdAddChar (-(a*h)) := by
    simp only [fft,map_sum,map_mul,Complex.conj_ofReal,cj]
  have HH : (∑ h : ZMod q, ((‖fft f h‖^2 : ℝ) : ℂ)) = (q : ℂ)*∑ a : ZMod q, (f a : ℂ)^2 := by
    calc
      _ = ∑ h : ZMod q, conj (fft f h)*fft f h := by
        apply sum_congr rfl
        intro h _
        simpa using (Complex.conj_mul' (fft f h)).symm
      _ = ∑ a : ZMod q, (f a : ℂ) * ∑ h : ZMod q, ZMod.stdAddChar (-(a*h))*fft f h := by
        simp_rw [cs,sum_mul,mul_assoc,mul_sum]
        rw [sum_comm]
      _ = _ := by
        simp_rw [← invertTable]
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        ring
  exact_mod_cast HH
private theorem fareyDistance {Q : ℕ} (hQ : 2 ≤ Q) {x y : ℚ}
    (hx : 0 ≤ x ∧ x < 1 ∧ x.den ≤ Q) (hy : 0 ≤ y ∧ y < 1 ∧ y.den ≤ Q)
    (hne : x ≠ y) (k : ℤ) : 1/(Q : ℝ)^2 ≤ |(x : ℝ) - (y : ℝ) - k| := by
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast hx.1
  have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast hy.1
  have hx1 : (x : ℝ) < 1 := by exact_mod_cast hx.2.1
  have hy1 : (y : ℝ) < 1 := by exact_mod_cast hy.2.1
  have he : (x : ℝ)-(y : ℝ)-(k : ℝ) ≠ 0 := by
    intro e
    have lk : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    have uk : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    have z : k=0 := by omega
    subst k
    have eq : (x : ℝ)=(y : ℝ) := by norm_num at e; linarith
    exact hne (by exact_mod_cast eq)
  let v : ℤ := x.num*y.den - y.num*x.den - k*x.den*y.den
  let d : ℝ := (x.den : ℝ)*y.den
  have hxden : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hyden : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  have hd : 0 < d := mul_pos hxden hyden
  have hw : ((x : ℝ)-(y : ℝ)-(k : ℝ))*d = v := by
    dsimp [d,v]
    rw [Rat.cast_def x,Rat.cast_def y]
    push_cast
    field_simp
  have hv : v ≠ 0 := by
    intro h
    have h' : ((x : ℝ)-(y : ℝ)-(k : ℝ))*d = 0 := by rw [hw,h,Int.cast_zero]
    exact (mul_ne_zero he hd.ne') h'
  have hab : (1 : ℤ) ≤ |v| := by
    have := abs_pos.mpr hv
    omega
  have hval : (1 : ℝ) ≤ |(x : ℝ)-(y : ℝ)-k| * d := by
    rw [← abs_of_pos hd,← abs_mul,hw]
    exact_mod_cast hab
  have hQ' : 0 < (Q : ℝ)^2 := by
    have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    positivity
  have hdQ : d ≤ (Q : ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul (by exact_mod_cast hx.2.2) (by exact_mod_cast hy.2.2)
      hyden.le (Nat.cast_nonneg Q)
  exact (div_le_iff₀ hQ').2 (hval.trans (mul_le_mul_of_nonneg_left hdQ (abs_nonneg _)))
private noncomputable def primeAngles (p : Nat.Primes) : Finset ℚ :=
  haveI : NeZero p.val := ⟨p.property.ne_zero⟩
  ((univ : Finset (ZMod p.val)).erase 0).image angle

private theorem angleInj {q : ℕ} [NeZero q] : Function.Injective (@angle q) := by
  intro a b eq
  unfold angle at eq
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ev := (div_left_inj' hq).mp eq
  exact ZMod.val_injective q (by exact_mod_cast ev)

private theorem primeDen (p : Nat.Primes) (h : ZMod p.val) (hn : h ≠ 0) :
    (angle h).den = p.val := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  have hv : 0 < h.val := Nat.pos_of_ne_zero fun e => hn ((ZMod.val_eq_zero h).mp e)
  have hc : Nat.Coprime h.val p.val := (p.property.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hv (ZMod.val_lt h))).symm
  have H := Rat.den_div_eq_of_coprime (a:=(h.val : ℤ)) (b:=(p.val : ℤ))
    (by exact_mod_cast p.property.pos) (by simpa only [Int.natAbs_natCast] using hc)
  unfold angle
  simp only [Int.cast_natCast] at H
  exact Int.ofNat.inj H

private theorem primeAngleBounds (p : Nat.Primes) {x : ℚ} (hx : x ∈ primeAngles p) :
    0 ≤ x ∧ x < 1 ∧ x.den=p.val := by
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
  have hp : (0 : ℚ) < p.val := by exact_mod_cast p.property.pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_lt_one hp).2 (by exact_mod_cast ZMod.val_lt h),
    primeDen p h (mem_erase.mp hh).1⟩
private noncomputable def trig (L : ℕ) (c : ℕ → ℝ) (x : ℚ) : ℂ :=
  ∑ n ∈ range L, (c n:ℂ)*Complex.exp (2*Real.pi*Complex.I*((n:ℝ)*(x:ℝ)))

private theorem frequencyEnergy (Q L : ℕ) (hQ : 2 ≤ Q) (A : Finset ℚ)
    (hA : ∀ x ∈ A, 0 ≤ x ∧ x < 1 ∧ x.den ≤ Q) (c : ℕ → ℝ) :
    (∑ x ∈ A, ‖trig L c x‖^2) ≤ ((Q:ℝ)^2+13*L)*(∑ n ∈ range L, (c n)^2) := by
  classical
  let e := (Fintype.equivFin (↥A)).symm
  let α := fun i => ((e i).val : ℝ)
  have sep : ∀ i j, i ≠ j → 1/(Q:ℝ)^2 ≤ |α i-α j-round (α i-α j)| := by
    intro i j ne
    exact fareyDistance hQ (hA _ (e i).property) (hA _ (e j).property)
      (fun h => ne (e.injective (Subtype.ext h))) _
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq2 : 0 < (Q:ℝ)^2 := by positivity
  have half : 1/(Q:ℝ)^2 ≤ 1/2 := (div_le_iff₀ hq2).mpr (by nlinarith [sq_nonneg ((Q:ℝ)-2)])
  have bound := LargeSieve.analytic_large_sieve (N:=L) (fun n => (c n:ℂ)) sep (by positivity) half
  have reindex : (∑ x ∈ A, ‖trig L c x‖^2) = ∑ i, ‖trig L c (e i).val‖^2 := by
    calc
      _ = ∑ x : ↥A, ‖trig L c x.val‖^2 := by rw [← A.sum_attach (fun x => ‖trig L c x‖^2),attach_eq_univ]
      _ = _ := (Equiv.sum_comp e (fun x : ↥A => ‖trig L c x.val‖^2)).symm
  rw [reindex]
  simpa only [trig,α,one_div,inv_inv,Complex.norm_real,Real.norm_eq_abs,sq_abs] using bound

private noncomputable def table (p : Nat.Primes) (L : ℕ) (c : ℕ → ℝ) (a : ZMod p.val) : ℝ :=
  ∑ n ∈ range L, if (n:ZMod p.val)=a then c n else 0

private theorem primeInterval (p : Nat.Primes) (h L : ℕ) (c : ℕ → ℝ) :
    (p.val:ℝ)*(∑ a : ZMod p.val, (intervalDeviation ⟨p,a⟩ h L c)^2) =
      ∑ x ∈ primeAngles p, ‖trig L c x‖^2 := by
  classical
  let m := (∑ n ∈ range L, c n)/(p.val:ℝ)
  let f := fun a : ZMod p.val => table p L c a-m
  have shift (a : ZMod p.val) : intervalDeviation ⟨p,a⟩ h L c = f (a-(h:ZMod p.val)) := by
    unfold intervalDeviation f table m
    apply congrArg (fun v : ℝ => v-_)
    apply sum_congr rfl
    intro n _
    have e : ((h+n:ℕ):ZMod p.val)=a ↔ (n:ZMod p.val)=a-(h:ZMod p.val) := by
      rw [eq_sub_iff_add_eq,Nat.cast_add,add_comm]
    simp only [e]
  have shsum : (∑ a : ZMod p.val, (intervalDeviation ⟨p,a⟩ h L c)^2) =
      ∑ a : ZMod p.val, (f a)^2 := by
    simp_rw [shift]
    exact (Equiv.subRight (h:ZMod p.val)).sum_comp (fun a => (f a)^2)
  have hq : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have rows : (∑ a : ZMod p.val, table p L c a)=∑ n ∈ range L, c n := by
    unfold table
    rw [sum_comm]
    simp
  have hsum : (∑ a : ZMod p.val, f a)=0 := by
    simp only [f,sum_sub_distrib,rows,sum_const,card_univ,ZMod.card,nsmul_eq_mul,m]
    field_simp
    ring
  have hz : fft f 0=0 := by simp [fft,← Complex.ofReal_sum,hsum]
  have mode (b : ZMod p.val) (hn : b ≠ 0) : fft f b = trig L c (angle b) := by
    have orth : ∑ a : ZMod p.val, ZMod.stdAddChar (a*b)=0 := by
      simpa only [mul_comm _ b,if_neg hn] using orthogonal b
    have tr : trig L c (angle b)=fft (table p L c) b := by
      simp only [trig,phaseAt,fft,table,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
        sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun n _ => by simp)
    rw [tr]
    simp only [fft,f,Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,orth,mul_zero,sub_zero]
  rw [shsum,← parseval]
  unfold primeAngles
  rw [sum_image (fun _ _ _ _ eq => angleInj eq)]
  have erase := (sum_erase_add univ (fun b : ZMod p.val => ‖fft f b‖^2) (mem_univ 0)).symm
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at erase
  exact erase.trans (sum_congr rfl (fun b hb => by rw [mode b (mem_erase.mp hb).1]))

theorem solution (Q h L : ℕ) (hQ : 0 < Q) (P : Finset Nat.Primes)
    (hp : ∀ p ∈ P, Q < p.val ∧ p.val ≤ 2*Q) (c : ℕ → ℝ) :
    (∑ i ∈ classes P, (i.1.val:ℝ)*(intervalDeviation i h L c)^2) ≤
      (4*(Q:ℝ)^2+13*L)*(∑ n ∈ range L, (c n)^2) := by
  classical
  have hd : (P : Set Nat.Primes).PairwiseDisjoint primeAngles := by
    intro p _ r _ hpr
    apply disjoint_left.mpr
    intro x hx hy
    exact hpr (Subtype.ext ((primeAngleBounds p hx).2.2.symm.trans (primeAngleBounds r hy).2.2))
  let A := P.biUnion primeAngles
  have hA (x : ℚ) (hx : x ∈ A) : 0 ≤ x ∧ x < 1 ∧ x.den ≤ 2*Q := by
    obtain ⟨p,hp',hx'⟩ := mem_biUnion.mp hx
    obtain ⟨hx0,hx1,he⟩ := primeAngleBounds p hx'
    exact ⟨hx0,hx1,he.le.trans (hp p hp').2⟩
  calc
    _ = ∑ p ∈ P, (p.val:ℝ)*∑ a : ZMod p.val, (intervalDeviation ⟨p,a⟩ h L c)^2 := by
      rw [classes,sum_sigma]
      simp_rw [mul_sum]
    _ = ∑ p ∈ P, ∑ x ∈ primeAngles p, ‖trig L c x‖^2 := sum_congr rfl (fun p _ => primeInterval p h L c)
    _ = ∑ x ∈ A, ‖trig L c x‖^2 := (sum_biUnion hd).symm
    _ ≤ (((2*Q:ℕ):ℝ)^2+13*L)*(∑ n ∈ range L, (c n)^2) :=
      frequencyEnergy (2*Q) L (by omega) A hA c
    _ = _ := by push_cast;ring
