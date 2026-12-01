-- Prove2me | solution 1 for collatz_three_inverse_runs_at_zero_precede_two_run_time_175
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-11-30T21:40:21.524801+00:00
-- url     : https://prove2.me/submissions/625a3022-76f1-4fc3-a815-a81bcb4dd2c4

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option Elab.async false
set_option linter.unnecessarySeqFocus false

namespace ThreeRunAffine

theorem oddpair (a : ℕ) (ha : 0<a) : collatzStep^[2] (2*a-1) = 3*a-1 := by
  change collatzStep (collatzStep (2*a-1)) = 3*a-1
  have h1 : collatzStep (2*a-1) = 6*a-2 := by
    simp only [collatzStep, Nat.even_iff]
    split <;> omega
  rw [h1]
  simp only [collatzStep, Nat.even_iff]
  split <;> omega

theorem pairs (h q : ℕ) (hq : 0<q) :
    collatzStep^[2*h] (2^h*q-1) = 3^h*q-1 := by
  induction h generalizing q with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega, Function.iterate_add_apply]
    rw [show 2^(h+1)*q = 2*(2^h*q) by ring, oddpair _ (Nat.mul_pos (Nat.pow_pos (by decide)) hq)]
    rw [show 3*(2^h*q)=2^h*(3*q) by ring, ih _ (by omega)]
    congr 1
    ring

theorem halves (e y : ℕ) : collatzStep^[e] (2^e*y) = y := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, show 2^(e+1)*y=2*(2^e*y) by ring]
    simpa [collatzStep, Nat.even_iff] using ih

theorem run (e h q y : ℕ) (hq : 0<q) (heq : 3^h*q=2^e*y+1) :
    collatzStep^[e+2*h] (2^h*q-1)=y := by
  rw [Function.iterate_add_apply, pairs _ _ hq, heq, Nat.add_sub_cancel, halves]

theorem progression (j : ℕ) :
    collatzStep^[31] (16777216*j+1798591) = 17006112*j+1823131 := by
  have h1 := run 3 3 (5038848*j+540187) (17006112*j+1823131) (by omega) (by omega)
  have h2 := run 3 3 (11943936*j+1280443) (40310784*j+4321495) (by omega) (by omega)
  have h3 := run 1 6 (262144*j+28103) (95551488*j+10243543) (by omega) (by omega)
  rw [show 31=9+(9+13) by decide, Function.iterate_add_apply, Function.iterate_add_apply]
  have h3' : collatzStep^[13] (16777216*j+1798591) = 95551488*j+10243543 := by
    convert h3 using 2 <;> omega
  have h2' : collatzStep^[9] (95551488*j+10243543) = 40310784*j+4321495 := by
    convert h2 using 2 <;> omega
  rw [h3',h2']
  convert h1 using 2 <;> omega
end ThreeRunAffine

namespace OldWitness
def n : ℕ := 12722394907
def quickStep (y : ℕ) := if y%2=0 then y/2 else 3*y+1
def audit : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, y => decide (n≤collatzMinPreimage 16 y) && audit f (quickStep y)

theorem spec {t f y : ℕ} (hf : t<f) (hc : audit f y = true) :
    n≤collatzMinPreimage 16 (collatzStep^[t] y) := by
  induction t generalizing f y with
  | zero =>
    cases f with
    | zero => omega
    | succ f => exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  | succ t ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [Function.iterate_succ_apply]
      apply ih (by omega : t<f)
      simpa [collatzStep, quickStep, Nat.even_iff] using (Bool.and_eq_true_iff.mp hc).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : audit 129 n = true := by decide +kernel

theorem preimages (t : ℕ) (ht : t≤128) : n≤collatzMinPreimage 16 (collatzStep^[t] n) :=
  spec (by omega : t<129) checked

theorem allfinite : ∀ a m : Fin 34, 3*2^(a.val+m.val)≤3^m.val →
   ¬3^m.val ∣ 2^a.val*(3*n+1)+1 := by decide +kernel

theorem avoid (a m : ℕ) (gain : 3*2^(a+m)≤3^m) : ¬ 3^m ∣ 2^a*(3*n+1)+1 := by
  intro dv
  have pos : 0<2^a := Nat.pow_pos (by decide)
  have b := Nat.le_of_dvd (by omega : 0<2^a*(3*n+1)+1) dv
  have hm : 2^m≤n := by
    by_contra! hm
    have mul := Nat.mul_le_mul_left (3*2^a) (show n+1≤2^m by omega)
    have lhs : 3*2^(a+m) = (3*2^a)*2^m := by ring
    have rhs : (3*2^a)*(n+1) = 2^a*(3*n+1)+2*2^a := by ring
    omega
  have mm : m<34 := by
    by_contra! mm
    have := Nat.pow_le_pow_right (by decide : 0<2) mm
    have : n<2^34 := by decide
    omega
  have am : a<m := by
    by_contra! am
    have cmp3 : 3^m ≤ 4^m := Nat.pow_le_pow_left (by decide) m
    have cmp4 : 4^m = 2^m * 2^m := by rw [show 4=2*2 by decide,Nat.mul_pow]
    have cmp2 := Nat.mul_le_mul_right (2^m) (Nat.pow_le_pow_right (by decide : 0<2) am)
    have : 2^a*2^m = 2^(a+m) := (Nat.pow_add ..).symm
    have p : 0<2^(a+m) := Nat.pow_pos (by decide)
    omega
  exact allfinite ⟨a, by omega⟩ ⟨m,mm⟩ gain dv
end OldWitness

namespace RunWitness

def n : ℕ := 12722394907

def thirds (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, m, u => P (m*u) && (u%3 != 0 || thirds P f (2*m) (u/3))

theorem thirds_spec (P : ℕ → Bool) {h f : ℕ} (hf : h < f) (m v : ℕ)
    (hc : thirds P f m (3^h * v) = true) :
    P (m * 2^h * v) = true := by
  induction h generalizing f m with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      simpa [thirds] using (Bool.and_eq_true_iff.mp hc).1
  | succ h ih =>
    cases f with
    | zero => omega
    | succ f =>
      have he : 3^(h+1)*v = 3*(3^h*v) := by ring
      rw [he] at hc
      have hr : thirds P f (2*m) (3^h*v) = true := by
        simpa [thirds] using (Bool.and_eq_true_iff.mp hc).2
      have hp := ih (by omega : h<f) (2*m) hr
      convert hp using 2 <;> ring

def doubles (P : ℕ → Bool) (bound : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, v => decide (bound ≤ v) || (P (v+1) && doubles P bound f (2*v))

theorem doubles_spec (P : ℕ → Bool) (bound : ℕ) {e f v : ℕ} (hf : e < f)
    (hcap : 2^e*v < bound) (hc : doubles P bound f v = true) :
    P (2^e*v+1) = true := by
  induction e generalizing f v with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      simp only [pow_zero, one_mul] at hcap ⊢
      have pair : P (v+1) = true ∧ doubles P bound f (2*v) = true := by
        simpa [doubles, Nat.not_le.mpr hcap] using hc
      exact pair.1
  | succ e ih =>
    cases f with
    | zero => omega
    | succ f =>
      have hv : v < bound := by
        have hv' : v ≤ 2^(e+1)*v := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        omega
      have hc' : doubles P bound f (2*v) = true := by
        have pair : P (v+1) = true ∧ doubles P bound f (2*v) = true := by
          simpa [doubles, Nat.not_le.mpr hv] using hc
        exact pair.2
      rw [show 2^(e+1)*v = 2^e*(2*v) by ring] at hcap ⊢
      exact ih (by omega) hcap hc'
def checkR (w : ℕ) : Bool := thirds (fun k => decide (n<k)) 43 1 w
def checkD (x1 : ℕ) : Bool := doubles checkR (n*n) 68 (x1-1)
def checkH (z : ℕ) : Bool := thirds checkD 85 1 z
def checkY (y : ℕ) : Bool := doubles checkH (n^4) 135 y

theorem cap (h v : ℕ) : 3^h * v ≤ (2^h * v)^2 := by
  calc
    3^h*v ≤ 4^h*v := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide) _)
    _ = (2^h)^2*v := by rw [← Nat.pow_mul, show 4^h= (2^2)^h by rfl, ← Nat.pow_mul, Nat.mul_comm 2 h]
    _ ≤ (2^h*v)^2 := by
      rw [Nat.mul_pow]
      apply Nat.mul_le_mul_left
      simpa [pow_two] using Nat.le_mul_self v

theorem checkY_sound (y e h d r u v : ℕ) (hy : 0<y) (hc : checkY y = true)
    (hz : 2^e*y+1=3^h*u)
    (hw : 2^d*(2^h*u-1)+1=3^r*v) : n < 2^r*v := by
  by_contra! hbad
  have hp (a : ℕ) : 0 < 2^a := Nat.pow_pos (by decide)
  have hu : 0<u := by
    by_contra! uu
    have uz : u=0 := by omega
    simp [uz] at hz
  have hv : 0<v := by
    by_contra! vv
    have vz : v=0 := by omega
    simp [vz] at hw
  have hxu : 1 < 2^h*u := by
    by_contra! hxu'
    have uu : u≤2^h*u := Nat.le_mul_of_pos_left _ (hp _)
    have hh : 2^h≤2^h*u := Nat.le_mul_of_pos_right _ hu
    have u1 : u=1 := by omega
    have h0 : h=0 := by
      by_contra! hn; have : 2^1 ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [h0,u1] at hz
    omega
  have cap2 : 3^r*v ≤ n*n := (cap r v).trans (by simpa [pow_two] using Nat.pow_le_pow_left hbad 2)
  have capX : 2^h*u ≤ n*n := by
    have : (2^h*u-1) ≤ 2^d*(2^h*u-1) := Nat.le_mul_of_pos_left _ (hp _)
    omega
  have cap1 : 3^h*u ≤ n^4 := (cap h u).trans (by
    calc
      (2^h*u)^2 ≤ (n*n)^2 := Nat.pow_le_pow_left capX 2
      _ = n^4 := by ring)
  have he : e<135 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) hh
    have := Nat.le_mul_of_pos_right (2^e) hy
    have : n^4 < 2^135 := by decide
    omega
  have hd : d<68 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) hh
    have := Nat.le_mul_of_pos_right (2^d) (by omega : 0<2^h*u-1)
    have : n*n < 2^68 := by decide
    omega
  have hh : h<85 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<3) hh
    have := Nat.le_mul_of_pos_right (3^h) hu
    have : n^4 < 3^85 := by decide
    omega
  have hr : r<43 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<3) hh
    have := Nat.le_mul_of_pos_right (3^r) hv
    have : n*n < 3^43 := by decide
    omega
  have h1 := doubles_spec checkH (n^4) he (by omega : 2^e*y<n^4) hc
  rw [hz] at h1
  have h2 : checkD (2^h*u) = true := by simpa using thirds_spec checkD hh 1 u h1
  have h3 := doubles_spec checkR (n*n) hd (by omega : 2^d*(2^h*u-1)<n*n) h2
  rw [hw] at h3
  have h4 := thirds_spec (fun k => decide (n<k)) hr 1 v h3
  simp at h4; omega

def quickStep (y : ℕ) := if y%2=0 then y/2 else 3*y+1

def audit : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, y => checkY y && audit f (quickStep y)

theorem audit_spec {t f y : ℕ} (hf : t<f) (hc : audit f y = true) :
    checkY (collatzStep^[t] y) = true := by
  induction t generalizing f y with
  | zero =>
    cases f with | zero => omega | succ f => exact (Bool.and_eq_true_iff.mp hc).1
  | succ t ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [Function.iterate_succ_apply]
      apply ih (by omega : t<f)
      simpa [collatzStep, quickStep, Nat.even_iff] using (Bool.and_eq_true_iff.mp hc).2

theorem orbit_pos (t y : ℕ) (hy : 0<y) : 0<collatzStep^[t] y := by
  induction t generalizing y with
  | zero => exact hy
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    simp only [collatzStep, Nat.even_iff]
    split <;> omega

theorem audit_join (p q y : ℕ) (h₁ : audit p y = true)
    (h₂ : audit q (quickStep^[p] y) = true) : audit (p+q) y = true := by
  induction p generalizing y with
  | zero => simpa using h₂
  | succ p ih =>
    rw [Function.iterate_succ_apply] at h₂
    rcases Bool.and_eq_true_iff.mp h₁ with ⟨a,b⟩
    rw [Nat.succ_add, audit, Bool.and_eq_true_iff]
    exact ⟨a, ih _ b h₂⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part0 : audit 5 12722394907 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part5 : audit 5 14312694271 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part10 : audit 5 96610686334 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part15 : audit 5 108687022127 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part20 : audit 5 733637399362 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part25 : audit 5 825342074284 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part30 : audit 5 928509833572 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part35 : audit 5 174095593795 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part40 : audit 5 195857543020 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part45 : audit 5 220339735900 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part50 : audit 5 247882202890 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part55 : audit 5 46477913042 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part60 : audit 5 52287652174 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part65 : audit 5 58823608697 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part70 : audit 5 66176559785 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part75 : audit 5 74448629759 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part80 : audit 5 502528250878 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part85 : audit 5 565344282239 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part90 : audit 5 3816073905118 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part95 : audit 5 4293083143259 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part100 : audit 5 4829718536167 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part105 : audit 5 32600600119132 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part110 : audit 5 36675675134026 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part115 : audit 5 6876689087630 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part120 : audit 5 7736275223585 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part125 : audit 5 8703309626534 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part130 : audit 5 9791223329852 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part135 : audit 5 11015126246086 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part140 : audit 5 12392017026848 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part145 : audit 5 387250532089 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part150 : audit 5 435656848601 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part155 : audit 5 490113954677 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part160 : audit 5 91896366502 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part165 : audit 5 103383412316 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part170 : audit 5 116306338858 = true := by decide +kernel

private theorem tail165 : audit 10 103383412316 = true := by
  apply audit_join 5 5 _ part165
  rw [show quickStep^[5] 103383412316 = 116306338858 by decide +kernel]
  exact part170

private theorem tail160 : audit 15 91896366502 = true := by
  apply audit_join 5 10 _ part160
  rw [show quickStep^[5] 91896366502 = 103383412316 by decide +kernel]
  exact tail165

private theorem tail155 : audit 20 490113954677 = true := by
  apply audit_join 5 15 _ part155
  rw [show quickStep^[5] 490113954677 = 91896366502 by decide +kernel]
  exact tail160

private theorem tail150 : audit 25 435656848601 = true := by
  apply audit_join 5 20 _ part150
  rw [show quickStep^[5] 435656848601 = 490113954677 by decide +kernel]
  exact tail155

private theorem tail145 : audit 30 387250532089 = true := by
  apply audit_join 5 25 _ part145
  rw [show quickStep^[5] 387250532089 = 435656848601 by decide +kernel]
  exact tail150

private theorem tail140 : audit 35 12392017026848 = true := by
  apply audit_join 5 30 _ part140
  rw [show quickStep^[5] 12392017026848 = 387250532089 by decide +kernel]
  exact tail145

private theorem tail135 : audit 40 11015126246086 = true := by
  apply audit_join 5 35 _ part135
  rw [show quickStep^[5] 11015126246086 = 12392017026848 by decide +kernel]
  exact tail140

private theorem tail130 : audit 45 9791223329852 = true := by
  apply audit_join 5 40 _ part130
  rw [show quickStep^[5] 9791223329852 = 11015126246086 by decide +kernel]
  exact tail135

private theorem tail125 : audit 50 8703309626534 = true := by
  apply audit_join 5 45 _ part125
  rw [show quickStep^[5] 8703309626534 = 9791223329852 by decide +kernel]
  exact tail130

private theorem tail120 : audit 55 7736275223585 = true := by
  apply audit_join 5 50 _ part120
  rw [show quickStep^[5] 7736275223585 = 8703309626534 by decide +kernel]
  exact tail125

private theorem tail115 : audit 60 6876689087630 = true := by
  apply audit_join 5 55 _ part115
  rw [show quickStep^[5] 6876689087630 = 7736275223585 by decide +kernel]
  exact tail120

private theorem tail110 : audit 65 36675675134026 = true := by
  apply audit_join 5 60 _ part110
  rw [show quickStep^[5] 36675675134026 = 6876689087630 by decide +kernel]
  exact tail115

private theorem tail105 : audit 70 32600600119132 = true := by
  apply audit_join 5 65 _ part105
  rw [show quickStep^[5] 32600600119132 = 36675675134026 by decide +kernel]
  exact tail110

private theorem tail100 : audit 75 4829718536167 = true := by
  apply audit_join 5 70 _ part100
  rw [show quickStep^[5] 4829718536167 = 32600600119132 by decide +kernel]
  exact tail105

private theorem tail95 : audit 80 4293083143259 = true := by
  apply audit_join 5 75 _ part95
  rw [show quickStep^[5] 4293083143259 = 4829718536167 by decide +kernel]
  exact tail100

private theorem tail90 : audit 85 3816073905118 = true := by
  apply audit_join 5 80 _ part90
  rw [show quickStep^[5] 3816073905118 = 4293083143259 by decide +kernel]
  exact tail95

private theorem tail85 : audit 90 565344282239 = true := by
  apply audit_join 5 85 _ part85
  rw [show quickStep^[5] 565344282239 = 3816073905118 by decide +kernel]
  exact tail90

private theorem tail80 : audit 95 502528250878 = true := by
  apply audit_join 5 90 _ part80
  rw [show quickStep^[5] 502528250878 = 565344282239 by decide +kernel]
  exact tail85

private theorem tail75 : audit 100 74448629759 = true := by
  apply audit_join 5 95 _ part75
  rw [show quickStep^[5] 74448629759 = 502528250878 by decide +kernel]
  exact tail80

private theorem tail70 : audit 105 66176559785 = true := by
  apply audit_join 5 100 _ part70
  rw [show quickStep^[5] 66176559785 = 74448629759 by decide +kernel]
  exact tail75

private theorem tail65 : audit 110 58823608697 = true := by
  apply audit_join 5 105 _ part65
  rw [show quickStep^[5] 58823608697 = 66176559785 by decide +kernel]
  exact tail70

private theorem tail60 : audit 115 52287652174 = true := by
  apply audit_join 5 110 _ part60
  rw [show quickStep^[5] 52287652174 = 58823608697 by decide +kernel]
  exact tail65

private theorem tail55 : audit 120 46477913042 = true := by
  apply audit_join 5 115 _ part55
  rw [show quickStep^[5] 46477913042 = 52287652174 by decide +kernel]
  exact tail60

private theorem tail50 : audit 125 247882202890 = true := by
  apply audit_join 5 120 _ part50
  rw [show quickStep^[5] 247882202890 = 46477913042 by decide +kernel]
  exact tail55

private theorem tail45 : audit 130 220339735900 = true := by
  apply audit_join 5 125 _ part45
  rw [show quickStep^[5] 220339735900 = 247882202890 by decide +kernel]
  exact tail50

private theorem tail40 : audit 135 195857543020 = true := by
  apply audit_join 5 130 _ part40
  rw [show quickStep^[5] 195857543020 = 220339735900 by decide +kernel]
  exact tail45

private theorem tail35 : audit 140 174095593795 = true := by
  apply audit_join 5 135 _ part35
  rw [show quickStep^[5] 174095593795 = 195857543020 by decide +kernel]
  exact tail40

private theorem tail30 : audit 145 928509833572 = true := by
  apply audit_join 5 140 _ part30
  rw [show quickStep^[5] 928509833572 = 174095593795 by decide +kernel]
  exact tail35

private theorem tail25 : audit 150 825342074284 = true := by
  apply audit_join 5 145 _ part25
  rw [show quickStep^[5] 825342074284 = 928509833572 by decide +kernel]
  exact tail30

private theorem tail20 : audit 155 733637399362 = true := by
  apply audit_join 5 150 _ part20
  rw [show quickStep^[5] 733637399362 = 825342074284 by decide +kernel]
  exact tail25

private theorem tail15 : audit 160 108687022127 = true := by
  apply audit_join 5 155 _ part15
  rw [show quickStep^[5] 108687022127 = 733637399362 by decide +kernel]
  exact tail20

private theorem tail10 : audit 165 96610686334 = true := by
  apply audit_join 5 160 _ part10
  rw [show quickStep^[5] 96610686334 = 108687022127 by decide +kernel]
  exact tail15

private theorem tail5 : audit 170 14312694271 = true := by
  apply audit_join 5 165 _ part5
  rw [show quickStep^[5] 14312694271 = 96610686334 by decide +kernel]
  exact tail10

private theorem tail0 : audit 175 12722394907 = true := by
  apply audit_join 5 170 _ part0
  rw [show quickStep^[5] 12722394907 = 14312694271 by decide +kernel]
  exact tail5

theorem checked : audit 175 n = true := tail0

theorem no_two_before_175 (t e h d : ℕ) (ht : t<175) :
    let y := collatzStep^[t] n
    let z := 2^e*y+1
    let x := 2^h*(z/3^h)-1
    let w := 2^d*x+1
    let r := w.factorization 3
    3^h ∣ z → n ≤ 2^r*(w/3^r)-1 := by
  dsimp only
  set y := collatzStep^[t] n
  set z := 2^e*y+1
  set x := 2^h*(z/3^h)-1
  set w := 2^d*x+1
  set r := w.factorization 3
  intro hd
  have hz : 2^e*y+1=3^h*(z/3^h) := (Nat.mul_div_cancel' hd).symm
  have hw : 2^d*(2^h*(z/3^h)-1)+1=3^r*(w/3^r) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd w 3)).symm
  have hc := audit_spec (by omega : t<175) checked
  have := checkY_sound y e h d r (z/3^h) (w/3^r) (orbit_pos t n (by decide)) hc hz hw
  omega
end RunWitness

set_option maxRecDepth 100000 in
theorem solution :
    (∀ j : ℕ, collatzStep^[31] (16777216*j+1798591) = 17006112*j+1823131) ∧
    (let n : ℕ := 12722394907
     let twoAt : ℕ → Prop := fun t => ∃ e h d : ℕ,
       let y := collatzStep^[t] n
       let z := 2^e*y+1
       let x := 2^h*(z/3^h)-1
       let w := 2^d*x+1
       let r := w.factorization 3
       3^h ∣ z ∧ 2^r*(w/3^r)-1<n
     (∀ t : ℕ, t≤128 → n≤collatzMinPreimage 16 (collatzStep^[t] n)) ∧
     (∀ a m : ℕ, 3*2^(a+m)≤3^m → ¬3^m ∣ 2^a*(3*n+1)+1) ∧
     (∀ t : ℕ, t<175 → ¬twoAt t) ∧ twoAt 175) := by

  refine ⟨ThreeRunAffine.progression, OldWitness.preimages, OldWitness.avoid, ?_, ?_⟩
  · intro t ht
    rintro ⟨e,h,d,divides,smaller⟩
    exact (Nat.not_lt.mpr (RunWitness.no_two_before_175 t e h d ht divides)) smaller
  · refine ⟨0, 1, 1, ?_⟩
    have at175 : collatzStep^[175] (12722394907 : ℕ) = 21807438536 := by decide +kernel
    dsimp only
    rw [at175]
    have fac : (29076584715 : ℕ).factorization 3 = 3 := by
      have criterion (k : ℕ) := Nat.Prime.pow_dvd_iff_le_factorization (k := k) (by decide : Nat.Prime 3)
          (by decide : (29076584715 : ℕ) ≠ 0)
      have low : 3 ≤ (29076584715 : ℕ).factorization 3 := (criterion 3).mp (by decide)
      have high : ¬ 4 ≤ (29076584715 : ℕ).factorization 3 := fun h => (by decide : ¬ (3:ℕ)^4 ∣ 29076584715) ((criterion 4).mpr h)
      omega
    change 3^1 ∣ (21807438537:ℕ) ∧ 2^((29076584715 : ℕ).factorization 3)*
      (29076584715/3^((29076584715 : ℕ).factorization 3))-1<12722394907
    rw [fac]
    decide
