-- Prove2me | solution 1 for ErdosStraus242.eight_prime_layer_progressions
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T13:18:30.963+00:00
-- url     : https://prove2.me/submissions/2fdabe00-79f9-4c83-9148-54f24117193e

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242
import Theorems.hex_4d.hex_43.Thm_ErdosStraus242_one_congruence_layer_certificate
private abbrev ESprop (p : ℕ) := ∃ X Y Z : ℕ, 1 ≤ X ∧ X < Y ∧ Y < Z ∧ (4/p : ℚ) = 1/X+1/Y+1/Z
private structure Row where
  j : ℕ
  step : ℕ
  depth : ℕ
  r : ℕ
  s : ℕ
private def valid (a : Row) : Bool :=
  let p := 9240*a.j+2521
  let x := (p+a.r)/4
  let v := 2310*a.step
  decide (2<a.r ∧ a.r<p ∧ 0<x ∧ p+a.r=4*x ∧ a.r.Coprime (p*x) ∧
    a.s ∣ x^2 ∧ a.s ∣ (2*x*v) ∧ a.s ∣ v^2 ∧ a.r ∣ v ∧
    (a.r ∣ x+a.s ∨ a.r ∣ p*x+a.s))
private theorem row_ok (a : Row) (hv : valid a=true) (u : ℕ) : ESprop (9240*(a.j+a.step*u)+2521) := by
  let p:=9240*a.j+2521
  let x:=(p+a.r)/4
  let v:=2310*a.step
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) = true at hv
  obtain ⟨hr,hp,hx,he,hc,h0,h1,h2,h3,ht⟩ := of_decide_eq_true hv
  change a.r<p at hp
  change 0<x at hx
  change p+a.r=4*x at he
  change a.r.Coprime (p*x) at hc
  change a.s ∣ x^2 at h0
  change a.s ∣ 2*x*v at h1
  change a.s ∣ v^2 at h2
  change a.r ∣ v at h3
  change a.r ∣ x+a.s ∨ a.r ∣ p*x+a.s at ht
  let k := a.j+a.step*u
  have hk : k=a.j+a.step*u := rfl
  let X:=x+v*u
  let N:=p+4*v*u
  have hn : N=9240*k+2521 := by dsimp [N,p,v];rw [hk];ring
  change ESprop (9240*k+2521)
  rw [←hn]
  have hvs : a.s ∣ X^2 := by
    dsimp [X]
    rw [show (x+v*u)^2=x^2+(2*x*v)*u+v^2*u^2 by ring]
    exact dvd_add (dvd_add h0 (dvd_mul_of_dvd_left h1 _)) (dvd_mul_of_dvd_left h2 _)
  have xs : X ≡ x [MOD a.r] := by
    obtain ⟨c,h⟩ := h3
    dsimp [X];rw [h];unfold Nat.ModEq
    rw [show a.r*c*u=(c*u)*a.r by ring,Nat.add_mul_mod_self_right]
  have ns : N ≡ p [MOD a.r] := by
    obtain ⟨c,h⟩ := h3
    dsimp [N];rw [h];unfold Nat.ModEq
    rw [show 4*(a.r*c)*u=(4*c*u)*a.r by ring,Nat.add_mul_mod_self_right]
  have same := ns.mul xs
  have hc' : a.r.Coprime (N*X) := by
    change a.r.gcd (N*X)=1
    rw [Nat.gcd_comm,same.gcd_eq,Nat.gcd_comm];exact hc
  obtain ⟨w,hw⟩ := hvs
  have hn' : a.r<N := by dsimp [N];omega
  have hx' : 0<X := by dsimp [X];omega
  have line : N+a.r=4*X := by dsimp [N,X];nlinarith only [he]
  rcases ht with h|h
  · apply ErdosStraus242.one_congruence_layer_certificate N X a.r (N*a.s) (N*w) hr hn' hx' line hc'
    · rw [mul_pow,hw];ring
    · rw [←Nat.mul_add];exact dvd_mul_of_dvd_right (((xs.add_right a.s).dvd_iff (dvd_refl _)).2 h) _
  · apply ErdosStraus242.one_congruence_layer_certificate N X a.r a.s (N^2*w) hr hn' hx' line hc'
    · rw [mul_pow,hw];ring
    · exact ((same.add_right a.s).dvd_iff (dvd_refl _)).2 h

theorem solution (t : ℕ) :
    ErdosStraus242.IsErdosStraus (2521+286440*t) ∧
    ErdosStraus242.IsErdosStraus (252001+191110920*t) ∧
    ErdosStraus242.IsErdosStraus (270481+434280*t) ∧
    ErdosStraus242.IsErdosStraus (30241+55061160*t) ∧
    ErdosStraus242.IsErdosStraus (279721+619080*t) ∧
    ErdosStraus242.IsErdosStraus (917281+183035160*t) ∧
    ErdosStraus242.IsErdosStraus (11761+1459920*t) ∧
    ErdosStraus242.IsErdosStraus (171968161+316737960*t) := by

  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have H := row_ok ⟨0,31,0,31,44⟩ (by decide +kernel) t
    change ESprop (9240*(0+31*t)+2521) at H
    rw [show 9240*(0+31*t)+2521 = 2521+286440*t by ring] at H
    exact H
  · have H := row_ok ⟨27,20683,0,43,481⟩ (by decide +kernel) t
    change ESprop (9240*(27+20683*t)+2521) at H
    rw [show 9240*(27+20683*t)+2521 = 252001+191110920*t by ring] at H
    exact H
  · have H := row_ok ⟨29,47,0,47,1⟩ (by decide +kernel) t
    change ESprop (9240*(29+47*t)+2521) at H
    rw [show 9240*(29+47*t)+2521 = 270481+434280*t by ring] at H
    exact H
  · have H := row_ok ⟨3,5959,0,59,303⟩ (by decide +kernel) t
    change ESprop (9240*(3+5959*t)+2521) at H
    rw [show 9240*(3+5959*t)+2521 = 30241+55061160*t by ring] at H
    exact H
  · have H := row_ok ⟨30,67,0,67,1⟩ (by decide +kernel) t
    change ESprop (9240*(30+67*t)+2521) at H
    rw [show 9240*(30+67*t)+2521 = 279721+619080*t by ring] at H
    exact H
  · have H := row_ok ⟨99,19809,0,71,30132⟩ (by decide +kernel) t
    change ESprop (9240*(99+19809*t)+2521) at H
    rw [show 9240*(99+19809*t)+2521 = 917281+183035160*t by ring] at H
    exact H
  · have H := row_ok ⟨1,158,0,79,200⟩ (by decide +kernel) t
    change ESprop (9240*(1+158*t)+2521) at H
    rw [show 9240*(1+158*t)+2521 = 11761+1459920*t by ring] at H
    exact H
  · have H := row_ok ⟨18611,34279,0,83,8357881⟩ (by decide +kernel) t
    change ESprop (9240*(18611+34279*t)+2521) at H
    rw [show 9240*(18611+34279*t)+2521 = 171968161+316737960*t by ring] at H
    exact H
