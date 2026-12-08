-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.four_factorial_probability
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T03:36:48.204996+00:00
-- url     : https://prove2.me/submissions/a1ba106e-f244-47d0-aef1-aa84725cca96

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
open Finset
open scoped BigOperators

theorem solution
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (K k : ℕ) (f : X → Option ℕ) (η : ℚ) (hk : k≤K)
    (law : ∀ j≤K, (((Finset.univ.filter (fun x : X => f x = some j)).card : ℚ) /
      (Fintype.card X : ℚ)) = η/(3*(j.factorial:ℚ))) :
    (((Finset.univ.filter (fun x : Fin 4 → X =>
      (∀ i, (f (x i)).isSome = true) ∧ ∑ i, (f (x i)).getD 0 = k)).card : ℚ) /
      (Fintype.card X : ℚ)^4) =
    (η/3)^4 * (4:ℚ)^k/(k.factorial:ℚ) := by
  classical
  let S := Finset.piAntidiag (Finset.univ : Finset (Fin 4)) k
  let F (v : Fin 4 → ℕ) : Finset (Fin 4 → X) :=
    Fintype.piFinset (fun i => Finset.univ.filter (fun x : X => f x=some (v i)))
  have he : Finset.univ.filter (fun x : Fin 4 → X =>
      (∀ i, (f (x i)).isSome = true) ∧ ∑ i, (f (x i)).getD 0 = k) = S.biUnion F := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,S,F,Finset.mem_piAntidiag,Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨fun i => (f (x i)).getD 0,⟨h2,by simp⟩,?_⟩
      intro i
      specialize h1 i
      cases h : f (x i) <;> simp_all
    · rintro ⟨v,⟨hv,_⟩,hx⟩
      exact ⟨fun i => by rw [hx i]; rfl, by simp only [hx,Option.getD_some]; exact hv⟩
  have hd : (S : Set (Fin 4 → ℕ)).PairwiseDisjoint F := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply hne
    funext i
    have hv' := Fintype.mem_piFinset.mp hx i
    have hw' := Fintype.mem_piFinset.mp hy i
    have h₁ := (Finset.mem_filter.mp hv').2
    have h₂ := (Finset.mem_filter.mp hw').2
    rw [h₁] at h₂
    exact Option.some.inj h₂
  have hN : (Fintype.card X : ℚ) ≠ 0 := by positivity
  rw [he,Finset.card_biUnion hd,Nat.cast_sum,Finset.sum_div]
  have hfactor (v : Fin 4 → ℕ) (hv : v ∈ S) : 
      ((F v).card:ℚ)/(Fintype.card X:ℚ)^4 =
        (η/3)^4 * ∏ i : Fin 4, (1:ℚ)/(v i).factorial := by
    have hsum : ∑ i : Fin 4, v i = k := (Finset.mem_piAntidiag.mp hv).1
    have hle (i : Fin 4) : v i≤K := by
      have hh : v i≤ ∑ j : Fin 4, v j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    unfold F
    rw [Fintype.card_piFinset,Nat.cast_prod]
    have hden : (Fintype.card X:ℚ)^4 = ∏ i : Fin 4, (Fintype.card X:ℚ) := by simp
    rw [hden,←Finset.prod_div_distrib]
    simp_rw [law _ (hle _)]
    simp only [show ∀ j:ℕ, η/(3*(j.factorial:ℚ)) = (η/3)*(1/(j.factorial:ℚ)) by intro j; ring]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [Finset.sum_congr rfl hfactor,←Finset.mul_sum]
  have hconv : (∑ v ∈ S, ∏ i : Fin 4, (1:ℚ)/(v i).factorial) = (4:ℚ)^k/(k.factorial:ℚ) := by
    have hm := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin 4)) (fun _ => (1:ℚ)) k
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      one_pow,Finset.prod_const_one,mul_one] at hm
    calc
      _ = ∑ v ∈ S, (Nat.multinomial Finset.univ v : ℚ)/(k.factorial:ℚ) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hsum : ∑ i : Fin 4, v i = k := (Finset.mem_piAntidiag.mp hv).1
        have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin 4)) v
        rw [hsum] at hnat
        have hcast : (∏ i : Fin 4, ((v i).factorial : ℚ)) * (Nat.multinomial Finset.univ v : ℚ) = (k.factorial:ℚ) := by exact_mod_cast hnat
        rw [Finset.prod_div_distrib,Finset.prod_const_one]
        have hpos : (∏ i : Fin 4, ((v i).factorial : ℚ)) ≠ 0 := by positivity
        have hk : (k.factorial:ℚ) ≠ 0 := by positivity
        field_simp
        simpa [mul_comm] using hcast.symm
      _ = _ := by rw [←Finset.sum_div]; congr 1; exact hm.symm
  rw [hconv]
  ring
