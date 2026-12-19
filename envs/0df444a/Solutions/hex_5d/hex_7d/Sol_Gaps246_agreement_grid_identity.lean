-- Prove2me | solution 1 for Gaps246.agreement_grid_identity
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T08:00:59.812477+00:00
-- url     : https://prove2.me/submissions/7bd4e324-9e0d-47c8-9810-936868d7fa92

import Mathlib
import Definitions.hex_44.hex_f3.Def_PG246_PrimeKernel
import Definitions.hex_51.hex_d9.Def_PG246_PrimeGrid
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open Filter
open scoped Topology PrimeGaps
noncomputable section
/- Copyright (c) 2026 Axiom Math. Released under Apache 2.0.
   Adapted sieve setup from PrimeGapsLib with a direct finite kernel expansion. -/
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
open Finset
open scoped ArithmeticFunction.Moebius

namespace XC
open Finset
variable {k : ℕ}
abbrev Col (k : ℕ) := Option (Fin k)
def choices (i : Col k) : Finset (Col k) := {none, i}
lemma rep (d : Fin k → ℕ) (hd : Squarefree (∏ i, d i)) (p : ℕ) (hp : p.Prime) (i : Fin k) :
    shade d p = some i ↔ p ∣ d i := by
  classical
  unfold shade
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · intro he; rw [← he]; exact h.choose_spec
    · intro hi
      by_contra he
      have hcop := Nat.coprime_of_squarefree_mul (hd.squarefree_of_dvd
        (show d h.choose * d i ∣ ∏ j, d j from by
          rw [← mul_prod_erase _ d (mem_univ h.choose)]
          exact mul_dvd_mul_left _ (dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm he,mem_univ _⟩))))
      exact hp.one_lt.ne' ((hcop.coprime_dvd_left h.choose_spec).eq_one_of_dvd hi)
  · rename_i h
    exact iff_of_false (by simp) (fun hh => h ⟨i,hh⟩)

variable {P : Finset ℕ}
def make (a : P → Col k) (i : Fin k) : ℕ :=
  ∏ p : P, if a p = some i then p.val else 1

lemma make_dvd (pr : ∀ p : P, p.val.Prime) (a : P → Col k) (i) (p : P) :
    p.val ∣ make a i ↔ a p = some i := by
  unfold make
  rw [← prod_filter]
  constructor
  · intro ht
    obtain ⟨j,hj,hpj⟩ := (pr p).prime.exists_mem_finset_dvd ht
    have eq : p = j := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (pr p) (pr j)).mp hpj)
    rw [eq]; exact (mem_filter.mp hj).2
  · exact fun h => dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma factor (P : Finset ℕ) (pr : ∀ p : P, p.val.Prime)
    (n : ℕ) (hn : 0 < n) (hs : n.primeFactors ⊆ P) (f : ℕ → ℝ) :
    (∏ p ∈ n.primeFactors, f p) = ∏ p : P, if p.val ∣ n then f p.val else 1 := by
  rw [← prod_filter]
  symm
  refine prod_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (by intros; rfl)
  · exact fun p h => Nat.mem_primeFactors.mpr ⟨pr p,(mem_filter.mp h).2,hn.ne'⟩
  · exact fun p h => ⟨⟨p,hs h⟩,mem_filter.mpr ⟨mem_univ _,Nat.dvd_of_mem_primeFactors h⟩,rfl⟩

lemma make_eq (pr : ∀ p : P, p.val.Prime)
    (d : Fin k → ℕ) (hd : Squarefree (∏ i, d i))
    (hs : ∀ i, (d i).primeFactors ⊆ P) :
    make (fun p : P => shade d p.val) = d := by
  funext i
  have sq := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
  have h := factor P pr (d i) (Nat.pos_of_ne_zero sq.ne_zero) (hs i) (fun p => (p:ℝ))
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree sq] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h]
  unfold make
  rw [Nat.cast_prod]
  exact prod_congr rfl fun p _ => by simp [rep d hd _ (pr p)]

lemma submake (pr : ∀ p : P, p.val.Prime) (a b : P → Col k)
    (h : ∀ p, a p ∈ choices (b p)) : ∀ i, make a i ∣ make b i := by
  intro i
  unfold make
  refine prod_dvd_prod_of_dvd _ _ fun p _ => ?_
  have hh : a p = none ∨ a p = b p := by simpa [choices] using h p
  rcases hh with hh | hh <;> simp [hh]

lemma heq (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P) :
    (∏ i, ((d i).totient:ℝ)) =
    ∏ p : P, if shade d p.val = none then (1:ℝ) else (p.val:ℝ)-1 := by
  have h (i) : ((d i).totient:ℝ) =
      ∏ p : P, if shade d p.val = some i then (p.val:ℝ)-1 else 1 := by
    have sq := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
    have hn := Nat.pos_of_ne_zero sq.ne_zero
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,Nat.div_self hn,one_mul,Nat.cast_prod]
    refine Eq.trans ?_ ((factor P pr (d i) hn (hs i) (fun p => (p:ℝ)-1)).trans ?_)
    · exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    · exact prod_congr rfl fun p _ => by simp only [rep d hd _ (pr p)]
  simp_rw [h]
  rw [Finset.prod_comm (s := (univ : Finset (Fin k)))]
  refine prod_congr rfl fun p _ => ?_
  cases shade d p.val <;> simp

lemma phiEntry (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P) (m : Fin k) :
    ((d m).totient:ℝ) = ∏ p : P, if shade d p.val = some m then (p.val:ℝ)-1 else 1 := by
  have h (i) : ((d i).totient:ℝ) =
      ∏ p : P, if shade d p.val = some i then (p.val:ℝ)-1 else 1 := by
    have sq := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
    have hn := Nat.pos_of_ne_zero sq.ne_zero
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,Nat.div_self hn,one_mul,Nat.cast_prod]
    refine Eq.trans ?_ ((factor P pr (d i) hn (hs i) (fun p => (p:ℝ)-1)).trans ?_)
    · exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    · exact prod_congr rfl fun p _ => by simp only [rep d hd _ (pr p)]
  exact h m

lemma strip_some (m i : Fin k) (h : i ≠ m) (x : Col k) :
    stripM m x = some i ↔ x = some i := by
  unfold stripM
  split
  · rename_i e; simp [e,h.symm]
  · rfl
lemma strip_eq (m : Fin k) (x y : Col k)
    (h : ∀ i, i ≠ m → (x = some i ↔ y = some i)) :
    stripM m x = stripM m y := by
  have hh (i) : stripM m x = some i ↔ stripM m y = some i := by
    by_cases hi : i = m
    · subst i; unfold stripM; split_ifs <;> simp_all
    rw [strip_some m i hi,strip_some m i hi,h i hi]
  cases hx : stripM m x with
  | none =>
    cases hy : stripM m y with
    | none => rfl
    | some i => have := (hh i).mpr hy; simp [hx] at this
  | some i => exact ((hh i).mp hx).symm
lemma local_eq (m : Fin k) (p : ℝ) (x y : Col k) (h : stripM m x = stripM m y) :
    (if stripM m x = stripM m y then
      if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
     else 0) = 1 / ((if y = some m then p-1 else 1) * localPhi p x) := by
  rw [if_pos h]
  cases x <;> cases y <;> simp [stripM,localPhi] at *
  all_goals try split_ifs at *
  all_goals simp_all [mul_comm]
end XC
open XC PrimeGaps PG246Weights
theorem solution (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) :
    let I := fun (m : Fin k) (p : ℝ) (x y : Option (Fin k)) =>
      if stripM m x = stripM m y then
        if stripM m x = none then 1 / (localPhi p x * localPhi p y) else 1 / (p-1)
      else 0
    let A := gridAxis N δ θ ε
    let G := Fintype.piFinset (fun _ : Fin k => A)
    let D := PG246Weights.domain k N δ θ ε
    profileForm k N δ θ ε F I =
      ∑ m : Fin k, ∑ r ∈ G with (∏ i ∈ univ.erase m, (r i : ℝ)) ≤ radius N δ θ ^ (1-ε), ∑ a ∈ A,
        if r ∈ D ∧ Function.update r m a ∈ D then
          profileVal N δ θ F r * profileVal N δ θ F (Function.update r m a) /
            ((a.totient:ℝ) * ∏ i, ((r i).totient:ℝ))
        else 0 := by
  classical
  intro I A G D
  let P := primeSet N δ θ ε
  let R := ⌊radius N δ θ ^ (1+ε)⌋₊
  let H := fun (d : Fin k → ℕ) => ∏ i, ((d i).totient : ℝ)
  have pos (d) (hd : d ∈ D) (i) : 0 < d i := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hd).1).1 i)).1
  have sq (d) (hd : d ∈ D) : Squarefree (∏ i, d i) := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_filter.mp hd).2.2
  have incl (d) (hd : d ∈ D) (i) : d i ∈ (Icc 1 R).filter (fun n => n.Coprime (W N)) := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    obtain ⟨hd,hc,_⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp (mem_filter.mp hd).1 i,
      hc.coprime_dvd_left (dvd_prod_of_mem d (mem_univ i))⟩
  have hs (d) (hd : d ∈ D) (i) : (d i).primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hb,hc⟩ := mem_filter.mp (incl d hd i)
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_of_dvd (pos d hd i) hpd).trans (mem_Icc.mp hb).2⟩,
      hc.coprime_dvd_left hpd⟩,hpr⟩
  have pr (p : P) := (mem_filter.mp p.property).2
  have cp (p : P) := (mem_filter.mp (mem_filter.mp p.property).1).2
  let c := fun d (p : P) => shade (k := k) d p.val
  let wgt := fun p : P => (p.val : ℝ)
  have recd (d) (hd : d ∈ D) : make (c d) = d := make_eq pr d (sq d hd) (hs d hd)
  have sub : D ⊆ G := fun r hr => Fintype.mem_piFinset.mpr (incl r hr)
  unfold profileForm
  dsimp only
  refine sum_congr rfl fun m _ => ?_
  let C := shortTest N δ θ ε m
  let L := fun r s => ∏ p : P, I m p.val (c r p) (c s p)
  let B := fun r s => pairProfile N δ θ ε m F r s * L r s
  let f := profileVal N δ θ F
  let E := fun (r s : Fin k → ℕ) => ∀ i, i ≠ m → r i = s i
  have zero (r) (hr : r ∈ D) (s) (ht : s ∈ D) (hn : ¬ E r s) : B r s = 0 := by
    have hz : L r s = 0 := by
      by_contra h
      apply hn
      intro i hi
      conv_lhs => rw [← recd r hr]
      conv_rhs => rw [← recd s ht]
      unfold make
      refine prod_congr rfl fun p _ => ?_
      have he : stripM m (c r p) = stripM m (c s p) := by
        by_contra hne
        exact h (prod_eq_zero (mem_univ p) (if_neg hne))
      have e : c r p = some i ↔ c s p = some i := by rw [← strip_some m i hi (c r p),he,strip_some m i hi]
      simp only [e]
    exact mul_eq_zero_of_right _ hz
  have entry (r) (hr : r ∈ D) (s) (ht : s ∈ D) (h : E r s) (hc : C r) :
      B r s = f r * f s / (((s m).totient:ℝ) * H r) := by
    have hC : C s := by
      unfold C shortTest at hc ⊢
      rw [show (∏ i ∈ univ.erase m, (s i:ℝ)) = ∏ i ∈ univ.erase m, (r i:ℝ) from
        prod_congr rfl fun i hi => by rw [h i (mem_erase.mp hi).1]]
      exact hc
    have hl : L r s = 1 / (((s m).totient:ℝ) * H r) := by
      unfold H
      rw [phiEntry pr s (sq _ ht) (hs _ ht),heq pr r (sq _ hr) (hs _ hr),← prod_mul_distrib]
      conv_rhs => lhs; rw [← prod_const_one (s := (univ : Finset P))]
      rw [← prod_div_distrib]
      refine prod_congr rfl fun p _ => ?_
      apply local_eq
      apply strip_eq
      intro i hi
      unfold c
      rw [rep r (sq _ hr) _ (pr p),rep s (sq _ ht) _ (pr p),h i hi]
    unfold B
    rw [hl]
    unfold C at hc hC
    simp [pairProfile,hc,hC,f,div_eq_mul_inv]
  change (∑ r ∈ D, ∑ s ∈ D, B r s) = _
  rw [sum_filter]
  refine Eq.trans ?_ (sum_subset sub ?_)
  · refine sum_congr rfl fun r hr => ?_
    by_cases hc : (∏ i ∈ univ.erase m, (r i : ℝ)) ≤ radius N δ θ ^ (1-ε)
    · rw [if_pos hc]
      refine Eq.trans (b := ∑ s ∈ D with E r s, B r s) ?_ ?_
      · symm; exact sum_subset (filter_subset _ _) fun s ht hn =>
          zero r hr s ht (fun h => hn (mem_filter.mpr ⟨ht,h⟩))
      let U := fun a => Function.update r m a
      have uh (s) (hs' : E r s) : U (s m) = s := by
        funext i
        by_cases hi : i = m
        · subst i; simp [U]
        · simp [U,hi,hs' i hi]
      refine Eq.trans (b := ∑ a ∈ A with U a ∈ D,
        f r * f (U a) / ((a.totient:ℝ)*H r)) ?_ ?_
      · refine sum_bij (fun s _ => s m) ?_ ?_ ?_ ?_
        · intro s hs'
          obtain ⟨ht,he⟩ := mem_filter.mp hs'
          exact mem_filter.mpr ⟨incl _ ht m,by rw [uh s he]; exact ht⟩
        · intro s hs' t ht e
          exact (uh s (mem_filter.mp hs').2).symm.trans
            ((congrArg U e).trans (uh t (mem_filter.mp ht).2))
        · intro a ha
          refine ⟨U a,mem_filter.mpr ⟨(mem_filter.mp ha).2,?_⟩,by simp [U]⟩
          intro i hi; simp [U,hi]
        · intro s hs'
          obtain ⟨ht,he⟩ := mem_filter.mp hs'
          rw [uh s he]
          exact entry r hr s ht he hc
      · rw [sum_filter]; simp only [hr,true_and]; rfl
    · rw [if_neg hc]
      exact sum_eq_zero fun s _ => by simp [B,pairProfile,shortTest,hc]
  · intro r _ hn
    simp [hn]

end
