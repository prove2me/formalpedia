-- Prove2me | solution 1 for Gaps246.finite_cross_majorant
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:26:29.923764+00:00
-- url     : https://prove2.me/submissions/3b03c889-68d5-4ff7-bdac-abc9e2705ba3

import Theorems.hex_3d.hex_52.Thm_Gaps246_color_mismatch_bound
import Theorems.hex_67.hex_b9.Thm_Gaps246_selberg_diagonal_identity
import Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
import Mathlib
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0. Divisor interval and Möbius lemmas adapted
from PrimeGapsLib ForMathlib/NumberTheory. New finite sum assembly below.
-/
section


open Finset

namespace Nat

/-- The finset of divisors between `d₀` and `d`, i.e. `{r : d₀ ∣ r ∧ r ∣ d}`, except if `d = 0` in
which case we return `∅`. -/
def divisorsBetween (d₀ d : ℕ) : Finset ℕ := if d₀ ∣ d then (d / d₀).divisors.image (d₀ * ·) else ∅

@[simp] theorem mem_divisorsBetween_iff {d₀ d r : ℕ} :
    r ∈ divisorsBetween d₀ d ↔ d ≠ 0 ∧ d₀ ∣ r ∧ r ∣ d := by
  simp_rw [divisorsBetween, mem_ite, mem_image, mem_divisors, notMem_empty, imp_false,
    not_not, Nat.div_ne_zero_iff]
  refine ⟨fun h ↦ by aesop, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  have h₄ := h₂.trans h₃
  exact ⟨fun _ ↦ ⟨r / d₀, ⟨div_dvd_div h₂ h₃, ne_zero_of_dvd_ne_zero h₁ h₄,
    le_of_dvd (by grind) h₄⟩, Nat.mul_div_cancel' h₂⟩, h₄⟩

end Nat

open Nat Finset


namespace ArithmeticFunction

open Moebius


theorem sum_divisors_moebius {d : ℕ} : ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]


theorem sum_divisors_coe_moebius {α : Type*} [Ring α] {d : ℕ} :
    ∑ e ∈ d.divisors, (μ e : α) = if d = 1 then 1 else 0 := by
  simp [← Int.cast_sum, sum_divisors_moebius]

theorem sum_divisorsBetween_moebius {d e : ℕ} (h₁ : d ∣ e) (h₂ : Squarefree e) :
    ∑ r ∈ d.divisorsBetween e, μ r = if d = e then μ d else 0 := by
  have hd₀ : d ≠ 0 := ne_zero_of_dvd_ne_zero h₂.ne_zero h₁
  have h₃ {r : ℕ} (hr : r ∈ (e / d).divisors) : μ (d * r) = μ d * μ r :=
    isMultiplicative_moebius.map_mul_of_coprime <| Nat.coprime_of_squarefree_mul <| h₂.squarefree_of_dvd <|
      (dvd_div_iff_mul_dvd h₁).mp (And.left <| by simpa using hr)
  rw [divisorsBetween, if_pos h₁, sum_image (mul_right_injective₀ hd₀).injOn]
  simp_rw +contextual [h₃]
  rw [← mul_sum, sum_divisors_moebius]
  simp only [Nat.div_eq_iff_eq_mul_right (by positivity) h₁]
  grind

theorem sum_divisorsBetween_coe_moebius {α : Type*} [Ring α]
    {d e : ℕ} (h₁ : d ∣ e) (h₂ : Squarefree e) :
    ∑ r ∈ d.divisorsBetween e, (μ r : α) = if d = e then μ d else 0 := by
  rw [← Int.cast_sum, sum_divisorsBetween_moebius h₁ h₂]

end ArithmeticFunction
end
open Finset
open scoped ArithmeticFunction.Moebius

namespace XC
open Finset
variable {k : ℕ}
abbrev Col (k : ℕ) := Option (Fin k)
def choices (i : Col k) : Finset (Col k) := {none, i}
def localVal (p : ℝ) : Col k → ℝ
  | none => 1
  | some _ => p-1
def ker (p : ℝ) : Col k → Col k → ℝ
  | none,none => 1
  | some i,some j => if i=j then p-1 else -1
  | _,_ => 0
def joint (p : ℝ) : Col k → Col k → ℝ
  | some i,some j => if i=j then p else 0
  | _,_ => 1
lemma localexp (p : ℝ) (a b : Col k) :
    (∑ i ∈ choices a, ∑ j ∈ choices b, ker p i j) = joint p a b := by
  cases a <;> cases b <;> simp [choices,ker,joint] <;> split <;> ring
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
def H (p : ι → ℝ) (a : ι → Col k) := ∏ i, localVal (p i) (a i)
def K (p : ι → ℝ) (a b : ι → Col k) := ∏ i, ker (p i) (a i) (b i)
def sub (a b : ι → Col k) := ∀ i, a i ∈ choices (b i)
lemma expand (p : ι → ℝ) (a b : ι → Col k) :
    (∑ x ∈ Fintype.piFinset (fun i => choices (a i)),
      ∑ y ∈ Fintype.piFinset (fun i => choices (b i)), K p x y) =
      ∏ i, joint (p i) (a i) (b i) := by
  unfold K
  have aux (x : ι → Col k) := prod_univ_sum (fun i => choices (b i)) (fun i j => ker (p i) (x i) j)
  simp_rw [← aux]
  rw [← prod_univ_sum (fun i => choices (a i)) (fun i j => ∑ z ∈ choices (b i), ker (p i) j z)]
  exact prod_congr rfl fun i _ => localexp _ _ _
noncomputable def color (d : Fin k → ℕ) (p : ℕ) : Col k := by
  classical
  exact if h : ∃ i, p ∣ d i then some h.choose else none

lemma rep (d : Fin k → ℕ) (hd : Squarefree (∏ i, d i)) (p : ℕ) (hp : p.Prime) (i : Fin k) :
    color d p = some i ↔ p ∣ d i := by
  classical
  unfold color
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
    make (fun p : P => color d p.val) = d := by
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
    ∏ p : P, if color d p.val = none then (1:ℝ) else (p.val:ℝ)-1 := by
  have h (i) : ((d i).totient:ℝ) =
      ∏ p : P, if color d p.val = some i then (p.val:ℝ)-1 else 1 := by
    have sq := hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
    have hn := Nat.pos_of_ne_zero sq.ne_zero
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,Nat.div_self hn,one_mul,Nat.cast_prod]
    refine Eq.trans ?_ ((factor P pr (d i) hn (hs i) (fun p => (p:ℝ)-1)).trans ?_)
    · exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    · exact prod_congr rfl fun p _ => by simp only [rep d hd _ (pr p)]
  simp_rw [h]
  rw [prod_comm]
  refine prod_congr rfl fun p _ => ?_
  cases color d p.val <;> simp
lemma mask (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P)
    (e : Fin k → ℕ) (he : Squarefree (∏ i, e i))
    (ht : ∀ i, (e i).primeFactors ⊆ P)
    (m : ℕ) (hc : ∀ p : P, p.val.Coprime m)
    (good : Pairwise (Function.onFun Nat.Coprime
       (Fin.cons m (fun i ↦ Nat.lcm (d i) (e i)) : Fin (k+1) → ℕ))) :
    (∏ p : P, joint p.val (color d p.val) (color e p.val)) =
       ∏ i, (Nat.gcd (d i) (e i) : ℝ) := by
  have eq (i) : (Nat.gcd (d i) (e i) : ℝ) =
      ∏ p : P, if color d p.val = some i ∧ color e p.val = some i then (p.val:ℝ) else 1 := by
    have sq := hd.squarefree_of_dvd ((Nat.gcd_dvd_left (d i) (e i)).trans (dvd_prod_of_mem d (mem_univ i)))
    have hh := factor P pr _ (Nat.pos_of_ne_zero sq.ne_zero)
      ((Nat.primeFactors_mono (Nat.gcd_dvd_left (d i) (e i))
        (hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))).ne_zero).trans (hs i)) (fun p => (p:ℝ))
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sq] at hh
    rw [hh]
    exact prod_congr rfl fun p _ => by simp only [rep d hd _ (pr p),rep e he _ (pr p),Nat.dvd_gcd_iff]
  simp_rw [eq]
  rw [prod_comm (s := (univ : Finset (Fin k)))]
  refine prod_congr rfl fun p _ => ?_
  cases ha : color d p.val <;> cases hb : color e p.val <;> simp [joint]
  rename_i i j
  have hij : i = j := by
    by_contra hn
    have hg : (Nat.lcm (d i) (e i)).Coprime (Nat.lcm (d j) (e j)) := by
      simpa [Function.onFun] using good (show i.succ ≠ j.succ from fun h => hn (Fin.succ_injective _ h))
    have h1 := ((rep d hd _ (pr p) i).mp ha).trans (Nat.dvd_lcm_left (d i) (e i))
    have h2 := ((rep e he _ (pr p) j).mp hb).trans (Nat.dvd_lcm_right (d j) (e j))
    exact (pr p).one_lt.ne' ((hg.coprime_dvd_left h1).eq_one_of_dvd h2)
  subst j
  simp

lemma compatible (pr : ∀ p : P, p.val.Prime) (d : Fin k → ℕ)
    (hd : Squarefree (∏ i, d i)) (hs : ∀ i, (d i).primeFactors ⊆ P)
    (e : Fin k → ℕ) (he : Squarefree (∏ i, e i))
    (ht : ∀ i, (e i).primeFactors ⊆ P)
    (m : ℕ) (hc : ∀ p : P, p.val.Coprime m)
    (hne : (∏ p : P, joint p.val (color d p.val) (color e p.val)) ≠ 0) :
    Pairwise (Function.onFun Nat.Coprime
       (Fin.cons m (fun i ↦ Nat.lcm (d i) (e i)) : Fin (k+1) → ℕ)) := by
  let f : Fin (k+1) → ℕ := Fin.cons m (fun i ↦ Nat.lcm (d i) (e i))
  intro a b hab
  change (f a).Coprime (f b)
  by_contra hnc
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hnc
  have hpa := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpb := hpg.trans (Nat.gcd_dvd_right _ _)
  have splitp (i : Fin k) (h : p ∣ f i.succ) :
      p ∈ P ∧ (color d p = some i ∨ color e p = some i) := by
    simp only [f,Fin.cons_succ] at h
    rw [rep d hd p hp,rep e he p hp]
    have hor := hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul _ _))
    refine ⟨?_,hor⟩
    rcases hor with h1|h1
    · exact hs i (Nat.mem_primeFactors.mpr ⟨hp,h1,(hd.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))).ne_zero⟩)
    · exact ht i (Nat.mem_primeFactors.mpr ⟨hp,h1,(he.squarefree_of_dvd (dvd_prod_of_mem e (mem_univ i))).ne_zero⟩)
  have h0 (i : Fin k) (h : p ∣ f i.succ) (hz : p ∣ f 0) : False := by
    have hpm : p ∣ m := by simpa [f] using hz
    exact hp.one_lt.ne' ((hc ⟨p,(splitp i h).1⟩).eq_one_of_dvd hpm)
  rcases Fin.eq_zero_or_eq_succ a with ha|⟨i,ha⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with hb|⟨j,hb⟩ <;> subst a <;> subst b
  · exact hab rfl
  · exact h0 j hpb hpa
  · exact h0 i hpa hpb
  · obtain ⟨hP,hi⟩ := splitp i hpa
    have hj := (splitp j hpb).2
    have hij : i ≠ j := fun h => hab (by rw [h])
    apply hne
    refine prod_eq_zero (mem_univ (⟨p,hP⟩ : P)) ?_
    change joint (p:ℝ) (color d p) (color e p) = 0
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact (hij (Option.some.inj (hi.symm.trans hj))).elim
    · simp [hi,hj,joint,hij]
    · simp [hi,hj,joint,hij.symm]
    · exact (hij (Option.some.inj (hi.symm.trans hj))).elim
def share (a b : Col k) : Col k := if a=b then a else none

lemma fourflip (s : Finset α) (f : α → α → α → α → ℝ) :
    (∑ a ∈ s, ∑ b ∈ s, ∑ x ∈ s, ∑ y ∈ s, f a b x y) =
      ∑ x ∈ s, ∑ y ∈ s, ∑ a ∈ s, ∑ b ∈ s, f a b x y := by
  simpa only [sum_product] using (sum_comm (s := s ×ˢ s) (t := s ×ˢ s)
    (f := fun a b => f a.1 a.2 b.1 b.2))
end XC
open XC PrimeGaps PG246Weights
open scoped PrimeGaps.sieveModulus
set_option maxHeartbeats 3200000 in
theorem solution {k N : ℕ} (δ θ ε M : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hf : ∀ x, |F x| ≤ M) :
    let R := ⌊(radius N δ θ) ^ (1+ε)⌋₊
    let P := (Icc 1 R).filter (fun p => p.Prime ∧ p.Coprime (W N))
    let S := ∑ n ∈ Icc 1 R with n.Coprime (W N), 1 / (n.totient : ℝ)
    massMain k N δ θ ε F - independentMass k N δ θ ε F ≤
      (N : ℝ) / (W N : ℝ) * M^2 * S^k *
        ((∏ p ∈ P, (1 + (k:ℝ)^2 / ((p:ℝ)-1)^2)) - 1) := by
  classical
  intro R P S
  let D := PG246Weights.domain k N δ θ ε
  let Q := fun (d : Fin k → ℕ) => ∏ i, (d i : ℝ)
  let H := fun (d : Fin k → ℕ) => ∏ i, ((d i).totient : ℝ)
  let muP := fun (d : Fin k → ℕ) => ∏ i, (μ (d i) : ℝ)
  let f := fun (d : Fin k → ℕ) => F (WithLp.toLp 2 (fun i ↦ Real.log (d i) / Real.log (PG246Weights.radius N δ θ)))
  let L := PG246Weights.lambdaEps k N δ θ ε F
  let dv := fun (u d : Fin k → ℕ) => ∀ i, u i ∣ d i
  have pos (d) (hd : d ∈ D) (i) : 0 < d i := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hd).1).1 i)).1
  have sqf (d) (hd : d ∈ D) (i) : Squarefree (d i) := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_filter.mp hd).2.2.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
  have down (r) (hr : r ∈ D) (d) (hd : dv d r) : d ∈ D := by
    unfold D PG246Weights.domain PG246Weights.tuples at hr ⊢
    obtain ⟨hr, hc, hsq⟩ := mem_filter.mp hr
    obtain ⟨hp, hb⟩ := mem_filter.mp hr
    have hdr : ∏ i, d i ∣ ∏ i, r i := prod_dvd_prod_of_dvd _ _ fun i _ => hd i
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdr).trans hb⟩,
      hc.coprime_dvd_left hdr, hsq.squarefree_of_dvd hdr⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hd i) hi.1, (Nat.le_of_dvd hi.1 (hd i)).trans hi.2⟩
  have pp (d) (hd : d ∈ D) : 0 < Q d := prod_pos fun i _ => Nat.cast_pos.mpr (pos d hd i)
  have ph (d) (hd : d ∈ D) : 0 < H d := prod_pos fun i _ => Nat.cast_pos.mpr (Nat.totient_pos.mpr (pos d hd i))
  have inv (u r) (hr : r ∈ D) :
      (∑ d ∈ D, if dv u d ∧ dv d r then muP d else 0) = if u = r then muP u else 0 := by
    rw [← sum_filter]
    have eq : D.filter (fun d => dv u d ∧ dv d r) =
        Fintype.piFinset (fun i => (u i).divisorsBetween (r i)) := by
      ext d
      rw [mem_filter, Fintype.mem_piFinset]
      constructor
      · exact fun ⟨_,h1,h2⟩ i => Nat.mem_divisorsBetween_iff.mpr ⟨(pos r hr i).ne', h1 i, h2 i⟩
      · intro hh
        have h2 : dv d r := fun i => (Nat.mem_divisorsBetween_iff.mp (hh i)).2.2
        exact ⟨down r hr d h2, fun i => (Nat.mem_divisorsBetween_iff.mp (hh i)).2.1,h2⟩
    rw [eq]
    unfold muP
    rw [← prod_univ_sum (fun i => (u i).divisorsBetween (r i)) (fun _ m => (μ m : ℝ))]
    by_cases h : u = r
    · subst u
      rw [if_pos rfl]
      exact prod_congr rfl fun i _ => by rw [ArithmeticFunction.sum_divisorsBetween_coe_moebius (dvd_refl _) (sqf r hr i), if_pos rfl]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    by_cases hdiv : u i ∣ r i
    · rw [ArithmeticFunction.sum_divisorsBetween_coe_moebius hdiv (sqf r hr i), if_neg hi, Int.cast_zero]
    · simp [Nat.divisorsBetween,hdiv]
  let g := fun u d => if dv u d then L d / Q d else 0
  have transform (u) (hu : u ∈ D) : (∑ d ∈ D, g u d) = muP u * (1 / H u * f u) := by
    have lam (d) (hd : d ∈ D) :
        L d / Q d = muP d * ∑ r ∈ D with dv d r, (1 / H r * f r) := by
      unfold L PG246Weights.lambdaEps
      rw [prod_mul_distrib]
      change muP d * Q d * _ / Q d = _
      have hpd := pp d hd
      change muP d * Q d * (∑ r ∈ D with dv d r, (1 / H r * f r)) / Q d = _
      field_simp
    calc
      _ = ∑ d ∈ D, ∑ r ∈ D, (if dv u d ∧ dv d r then muP d else 0) * (1 / H r * f r) := by
        refine sum_congr rfl fun d hd => ?_
        unfold g
        rw [lam d hd, sum_filter, mul_sum]
        by_cases h : dv u d <;> simp [h,ite_mul,mul_ite]
      _ = ∑ r ∈ D, (if u = r then muP u else 0) * (1 / H r * f r) := by
        rw [sum_comm]
        exact sum_congr rfl fun r hr => by rw [← sum_mul, inv u r hr]
      _ = _ := by simp [ite_mul,hu]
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
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_of_dvd (pos d hd i) hpd).trans (mem_Icc.mp hb).2⟩,
      hpr,hc.coprime_dvd_left hpd⟩
  have pr (p : P) := (mem_filter.mp p.property).2.1
  have cp (p : P) := (mem_filter.mp p.property).2.2
  let c := fun d (p : P) => color (k := k) d p.val
  let wgt := fun p : P => (p.val : ℝ)
  have recd (d) (hd : d ∈ D) : make (c d) = d := make_eq pr d (sq d hd) (hs d hd)
  have inj : Set.InjOn c D := by
    intro a ha b hb he
    exact (recd a ha).symm.trans ((congrArg make he).trans (recd b hb))
  have subc (d) (hd : d ∈ D) (a : P → Col k) (ha : ∀ i, a i ∈ choices (c d i)) :
      make a ∈ D ∧ dv (make a) d ∧ c (make a) = a := by
    have h := submake pr a (c d) ha
    rw [recd d hd] at h
    have hD := down d hd _ h
    refine ⟨hD,h,?_⟩
    funext p
    have he (i) : c (make a) p = some i ↔ a p = some i :=
      (rep _ (sq _ hD) _ (pr p) i).trans (make_dvd pr _ _ _)
    cases ht : a p with
    | some i => exact (he i).mpr ht
    | none =>
      cases hx : c (make a) p with
      | none => rfl
      | some i => exact (by have := (he i).mp hx; simp [ht] at this)
  let meet := fun d e => make (fun p => share (c d p) (c e p))
  have meetSpec (d) (hd : d ∈ D) (e) : meet d e ∈ D ∧
      c (meet d e) = (fun p => share (c d p) (c e p)) := by
    have h := subc d hd (fun p => share (c d p) (c e p)) (by
      intro p; unfold share; split <;> simp [choices])
    exact ⟨h.1,h.2.2⟩
  have reindex (d) (hd : d ∈ D) (f' : (P → Col k) → ℝ) :
      (∑ a ∈ D with dv a d, f' (c a)) =
        ∑ x ∈ Fintype.piFinset (fun p => choices (c d p)), f' x := by
    refine sum_bij (fun a _ => c a) ?_ ?_ ?_ (by intros; rfl)
    · intro a ha
      obtain ⟨ha,hv⟩ := mem_filter.mp ha
      apply Fintype.mem_piFinset.mpr
      intro p
      cases he : c a p with
      | none => simp [choices]
      | some i =>
        have hj := (rep a (sq _ ha) _ (pr p) i).mp he
        have h : c d p = some i := (rep d (sq _ hd) _ (pr p) i).mpr (hj.trans (hv i))
        simp [h,choices]
    · exact fun a ha b hb => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1
    · intro a ha
      obtain ⟨h1,h2,h3⟩ := subc d hd a (Fintype.mem_piFinset.mp ha)
      exact ⟨_,mem_filter.mpr ⟨h1,h2⟩,h3⟩
  let J := fun a b => K wgt (c a) (c b)
  let V := (N:ℝ)/(W N:ℝ)
  have entry (d) (hd : d ∈ D) (e) (he : e ∈ D) :
      L d * L e * PG246Weights.density N d e =
      V * (∑ a ∈ D, ∑ b ∈ D, J a b * g a d * g b e) := by
    have hc : (∑ a ∈ D with dv a d, ∑ b ∈ D with dv b e, J a b) =
        ∏ p : P, joint p.val (color d p.val) (color e p.val) := by
      unfold J
      rw [reindex d hd (fun x => ∑ b ∈ D with dv b e, K wgt x (c b))]
      refine Eq.trans ?_ (expand wgt (c d) (c e))
      exact sum_congr rfl fun x _ => reindex e he (K wgt x)
    have heq : (∑ a ∈ D, ∑ b ∈ D, J a b * g a d * g b e) =
        (∏ p : P, joint p.val (color d p.val) (color e p.val)) * (L d / Q d) * (L e / Q e) := by
      rw [← hc]
      simp only [sum_mul,sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : dv a d
      · simp only [ha, if_true,g,sum_mul]
        refine sum_congr rfl fun b _ => ?_
        by_cases hb : dv b e <;> simp [hb]
      · simp [ha,g]
    rw [heq]
    unfold PG246Weights.density
    split
    · rename_i hgood
      rw [mask pr d (sq d hd) (hs d hd) e (sq e he) (hs e he) (W N) cp hgood]
      have hmul : (∏ i, (Nat.gcd (d i) (e i) : ℝ)) * (∏ i, (Nat.lcm (d i) (e i) : ℝ)) = Q d * Q e := by
        unfold Q
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => by exact_mod_cast Nat.gcd_mul_lcm (d i) (e i)
      have hl : 0 < ∏ i, (Nat.lcm (d i) (e i) : ℝ) :=
        prod_pos fun i _ => Nat.cast_pos.mpr (Nat.lcm_pos (pos d hd i) (pos e he i))
      have hd' := pp d hd
      have he' := pp e he
      have hw : (0:ℝ) < W N := Nat.cast_pos.mpr W_pos
      unfold V
      rw [Nat.cast_mul,Nat.cast_prod]
      field_simp
      grind
    · rename_i hbad
      have hz := not_ne_iff.mp (mt (compatible pr d (sq d hd) (hs d hd) e (sq e he) (hs e he) (W N) cp) hbad)
      rw [hz]; ring
  let z := fun a => ∑ d ∈ D, g a d
  have main : PG246Weights.massMain k N δ θ ε F =
      V * (∑ a ∈ D, ∑ b ∈ D, J a b * z a * z b) := by
    calc
      _ = ∑ d ∈ D, ∑ e ∈ D, V * (∑ a ∈ D, ∑ b ∈ D, J a b * g a d * g b e) :=
        sum_congr rfl fun d hd => sum_congr rfl fun e he => entry d hd e he
      _ = _ := by
        simp_rw [← mul_sum]
        congr 1
        rw [fourflip]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        simp_rw [← mul_sum]
        unfold z
        rw [← sum_mul,← mul_sum]
  have muone (a) (ha : a ∈ D) : muP a ^ 2 = 1 := by
    unfold muP
    rw [← prod_pow]
    exact prod_eq_one fun i _ => by rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree (sqf a ha i), Int.cast_one]
  have ind : PG246Weights.independentMass k N δ θ ε F = V * ∑ a ∈ D, H a * (z a)^2 := by
    rw [Gaps246.selberg_diagonal_identity]
    unfold PG246Weights.diagonalMass
    congr 1
    refine sum_congr rfl fun a ha => ?_
    change f a ^ 2 / H a = _
    unfold z
    rw [transform a ha,mul_pow,muone a ha]
    have := ph a ha
    field_simp
  have key := Gaps246.color_mismatch_bound wgt (fun p => by unfold wgt; exact_mod_cast (pr p).one_lt)
    D c inj meet (fun a ha b _ => (meetSpec a ha b).1)
    (fun a ha b _ i => congrFun (meetSpec a ha b).2 i) z M ((abs_nonneg _).trans (hf 0))
  let hh := fun a => ∏ i : P, if c a i = none then (1:ℝ) else wgt i - 1
  let jj := fun a b => ∏ i : P, if c a i = c b i then
        (if c a i = none then (1:ℝ) else wgt i - 1)
      else if c a i = none ∨ c b i = none then 0 else -1
  have eqh (a) (ha : a ∈ D) : H a = hh a := heq pr a (sq _ ha) (hs _ ha)
  have eqj : J = jj := by
    funext a b
    refine prod_congr rfl fun p _ => ?_
    cases c a p <;> cases c b p <;> simp [ker]
  have hz (a) (ha : a ∈ D) : |z a| ≤ M / hh a := by
    have hu : |muP a| = 1 := by
      have := muone a ha
      rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)]
      exact (sq_eq_one_iff.mp this)
    have ht := ph a ha
    unfold z
    rw [transform a ha,abs_mul,hu,one_mul,abs_mul,abs_of_pos (by positivity : 0 < 1 / H a),← eqh a ha]
    exact (mul_le_mul_of_nonneg_left (show |f a| ≤ M from hf _) (by positivity : 0 ≤ 1 / H a)).trans_eq (by ring)
  let B := (∏ p ∈ P, (1+(k:ℝ)^2/((p:ℝ)-1)^2))-1
  have hb : 0 ≤ B := sub_nonneg.mpr (one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity)))
  have hj : (∏ i : P, (1+(k:ℝ)^2/(wgt i-1)^2))-1 = B := by
    unfold B wgt
    congr 1
    exact prod_bij (fun i _ => i.val) (fun i _ => i.property) (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p,hp⟩,mem_univ _,rfl⟩) (by intros; rfl)
  have hsum : (∑ a ∈ D, 1 / hh a) ≤ S^k := by
    let T := (Icc 1 R).filter (fun n => n.Coprime (W N))
    calc
      _ = ∑ a ∈ D, ∏ i, 1 / ((a i).totient:ℝ) := by
        refine sum_congr rfl fun a ha => ?_
        rw [← eqh a ha,prod_div_distrib,prod_const_one]
      _ ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin k => T), ∏ i, 1 / ((a i).totient:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (fun a ha => Fintype.mem_piFinset.mpr (incl a ha)) (by intros; positivity)
      _ = _ := by
        rw [← prod_univ_sum (fun _ : Fin k => T) (fun _ n => 1 / (n.totient:ℝ)),prod_const,card_univ,Fintype.card_fin]
  rw [main, ind, ← mul_sub,eqj,show (∑ a ∈ D, H a * z a^2) = ∑ a ∈ D, hh a * z a^2 from
    sum_congr rfl fun a ha => by rw [eqh a ha]]
  have hhkey : (∑ a ∈ D, ∑ b ∈ D, jj a b * z a * z b) - (∑ a ∈ D, hh a * z a^2) ≤
      M^2 * (∑ a ∈ D, 1 / hh a) * B := by rw [← hj]; exact key hz
  have hv : 0 ≤ V := by unfold V; positivity
  refine (mul_le_mul_of_nonneg_left hhkey hv).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg M)) hb) hv).trans_eq (by unfold B V; ring)
