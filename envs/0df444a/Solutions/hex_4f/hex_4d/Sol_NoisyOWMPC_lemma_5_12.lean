-- Prove2me | solution 1 for NoisyOWMPC.lemma_5_12
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:02.354403+00:00
-- url     : https://prove2.me/submissions/143c4e46-2503-4f14-b3c3-164f5d18772c

import Mathlib
import Definitions.hex_35.hex_c7.Def_NoisyOWMPC_releaseHalf
import Definitions.hex_4f.hex_a1.Def_NoisyOWMPC_accessHalf
import Definitions.hex_58.hex_da.Def_NoisyOWMPC_concreteHalves
import Definitions.hex_02.hex_80.Def_NoisyOWMPC_NoisePreserving
set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry

/-- Squared anti-concentration estimate for the largest atom at even time. -/
theorem central_square (s : ℕ) :
    (s+1) * (Nat.centralBinom s)^2 ≤ 16^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h := Nat.succ_mul_centralBinom_succ s
    have eq := congrArg (fun z : ℕ => z^2) h
    have ratio : (2*s+1)^2*(s+2) ≤ 4*(s+1)^3 := by nlinarith
    have A := Nat.mul_le_mul_right (4*(Nat.centralBinom s)^2) ratio
    have B := Nat.mul_le_mul_right (16*(s+1)^2) ih
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (s+1)^2 by positivity)
    rw [pow_succ (16:ℕ) s]
    nlinarith only [A,B,congrArg (fun z : ℕ => (s+2)*z) eq]

/-- A point mass of a fair walk at time k is at most the reciprocal
square root of floor(k/2)+1, written without divisions or square roots. -/
theorem walk_atom (k j : ℕ) :
    (k/2+1)*(k.choose j)^2 ≤ (2^k)^2 := by
  let s := k/2
  have even (l : ℕ) : (2*s).choose l ≤ Nat.centralBinom s := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.choose_le_middle l (2*s)
  have bound : k.choose j ≤ (if k=2*s then 1 else 2) * Nat.centralBinom s := by
    split_ifs with h
    · simpa [h] using even j
    · have odd : k=2*s+1 := by dsimp [s] at *; omega
      rw [odd]; cases j with
      | zero => simp; have := Nat.centralBinom_pos s; omega
      | succ j => rw [Nat.choose_succ_succ]; have := even j; have := even j.succ; omega
  have core := central_square s
  have power : (2^(2*s))^2 = 16^s := by rw [pow_mul,← pow_mul, Nat.mul_comm s 2,pow_mul]; norm_num
  change (s+1)*_ ≤ _
  by_cases e : k=2*s
  · simp only [if_pos e,one_mul] at bound
    calc
      _ ≤ (s+1)*(Nat.centralBinom s)^2 := by gcongr
      _ ≤ _ := core.trans (by rw [e,power])
  · simp only [if_neg e] at bound
    have odd : k=2*s+1 := by dsimp [s] at *; omega
    calc
      _ ≤ (s+1)*(2*Nat.centralBinom s)^2 := by gcongr
      _ = 4*((s+1)*(Nat.centralBinom s)^2) := by ring
      _ ≤ 4*16^s := Nat.mul_le_mul_left 4 core
      _ = _ := by rw [odd,pow_succ (2:ℕ) (2*s),mul_pow,power]; ring

end NoisyOWMPC.ReleaseSymmetry


namespace NoisyOWMPC.ReleaseSymmetry
open Finset
noncomputable section

def binWeight (r : ℝ) (n k : ℕ) : ℝ := r^k * (1-r)^(n-k) * n.choose k

private theorem bin_total (r : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), binWeight r n k = 1 := by
  unfold binWeight
  rw [← add_pow]; simp

/-- Multiplication by the success probability shifts the reciprocal-count
moment to a binomial tail with one extra trial. -/
theorem reciprocal_count (r : ℝ) (hr : 0 < r) (h1 : r ≤ 1) (n : ℕ) :
    (∑ k ∈ range (n+1), binWeight r n k / (k+1)) * ((n+1)*r) ≤ 1 := by
  rw [sum_mul]
  have next (k : ℕ) : binWeight r n k / (k+1) * (((n:ℝ)+1)*r) =
      binWeight r (n+1) (k+1) := by
    have hc : ((n:ℝ)+1)*n.choose k = ((n+1).choose (k+1):ℝ)*(k+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    unfold binWeight
    rw [Nat.add_sub_add_right, pow_succ r]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity : (k:ℝ)+1 ≠ 0)]
    linear_combination r^k*(1-r)^(n-k)*r*hc
  simp_rw [next]
  have tot := bin_total r (n+1)
  rw [sum_range_succ' ] at tot
  have nn : 0 ≤ binWeight r (n+1) 0 := by unfold binWeight; positivity [sub_nonneg.mpr h1]
  linarith

/-- A sum of n independent steps that stay put with probability 1-r and
otherwise take a fair sign has every atom bounded in square by 2/((n+1)r).
The conditional atom may be evaluated at a different position for each k. -/
theorem thinned_walk_atom (r : ℝ) (hr : 0 < r) (h1 : r ≤ 1) (n : ℕ) (j : ℕ → ℕ) :
    (∑ k ∈ range (n+1), binWeight r n k * ((k.choose (j k):ℝ)/2^k))^2 *
      (((n:ℝ)+1)*r) ≤ 2 := by
  let W := binWeight r n
  let a := fun k : ℕ => (k.choose (j k):ℝ)/2^k
  have nn (k) : 0 ≤ W k := by dsimp [W,binWeight]; positivity [sub_nonneg.mpr h1]
  have atom (k : ℕ) : (k+1:ℝ)*(a k)^2 ≤ 2 := by
    have h := walk_atom k (j k)
    have h' : (((k/2:ℕ):ℝ)+1)*(k.choose (j k):ℝ)^2 ≤ ((2:ℝ)^k)^2 := by exact_mod_cast h
    have hk : (k:ℝ)+1 ≤ 2*(((k/2:ℕ):ℝ)+1) := by exact_mod_cast (show k+1≤2*(k/2+1) by omega)
    dsimp [a]; rw [div_pow, mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (k.choose (j k):ℝ))]
  have cauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n+1))
    (f := W) (g := fun k => W k * (a k)^2) (r := fun k => W k*a k)
    (fun k _ => nn k) (fun k _ => mul_nonneg (nn k) (sq_nonneg _)) (fun k _ => by apply le_of_eq; ring)
  have total : ∑ k ∈ range (n+1), W k = 1 := bin_total r n
  rw [total,one_mul] at cauchy
  have M : (∑ k ∈ range (n+1), W k * (a k)^2) ≤ 2 * ∑ k ∈ range (n+1), W k/(k+1) := by
    rw [mul_sum]; apply sum_le_sum; intro k _
    have h := mul_le_mul_of_nonneg_left (atom k) (nn k)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
  have H := mul_le_mul_of_nonneg_right (cauchy.trans M) (show 0 ≤ ((n:ℝ)+1)*r by positivity)
  exact H.trans (by linarith [reciprocal_count r hr h1 n])
end
end NoisyOWMPC.ReleaseSymmetry

namespace NoisyOWMPC.ReleaseSymmetry
open Finset Polynomial
noncomputable section

def bernPoly (p : ℝ) : ℝ[X] := C p * X + C (1-p)

private theorem mix_poly (p : ℝ) : bernPoly p =
    C p * (X+1) + C (1-2*p) := by
  unfold bernPoly
  rw [mul_add, mul_one, add_assoc, ← map_add]
  congr 2; ring

/-- The smaller outcome probability can be realized by thinning a fair bit.
This proves an atom bound for the actual biased Bernoulli sum. -/
theorem bern_coeff_sq (p : ℝ) (hp : 0 < p) (hh : p ≤ 1/2) (n j : ℕ) :
    ((bernPoly p ^ n).coeff j)^2 * (((n:ℝ)+1)*(2*p)) ≤ 2 := by
  have E (k : ℕ) :
      ((C p * (X+1) : ℝ[X])^k * (C (1-2*p))^(n-k) * ↑(n.choose k)).coeff j =
        binWeight (2*p) n k * ((k.choose j:ℝ)/2^k) := by
    rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C,
      coeff_C_mul, coeff_X_add_one_pow]
    dsimp [binWeight]; rw [mul_pow]; field_simp
  have rep : (bernPoly p ^ n).coeff j =
      ∑ k ∈ range (n+1), binWeight (2*p) n k * ((k.choose j:ℝ)/2^k) := by
    rw [mix_poly, add_pow, finsetSum_coeff]; exact sum_congr rfl fun k _ => E k
  rw [rep]; exact thinned_walk_atom (2*p) (by positivity) (by linarith) n (fun _ => j)

/-- Multiplying a probability generating polynomial by a Bernoulli factor
preserves any uniform upper bound on its coefficients. -/
theorem bern_smooth (P : ℝ[X]) (b : ℝ) (hb : 0 ≤ b) (hP : ∀ j, P.coeff j ≤ b)
    (p : ℝ) (h : 0 ≤ p) (h' : p ≤ 1) (j : ℕ) : (P * bernPoly p).coeff j ≤ b := by
  have he : P * bernPoly p = (P*X) * C p + P * C (1-p) := by unfold bernPoly; ring
  rw [he,coeff_add,coeff_mul_C,coeff_mul_C]
  have shift : (P*X).coeff j ≤ b := by cases j <;> simp [hb,hP]
  nlinarith [mul_le_mul_of_nonneg_right shift h, mul_le_mul_of_nonneg_right (hP j) (sub_nonneg.mpr h')]

end
end NoisyOWMPC.ReleaseSymmetry


namespace NoisyOWMPC.ReleaseSymmetry
open Classical Polynomial
noncomputable section
variable {X A : Type} [Fintype A] (D : DMC X A) (β : X → A → Bool)

def scoreBit (v : X × Bool) (a : A) : Bool := if v.2 then β v.1 a else !(β v.1 a)
def bitProb (v : X × Bool) : ℝ := ∑ a, D.P v.1 a * (if scoreBit β v a then 1 else 0)

theorem bitProb_range (v : X × Bool) : 0 ≤ bitProb D β v ∧ bitProb D β v ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (D.nonneg _ _) (by split <;> norm_num)
  · rw [← D.sum_one v.1]
    apply Finset.sum_le_sum; intro a _
    apply mul_le_of_le_one_right (D.nonneg _ _); split <;> norm_num

theorem bitProb_flip (x : X) : bitProb D β (x,false) = 1-bitProb D β (x,true) := by
  rw [← D.sum_one x]; unfold bitProb; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a _
  cases h : β x a <;> simp [scoreBit,h]

private theorem bit_pgf (v : X × Bool) :
    (∑ a, C (D.P v.1 a) * (Polynomial.X : ℝ[X])^(if scoreBit β v a then 1 else 0 : ℕ)) =
      bernPoly (bitProb D β v) := by
  let b := fun a => if scoreBit β v a then (1:ℝ) else 0
  have h (a) : C (D.P v.1 a) * (Polynomial.X : ℝ[X])^(if scoreBit β v a then 1 else 0 : ℕ) =
      C (D.P v.1 a*b a)*Polynomial.X + C (D.P v.1 a - D.P v.1 a*b a) := by
    cases ha : scoreBit β v a <;> simp [b,ha]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, ← map_sum, Finset.sum_sub_distrib,D.sum_one]
  rfl

/-- The row score equals zero exactly when its shifted nonnegative count hits
the number of negative positions. Coefficient extraction preserves row weights. -/
theorem tie_coeff {t : ℕ} (θ : Fin t → X × Bool) :
    (∑ w : Fin t → A, (∏ s, D.P (θ s).1 (w s)) * (if relScore β θ w=0 then 1 else 0)) =
      (∏ s, bernPoly (bitProb D β (θ s))).coeff (∑ s, if (θ s).2 then 0 else 1) := by
  let b := fun s a => if scoreBit β (θ s) a then (1:ℕ) else 0
  let L := ∑ s, if (θ s).2 then (0:ℕ) else 1
  have score (w : Fin t → A) : relScore β θ w = ((∑ s, b s (w s) : ℕ):ℤ) - L := by
    dsimp [L]; push_cast; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _
    cases h : (θ s).2 <;> cases hb : β (θ s).1 (w s) <;> simp [scoreBit,b,h,hb]
  have ident (w : Fin t → A) : (∏ s, C (D.P (θ s).1 (w s)) * (Polynomial.X:ℝ[X])^b s (w s)) =
      C (∏ s, D.P (θ s).1 (w s)) * Polynomial.X^(∑ s, b s (w s)) := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  simp_rw [← bit_pgf D β]
  rw [Fintype.prod_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl; intro w _
  change _ = (∏ s, C (D.P (θ s).1 (w s)) * (Polynomial.X:ℝ[X])^b s (w s)).coeff L
  rw [ident,coeff_C_mul,coeff_X_pow,score]
  by_cases h : (∑ s, b s (w s)) = L
  · simp [h]
  · have h' : ((∑ s, b s (w s) : ℕ):ℤ) ≠ (L:ℤ) := by exact_mod_cast h
    rw [if_neg (sub_ne_zero.mpr h'), if_neg (Ne.symm h)]

end
end NoisyOWMPC.ReleaseSymmetry

set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry
noncomputable section
open Classical
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

theorem perm_rows {t m : ℕ} {a b : Fin t → X × Bool} (ha : RelBalanced m a) (hb : RelBalanced m b) :
    ∃ e : Equiv.Perm (Fin t), ∀ s, b (e s) = a s := by
  have h (c : X × Bool) : Fintype.card {s // a s = c} = Fintype.card {s // b s = c} := by
    obtain ⟨x,u⟩ := c
    simpa only [Fintype.card_subtype] using (ha x u).trans (hb x u).symm
  let f := fun c => Fintype.equivOfCardEq (h c)
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

private theorem counts {t : ℕ} (e : Equiv.Perm (Fin t)) (p : Fin t → Prop) [d : DecidablePred p] [q : DecidablePred (fun s => p (e s))] :
    (Finset.univ.filter (fun s => p (e s))).card = (Finset.univ.filter p).card := by
  have eq : q = fun s => d (e s) := Subsingleton.elim _ _
  subst q
  simp only [Finset.card_filter]; exact Equiv.sum_comp e (fun j => if p j then (1:ℕ) else 0)

private theorem check_perm (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (i : Fin k) (lam t : ℕ) (e : Equiv.Perm (Fin t)) (b : Fin t → X × Bool) (w : Fin t → Y i) :
    relCheck C apx i lam (b ∘ e) (w ∘ e) ↔ relCheck C apx i lam b w := by
  unfold relCheck; simp only [Function.comp_apply]
  constructor <;> rintro ⟨pos,dev⟩
  · exact ⟨fun s => by simpa using pos (e.symm s),fun a z => by
      simpa only [counts e (fun s => (b s).1=a ∧ w s=z),counts e (fun s => (b s).1=a)] using dev a z⟩
  · exact ⟨fun s => pos (e s),fun a z => by
      simpa only [counts e (fun s => (b s).1=a ∧ w s=z),counts e (fun s => (b s).1=a)] using dev a z⟩

private theorem score_perm (i : Fin k) (β : X → Y i → Bool) {t : ℕ}
    (e : Equiv.Perm (Fin t)) (b : Fin t → X × Bool) (w : Fin t → Y i) :
    relScore β (b ∘ e) (w ∘ e) = relScore β b w := Equiv.sum_comp e (fun s => (if (b s).2 then (1:ℤ) else -1) * (if β (b s).1 (w s) then 1 else 0))

def accept (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ) (Θ : RelSec X M lam) : ℝ :=
  ∑ d : Fin (nRel X M lam) → Y i,
    (∏ s, (C i).P ((releaseHalf C apx β M i).word lam Θ s) (d s)) *
      (if relQ C apx β i M lam Θ d then 1 else 0)

theorem accept_eq (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ) (a b : RelSec X M lam) :
    accept C apx β i M lam a = accept C apx β i M lam b := by
  choose e he using fun j => perm_rows (a j).2 (b j).2
  let E : Equiv.Perm (Fin (nRel X M lam)) := finProdFinEquiv.symm.trans
    ((Equiv.prodCongrRight e).trans finProdFinEquiv)
  have coord (j s) : E (finProdFinEquiv (j,s)) = finProdFinEquiv (j,e j s) := by
    change finProdFinEquiv ((Equiv.prodCongrRight e) (finProdFinEquiv.symm (finProdFinEquiv (j,s)))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have word (p) : (releaseHalf C apx β M i).word lam b (E p) =
      (releaseHalf C apx β M i).word lam a p := by
    obtain ⟨⟨j,s⟩,rfl⟩ := finProdFinEquiv.surjective p
    simpa [coord,releaseHalf] using congrArg Prod.fst (he j s)
  have test (d : Fin (nRel X M lam) → Y i) :
      relQ C apx β i M lam a (d ∘ E) = relQ C apx β i M lam b d := by
    unfold relQ; congr 2
    congr 1
    apply congrArg Finset.card; apply Finset.filter_congr; intro j _
    let w := fun s => d (finProdFinEquiv (j,s))
    have row : (a j).1 = (b j).1 ∘ e j := funext (fun s => (he j s).symm)
    have words : (fun s => (d ∘ E) (finProdFinEquiv (j,s))) = w ∘ e j := by
      funext s; exact congrArg d (coord j s)
    rw [words,row]
    exact and_congr (check_perm C apx i lam _ (e j) (b j).1 w)
      (by rw [score_perm i (β i) (e j) (b j).1 w])
  unfold accept
  let D : Equiv.Perm (Fin (nRel X M lam) → Y i) := E.symm.arrowCongr (Equiv.refl _)
  rw [← Equiv.sum_comp D (fun d => (∏ s, (C i).P ((releaseHalf C apx β M i).word lam a s) (d s)) *
      (if relQ C apx β i M lam a d then 1 else 0))]
  apply Finset.sum_congr rfl; intro d _
  change (∏ s, (C i).P ((releaseHalf C apx β M i).word lam a s) (d (E s))) *
      (if relQ C apx β i M lam a (d ∘ E) then 1 else 0) = _
  rw [test]; congr 1
  simp_rw [← word]; exact Equiv.prod_comp E (fun s => (C i).P ((releaseHalf C apx β M i).word lam b s) (d s))
end
end NoisyOWMPC.ReleaseSymmetry

set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry
open Classical
noncomputable section
variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

private def flip {m t : ℕ} (a : {θ : Fin t → X × Bool // RelBalanced m θ}) :
    {θ : Fin t → X × Bool // RelBalanced m θ} :=
  ⟨fun s => ((a.1 s).1,!(a.1 s).2),by
    intro x e; rw [← a.2 x (!e)]; congr 1
    apply Finset.filter_congr; intro j _
    cases hh : a.1 j with | mk u h => cases h <;> cases e <;> simp [hh]⟩

private theorem score_flip {m t : ℕ} (i : Fin k) (β : X → Y i → Bool)
    (a : {θ : Fin t → X × Bool // RelBalanced m θ}) (w : Fin t → Y i) :
    relScore β (flip a).1 w = -relScore β a.1 w := by
  unfold relScore; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
  cases e : (a.1 j).2 <;> cases z : β (a.1 j).1 (w j) <;> simp [flip,e,z]

variable (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ)
def bad (a : RelSec X M lam) (d : Fin (nRel X M lam) → Y i) : Prop :=
  ∃ j, let w := fun s => d (finProdFinEquiv (j,s))
       ¬relCheck C apx i lam (a j).1 w ∨ relScore (β i) (a j).1 w = 0

private theorem complement (a : RelSec X M lam) (d : Fin (nRel X M lam) → Y i)
    (hm : Odd (M lam)) (h : ¬bad C apx β i M lam a d) :
    relQ C apx β i M lam (fun j => flip (a j)) d = !relQ C apx β i M lam a d := by
  let w := fun (j : Fin (M lam)) s => d (finProdFinEquiv (j,s))
  let A := fun j => relCheck C apx i lam (a j).1 (w j) ∧ 0 ≤ relScore (β i) (a j).1 (w j)
  let B := fun j => relCheck C apx i lam (flip (a j)).1 (w j) ∧ 0 ≤ relScore (β i) (flip (a j)).1 (w j)
  have eq (j) : B j ↔ ¬A j := by
    have ok : relCheck C apx i lam (a j).1 (w j) := by by_contra e; exact h ⟨j,Or.inl e⟩
    have nz : relScore (β i) (a j).1 (w j) ≠ 0 := fun e => h ⟨j,Or.inr e⟩
    have ok' : relCheck C apx i lam (flip (a j)).1 (w j) := ok
    simp only [A,B,ok,ok',true_and,score_flip]; omega
  have ct : (Finset.univ.filter B).card + (Finset.univ.filter A).card = M lam := by
    simp_rw [show B = fun j => ¬A j from funext (fun j => propext (eq j))]
    rw [add_comm,Finset.card_filter_add_card_filter_not]; simp
  obtain ⟨q,hq⟩ := hm
  change decide (M lam < 2 * (Finset.univ.filter B).card) = !(decide (M lam < 2 * (Finset.univ.filter A).card))
  by_cases b : M lam < 2 * (Finset.univ.filter B).card
  · simp [b,show ¬M lam < 2 * (Finset.univ.filter A).card by omega]
  · simp [b,show M lam < 2 * (Finset.univ.filter A).card by omega]

def weight (a : RelSec X M lam) (d : Fin (nRel X M lam) → Y i) :=
  ∏ s, (C i).P ((releaseHalf C apx β M i).word lam a s) (d s)

def badMass (a : RelSec X M lam) := ∑ d, weight C apx β i M lam a d *
    (if bad C apx β i M lam a d then (1:ℝ) else 0)

/-- Union bound needs only the marginal estimate for each row. -/
theorem badMass_le_rows (a : RelSec X M lam) (B : ℝ)
    (rows : ∀ j : Fin (M lam), (∑ d : Fin (nRel X M lam) → Y i,
      weight C apx β i M lam a d * (if
        ¬relCheck C apx i lam (a j).1 (fun s => d (finProdFinEquiv (j,s))) ∨
          relScore (β i) (a j).1 (fun s => d (finProdFinEquiv (j,s)))=0 then 1 else 0)) ≤ B) :
    badMass C apx β i M lam a ≤ (M lam:ℝ)*B := by
  let E := fun (j : Fin (M lam)) (d : Fin (nRel X M lam) → Y i) =>
    ¬relCheck C apx i lam (a j).1 (fun s => d (finProdFinEquiv (j,s))) ∨
      relScore (β i) (a j).1 (fun s => d (finProdFinEquiv (j,s)))=0
  let I := fun j d => if E j d then (1:ℝ) else 0
  have nn (j d) : 0 ≤ I j d := by dsimp [I]; split <;> norm_num
  have indicator (d) : (if bad C apx β i M lam a d then (1:ℝ) else 0) ≤ ∑ j, I j d := by
    split
    · rename_i h; obtain ⟨j,hj⟩ := h
      have key : I j d=1 := if_pos hj
      exact key ▸ Finset.single_le_sum (fun j _ => nn j d) (Finset.mem_univ j)
    · exact Finset.sum_nonneg (fun j _ => nn j d)
  calc
    _ ≤ ∑ d, weight C apx β i M lam a d * ∑ j, I j d := Finset.sum_le_sum (fun d _ =>
      mul_le_mul_of_nonneg_left (indicator d) (Finset.prod_nonneg (fun _ _ => (C i).nonneg _ _)))
    _ = ∑ j, ∑ d, weight C apx β i M lam a d * I j d := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _j : Fin (M lam), B := Finset.sum_le_sum (fun j _ => rows j)
    _ = _ := by simp

theorem bias_le_bad (a : RelSec X M lam) (hm : Odd (M lam)) :
    |accept C apx β i M lam a - 1/2| ≤ badMass C apx β i M lam a / 2 := by
  let W := weight C apx β i M lam a
  let Q := fun (s : RelSec X M lam) (d : Fin (nRel X M lam) → Y i) =>
    if relQ C apx β i M lam s d then (1:ℝ) else 0
  let b := fun j => flip (a j)
  have total : ∑ d, W d = 1 := by
    unfold W weight
    rw [← Fintype.prod_sum]; simp [(C i).sum_one]
  have same : (∑ d, W d * Q a d) = ∑ d, W d * Q b d := accept_eq C apx β i M lam a b
  have e : (∑ d, W d * (Q a d + Q b d - 1)) = 2 * accept C apx β i M lam a - 1 := by
    simp only [mul_sub,mul_add,mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib,← same,total]
    change accept C apx β i M lam a + accept C apx β i M lam a - 1 = _; ring
  have pt (d) : |W d * (Q a d + Q b d - 1)| ≤ W d *
      (if bad C apx β i M lam a d then 1 else 0) := by
    have nn : 0 ≤ W d := Finset.prod_nonneg (fun j _ => (C i).nonneg _ _)
    rw [abs_mul,abs_of_nonneg nn]; apply mul_le_mul_of_nonneg_left _ nn
    by_cases h : bad C apx β i M lam a d
    · simp only [if_pos h,Q]; split <;> split <;> norm_num
    · simp only [if_neg h,Q,b,complement C apx β i M lam a d hm h]; cases relQ C apx β i M lam a d <;> norm_num
  have h : |∑ d, W d * (Q a d + Q b d - 1)| ≤ badMass C apx β i M lam a :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d _ => pt d))
  rw [e,show 2 * accept C apx β i M lam a - 1 = 2*(accept C apx β i M lam a-1/2) by ring,abs_mul] at h
  change |(2:ℝ)| * _ ≤ badMass C apx β i M lam a at h
  norm_num at h; linarith
end
end NoisyOWMPC.ReleaseSymmetry

namespace NoisyOWMPC
open ReleaseSymmetry Classical
noncomputable section
/-- Lemma 5.12 assuming only a bound on tied scores and failed consistency checks. -/
theorem release_unbiased_of_bad_mass {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i)) (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx)
    (errors : ∃ B : ℝ, 0 ≤ B ∧ ∀ M, AdmissibleM M → ∃ n : ℕ, ∀ lam ≥ n,
      ∀ a : RelSec X M lam, badMass C apx β i M lam a ≤ B / (M lam : ℝ)^3) :
    ∃ K₁ : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam, ∃ p' : ℝ,
      (lam₀ ≤ lam → |p' - 1 / 2| ≤ K₁ / (M lam : ℝ) ^ 3) ∧
      ∀ Θ : RelSec X M lam,
        ∑ d : Fin (nRel X M lam) → Y i,
          (∏ s, (C i).P ((releaseHalf C apx β M i).word lam Θ s) (d s)) *
            (if relQ C apx β i M lam Θ d then 1 else 0) = p' := by
  obtain ⟨B,hB,H⟩ := errors
  refine ⟨B/2,fun M hm => ?_⟩
  obtain ⟨n,hn⟩ := H M hm
  refine ⟨n,fun lam => ?_⟩
  by_cases ex : Nonempty (RelSec X M lam)
  · let a := Classical.choice ex
    refine ⟨accept C apx β i M lam a,fun hl => ?_,fun t => accept_eq C apx β i M lam t a⟩
    have h := bias_le_bad C apx β i M lam a (hm.2 lam).1
    calc
      _ ≤ badMass C apx β i M lam a / 2 := h
      _ ≤ (B / (M lam : ℝ)^3) / 2 := by gcongr; exact hn lam hl a
      _ = _ := by ring
  · exact ⟨1/2,fun _ => by simp; positivity,fun a => (ex ⟨a⟩).elim⟩
end
end NoisyOWMPC

set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry
open Classical
noncomputable section

private theorem marginal {J A : Type} [Fintype J] [DecidableEq J] [Fintype A] (W : J → A → ℝ)
    (one : ∀ j, ∑ a, W j a=1) (j : J) (f : A → ℝ) :
    (∑ z : J → A, (∏ u, W u (z u))*f (z j)) = ∑ a, W j a*f a := by
  let g := fun u a => if u=j then f a else 1
  have pf (z : J → A) : ∏ u, g u (z u) = f (z j) := by simp [g]
  have ev (u) : (∑ a, W u a * g u a) = if u=j then ∑ a, W j a*f a else 1 := by
    by_cases h : u=j <;> simp [g,h,one]
  simp_rw [← pf,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun u a => W u a * g u a)]; simp [ev]

variable {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
variable (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (β : ∀ i, X → Y i → Bool) (i : Fin k) (M : ℕ → ℕ) (lam : ℕ)

def rowBad {t : ℕ} (θ : Fin t → X × Bool) : ℝ :=
  ∑ w : Fin t → Y i, (∏ s, (C i).P (θ s).1 (w s)) *
    (if ¬relCheck C apx i lam θ w ∨ relScore (β i) θ w=0 then 1 else 0)

theorem whole_le_row_sum (a : RelSec X M lam) (B : ℝ)
    (row : ∀ j, rowBad C apx β i lam (a j).1 ≤ B) : badMass C apx β i M lam a ≤ (M lam : ℝ)*B := by
  apply badMass_le_rows; intro j
  let T := Fin (tRel X M lam)
  let J := Fin (M lam)
  let W := fun (j : J) (w : T → Y i) => ∏ s, (C i).P ((a j).1 s).1 (w s)
  let f := fun (w : T → Y i) => if ¬relCheck C apx i lam (a j).1 w ∨ relScore (β i) (a j).1 w=0 then (1:ℝ) else 0
  have norm (u) : ∑ w, W u w = 1 := by unfold W; rw [← Fintype.prod_sum]; simp [(C i).sum_one]
  let e : (J → T → Y i) ≃ (Fin (nRel X M lam) → Y i) :=
    (Equiv.curry J T (Y i)).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl _))
  have bits (z : J → T → Y i) (q : J) (s : T) : e z (finProdFinEquiv (q,s))=z q s := by
    change z (finProdFinEquiv.symm (finProdFinEquiv (q,s))).1 _ = _
    simp
  have pw (z) : weight C apx β i M lam a (e z) = ∏ q, W q (z q) := by
    let P := fun s : Fin (nRel X M lam) => (C i).P ((releaseHalf C apx β M i).word lam a s) (e z s)
    calc
      _ = ∏ q : J × T, P (finProdFinEquiv q) := (Equiv.prod_comp finProdFinEquiv P).symm
      _ = _ := by
        rw [Fintype.prod_prod_type]; apply Finset.prod_congr rfl; intro q _
        apply Finset.prod_congr rfl; intro s _
        simp only [P,bits,releaseHalf,Equiv.symm_apply_apply]
  apply le_trans _ (row j)
  change (∑ d, weight C apx β i M lam a d * f (fun s => d (finProdFinEquiv (j,s)))) ≤ ∑ w, W j w * f w
  rw [← Equiv.sum_comp e,← marginal W norm j f]
  simp only [pw,bits]; exact le_rfl

end
end NoisyOWMPC.ReleaseSymmetry

namespace NoisyOWMPC
open ReleaseSymmetry
theorem release_unbiased_of_row_estimate {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i)) (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx)
    (row_estimate : ∃ B : ℝ, 0 ≤ B ∧ ∀ M, AdmissibleM M → ∃ n : ℕ, ∀ lam ≥ n,
      ∀ θ : Fin (tRel X M lam) → X × Bool, RelBalanced (M lam) θ →
        rowBad C apx β i lam θ ≤ B / (M lam : ℝ)^4) :
    ∃ K₁ : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam, ∃ p' : ℝ,
      (lam₀ ≤ lam → |p' - 1 / 2| ≤ K₁ / (M lam : ℝ) ^ 3) ∧
      ∀ Θ : RelSec X M lam,
        ∑ d : Fin (nRel X M lam) → Y i,
          (∏ s, (C i).P ((releaseHalf C apx β M i).word lam Θ s) (d s)) *
            (if relQ C apx β i M lam Θ d then 1 else 0) = p' := by
  apply release_unbiased_of_bad_mass C β i hβ apx hapx
  obtain ⟨B,hB,H⟩ := row_estimate
  refine ⟨B,hB,fun M hm => ?_⟩
  obtain ⟨n,hn⟩ := H M hm
  refine ⟨n,fun lam hl a => ?_⟩
  apply (whole_le_row_sum C apx β i M lam a _ (fun j => hn lam hl (a j).1 (a j).2)).trans
  have nz : M lam ≠ 0 := by obtain ⟨q,hq⟩ := (hm.2 lam).1; omega
  have nz' : (M lam : ℝ) ≠ 0 := by exact_mod_cast nz
  apply le_of_eq; field_simp
end NoisyOWMPC


namespace NoisyOWMPC.Concentration
open Classical Real
noncomputable section

variable {A : Type} [Fintype A] {t : ℕ}
variable (W Z : Fin t → A → ℝ) (hw : ∀ s a, 0 ≤ W s a)
  (norm : ∀ s, ∑ a, W s a = 1)
  (center : ∀ s, ∑ a, W s a * Z s a = 0) (bound : ∀ s a, |Z s a| ≤ 1)
include hw norm center bound

theorem expMoment (q : ℝ) (hq : |q| ≤ 1) :
    ∑ w : Fin t → A, (∏ s, W s (w s)) * exp (q * ∑ s, Z s (w s)) ≤ exp (t * q^2) := by
  have single (s) : ∑ a, W s a * exp (q * Z s a) ≤ exp (q^2) := by
    calc
      _ ≤ ∑ a, W s a * (1 + q * Z s a + q^2) := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (hw s a)
        have hb := bound s a
        have hm : |q * Z s a| ≤ |q| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
        have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hm.trans hq))).2
        have hs := sq_le_sq.mpr hm
        linarith
      _ = 1 + q^2 := by
        simp_rw [mul_add, mul_one, show ∀ a, W s a * (q * Z s a) = q * (W s a * Z s a) by intro; ring]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, norm, center]; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (q^2)]
  simp_rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s a => W s a * exp (q * Z s a))]
  calc
    _ ≤ ∏ _ : Fin t, exp (q^2) := Finset.prod_le_prod
      (fun s _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw s a) (exp_pos _).le)
      (fun s _ => single s)
    _ = _ := by simp [Real.exp_nat_mul]

theorem absTail (q d : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ w : Fin t → A, (∏ s, W s (w s)) *
      (if d ≤ |∑ s, Z s (w s)| then 1 else 0)) ≤ 2 * exp (t*q^2-q*d) := by
  let S := fun w : Fin t → A => ∑ s, Z s (w s)
  let P := fun w : Fin t → A => ∏ s, W s (w s)
  have mom (v : ℝ) (hv : |v| ≤ 1) :
      (∑ w, P w * exp (v*S w)) ≤ exp (t*v^2) := expMoment W Z hw norm center bound v hv
  have H (w) : (if d ≤ |S w| then (1:ℝ) else 0) ≤
      (exp (q*S w) + exp ((-q)*S w)) * exp (-(q*d)) := by
    split_ifs with h
    · rw [le_abs] at h
      rcases h with h | h
      · have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq)
        have he := mul_le_mul_of_nonneg_right hh (exp_pos (-(q*d))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
        nlinarith [mul_nonneg (exp_pos ((-q)*S w)).le (exp_pos (-(q*d))).le]
      · have hh : q*d ≤ (-q)*S w := by nlinarith [mul_nonneg hq (show 0 ≤ -S w-d by linarith)]
        have he := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (exp_pos (-(q*d))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
        nlinarith [mul_nonneg (exp_pos (q*S w)).le (exp_pos (-(q*d))).le]
    · positivity
  calc
    _ ≤ ∑ w, P w * ((exp (q*S w) + exp ((-q)*S w)) * exp (-(q*d))) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (H w) (Finset.prod_nonneg fun s _ => hw s _)
    _ = ((∑ w, P w * exp (q*S w)) + ∑ w, P w * exp ((-q)*S w)) * exp (-(q*d)) := by
      simp only [← mul_assoc, mul_add, Finset.sum_mul, Finset.sum_add_distrib, add_mul]
    _ ≤ (exp (t*q^2) + exp (t*q^2)) * exp (-(q*d)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact add_le_add (mom q (by rwa [abs_of_nonneg hq])) (by simpa using mom (-q) (by simpa [abs_of_nonneg hq]))
    _ = _ := by rw [Real.exp_sub, Real.exp_neg]; ring
end
end NoisyOWMPC.Concentration


namespace NoisyOWMPC.Consistency
open Classical Real
noncomputable section
variable {X A : Type} [Fintype A] (C : DMC X A) {t : ℕ} (θ : Fin t → X × Bool)

def deviation (x : X) (z : A) (w : Fin t → A) : ℝ :=
  ((Finset.univ.filter fun s => (θ s).1=x ∧ w s=z).card : ℝ) -
  ((Finset.univ.filter fun s => (θ s).1=x).card : ℝ) * C.P x z

theorem count_tail (x : X) (z : A) (d q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ w : Fin t → A, (∏ s, C.P (θ s).1 (w s)) *
      (if d ≤ |deviation C θ x z w| then 1 else 0)) ≤ 2 * exp (t*q^2-q*d) := by
  let W := fun (s : Fin t) a => C.P (θ s).1 a
  let Z := fun (s : Fin t) (a : A) => (if (θ s).1=x ∧ a=z then (1:ℝ) else 0) -
    (if (θ s).1=x then C.P x z else 0)
  have pc : C.P x z ≤ 1 := by
    rw [← C.sum_one x]; exact Finset.single_le_sum (fun a _ => C.nonneg x a) (Finset.mem_univ z)
  have cent (s) : ∑ a, W s a * Z s a = 0 := by
    by_cases h : (θ s).1=x
    · simp [W,Z,h,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,C.sum_one,mul_ite]
    · simp [Z,h]
  have bnd (s a) : |Z s a| ≤ 1 := by
    by_cases h : (θ s).1=x <;> by_cases h' : a=z <;>
      simp [Z,h,h'] <;> try rw [abs_le] <;> constructor <;> linarith [C.nonneg x z]
  have ident (w) : ∑ s, Z s (w s) = deviation C θ x z w := by
    simp [Z,deviation,Finset.sum_sub_distrib,← Finset.sum_filter]
  simpa only [ident,W] using Concentration.absTail W Z (fun s => C.nonneg _) (fun s => C.sum_one _)
    cent bnd q d hq h1

variable {k : ℕ} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]

/-- The probability of failing the mission's rational consistency check, including
its support condition. The error budget covers the displacement of its center. -/
theorem check_tail (C : ∀ i, DMC X (Y i)) (apx : ℕ → ∀ i, X → Y i → ℚ)
    (hapx : IsApx C apx) (i : Fin k) (lam : ℕ) (θ : Fin t → X × Bool)
    (d q : ℝ) (hq : 0 ≤ q) (h1 : q ≤ 1)
    (rounding : d + (t : ℝ) * 2 ^ (-(lam : ℤ)) ≤ (aTol t : ℝ)) :
    (∑ w : Fin t → Y i, (∏ s, (C i).P (θ s).1 (w s)) *
      (if ¬relCheck C apx i lam θ w then 1 else 0)) ≤
        (Fintype.card X * Fintype.card (Y i) : ℝ) * (2 * exp (t*q^2-q*d)) := by
  let P := fun (w : Fin t → Y i) => ∏ s, (C i).P (θ s).1 (w s)
  let I := fun (w : Fin t → Y i) (xz : X × Y i) =>
    if d ≤ |deviation (C i) θ xz.1 xz.2 w| then (1:ℝ) else 0
  have hP (w) : 0 ≤ P w := Finset.prod_nonneg fun s _ => (C i).nonneg _ _
  have Ipos (w u) : 0 ≤ I w u := by unfold I; split <;> norm_num
  have cover (w) (hs : 0 < P w) (bad : ¬relCheck C apx i lam θ w) :
      ∃ u, I w u = 1 := by
    by_contra! hall
    apply bad
    constructor
    · intro s
      apply lt_of_le_of_ne ((C i).nonneg _ _)
      intro e
      have : P w = 0 := Finset.prod_eq_zero (Finset.mem_univ s) e.symm
      linarith
    · intro x z
      have hl := hall (x,z)
      have he : |deviation (C i) θ x z w| < d := by
        by_contra! hn
        exact hl (if_pos hn)
      let N := (Finset.univ.filter fun s => (θ s).1=x).card
      let n := (Finset.univ.filter fun s => (θ s).1=x ∧ w s=z).card
      have hn : N ≤ t := by simpa using Finset.card_filter_le Finset.univ (fun s => (θ s).1=x)
      obtain ⟨ha,hb⟩ := hapx.1 lam i x z
      have herr : 0 ≤ (N:ℝ) * ((apx lam i x z : ℝ) - (C i).P x z) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha)
      have herr' : (N:ℝ) * ((apx lam i x z : ℝ) - (C i).P x z) ≤ (t:ℝ)*2^(-(lam:ℤ)) :=
        mul_le_mul (by exact_mod_cast hn) (by linarith) (sub_nonneg.mpr ha) (Nat.cast_nonneg _)
      change |(n:ℝ) - (N:ℝ)*(C i).P x z| < d at he
      change |(n:ℚ) - (N:ℚ)*apx lam i x z| ≤ (aTol t : ℚ)
      have hh : |(n:ℝ) - (N:ℝ)*(apx lam i x z : ℝ)| ≤ (aTol t : ℝ) := by
        rw [abs_lt] at he; rw [abs_le]; constructor <;> linarith
      exact_mod_cast hh
  calc
    _ ≤ ∑ w, ∑ u, P w * I w u := by
      apply Finset.sum_le_sum; intro w _
      change P w * _ ≤ _
      rw [← Finset.mul_sum]
      by_cases hp : P w = 0
      · simp [hp]
      apply mul_le_mul_of_nonneg_left _ (hP w)
      split_ifs with bad
      · exact Finset.sum_nonneg fun u _ => Ipos w u
      · obtain ⟨u,hu⟩ := cover w (lt_of_le_of_ne (hP w) (Ne.symm hp)) bad
        rw [← hu]; exact Finset.single_le_sum (fun v _ => Ipos w v) (Finset.mem_univ u)
    _ = ∑ u, ∑ w, P w * I w u := Finset.sum_comm
    _ ≤ ∑ _ : X × Y i, 2 * exp (t*q^2-q*d) := by
      exact Finset.sum_le_sum fun u _ => count_tail (C i) θ u.1 u.2 d q hq h1
    _ = _ := by simp

end
end NoisyOWMPC.Consistency

namespace NoisyOWMPC.Consistency
open Classical Real Filter
open scoped Topology
noncomputable section

private theorem rounding_eventually (D : ℕ) (M : ℕ → ℕ) (hm : PolyBounded M) :
    ∃ n : ℕ, ∀ l ≥ n, (D : ℝ)*(M l : ℝ)^8 * 2^(-(l:ℤ)) ≤ 1/2 := by
  obtain ⟨c,hc⟩ := hm
  let e := c*8
  let K : ℝ := D * (3:ℝ)^e
  have H := (tendsto_const_nhds (x := K)).mul (tendsto_pow_const_div_const_pow_of_one_lt e (r := 2) (by norm_num))
  have H' : ∀ᶠ l : ℕ in atTop, K*((l:ℝ)^e / 2^l) < 1/2 :=
    H.eventually_lt_const (by simp)
  obtain ⟨n,hn⟩ := eventually_atTop.mp H'
  refine ⟨n+1,fun l hl => ?_⟩
  have hl' : 1 ≤ l := by omega
  have hl'' : l+2 ≤ 3*l := by omega
  have hp : M l ^ 8 ≤ (3*l)^e := by
    dsimp [e]; rw [pow_mul]
    gcongr
    exact (hc l).trans (Nat.pow_le_pow_left hl'' _)
  have hr : (M l:ℝ)^8 ≤ (3:ℝ)^e*(l:ℝ)^e := by exact_mod_cast (by simpa [mul_pow] using hp : M l ^ 8 ≤ 3^e*l^e)
  have Hn := (hn l (by omega)).le
  rw [zpow_neg, zpow_natCast]
  calc
    _ ≤ (D:ℝ)*((3:ℝ)^e*(l:ℝ)^e)*(2^l)⁻¹ := by gcongr
    _ = K*((l:ℝ)^e/2^l) := by dsimp [K]; ring
    _ ≤ _ := Hn

theorem check_rate {k : ℕ} {X : Type} [Fintype X] [Nonempty X]
    {Y : Fin k → Type} [∀ i, Fintype (Y i)] (C : ∀ i, DMC X (Y i))
    (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx) (i : Fin k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M, AdmissibleM M → ∃ n : ℕ, ∀ lam ≥ n,
      ∀ θ : Fin (tRel X M lam) → X × Bool,
        (∑ w : Fin (tRel X M lam) → Y i, (∏ s, (C i).P (θ s).1 (w s)) *
          (if ¬relCheck C apx i lam θ w then 1 else 0)) ≤ B / (M lam : ℝ)^4 := by
  let F : ℝ := Fintype.card X * Fintype.card (Y i)
  refine ⟨F*(2*120*16^5), by dsimp [F]; positivity, fun M hm => ?_⟩
  obtain ⟨n,hn⟩ := rounding_eventually (2*Fintype.card X) M hm.1.1
  refine ⟨n,fun lam hl θ => ?_⟩
  let t := tRel X M lam
  let m : ℝ := M lam
  let u := (t:ℝ) ^ ((1:ℝ)/20)
  have hm1 : 1 ≤ M lam := by obtain ⟨a,ha⟩ := (hm.2 lam).1; omega
  have hx := Fintype.card_pos (α := X)
  have ht : 1 ≤ t := by change 0 < 2 * Fintype.card X * M lam ^ 8; positivity
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu : 1 ≤ u := Real.one_le_rpow ht' (by norm_num)
  have pos : 0 < u := by linarith
  have h20 : u^20 = (t:ℝ) := by
    dsimp [u]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have h11 : u^11 = (t:ℝ)^((11:ℝ)/20) := by
    dsimp [u]; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hceil : u^11 ≤ (aTol t : ℝ) := by rw [h11]; exact Nat.le_ceil _
  have small : (t:ℝ) * 2^(-(lam:ℤ)) ≤ 1/2 := by simpa [t,tRel] using hn lam hl
  have r := check_tail C apx hapx i lam θ (u^11/2) (1/(4*u^9)) (by positivity)
    (by apply (div_le_one (by positivity)).2; nlinarith [one_le_pow₀ hu (n := 9)])
    (by linarith [one_le_pow₀ hu (n := 11)])
  have ex : (t:ℝ)*(1/(4*u^9))^2 - 1/(4*u^9)*(u^11/2) = -(u^2/16) := by
    rw [← h20]; field_simp; ring
  have ep := Real.pow_div_factorial_le_exp (u^2/16) (show 0 ≤ u^2/16 by positivity) 5
  norm_num [Nat.factorial] at ep
  have invbound : exp (-(u^2/16)) * u^10 ≤ 120*16^5 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hm0 : 0 < m := by dsimp [m]; exact_mod_cast hm1
  have mt : m^8 ≤ (t:ℝ) := by
    dsimp [m,t,tRel]; push_cast
    have H : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast hx
    nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)*Fintype.card X-1 by linarith) (pow_nonneg (show 0 ≤ (M lam : ℝ) by positivity) 8)]
  have mu : m^4 ≤ u^10 := by
    have hsq : (m^4)^2 ≤ (u^10)^2 := by
      rw [← h20] at mt
      convert mt using 1 <;> ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
  apply r.trans
  change F*(2*exp _) ≤ F*(2*120*16^5)/m^4
  rw [ex, le_div_iff₀ (pow_pos hm0 _)]
  have ha := (mul_le_mul_of_nonneg_left mu (exp_pos (-(u^2/16))).le).trans invbound
  have hf : 0 ≤ F := by dsimp [F]; positivity
  nlinarith [mul_nonneg hf (sub_nonneg.mpr ha)]
end
end NoisyOWMPC.Consistency

open Classical
noncomputable section
namespace NoisyOWMPC
open ReleaseSymmetry
theorem release_unbiased_of_tie_estimate {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i)) (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx)
    (tie_estimate : ∃ B : ℝ, 0 ≤ B ∧ ∀ M, AdmissibleM M → ∃ n : ℕ, ∀ lam ≥ n,
      ∀ θ : Fin (tRel X M lam) → X × Bool, RelBalanced (M lam) θ →
        (∑ w : Fin (tRel X M lam) → Y i, (∏ s, (C i).P (θ s).1 (w s)) *
        (if relScore (β i) θ w = 0 then 1 else 0)) ≤ B / (M lam : ℝ)^4) :
    ∃ K₁ : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam, ∃ p' : ℝ,
      (lam₀ ≤ lam → |p' - 1 / 2| ≤ K₁ / (M lam : ℝ) ^ 3) ∧
      ∀ Θ : RelSec X M lam,
        ∑ d : Fin (nRel X M lam) → Y i,
          (∏ s, (C i).P ((releaseHalf C apx β M i).word lam Θ s) (d s)) *
            (if relQ C apx β i M lam Θ d then 1 else 0) = p' := by
  apply release_unbiased_of_row_estimate C β i hβ apx hapx
  letI : Nonempty X := ⟨hβ.1.choose⟩
  obtain ⟨B,hB,H⟩ := Consistency.check_rate C apx hapx i
  obtain ⟨T,hT,G⟩ := tie_estimate
  refine ⟨B+T,add_nonneg hB hT,fun M hm => ?_⟩
  obtain ⟨b,hb⟩ := H M hm
  obtain ⟨g,hg⟩ := G M hm
  refine ⟨max b g, fun lam hl θ hθ => ?_⟩
  rw [add_div]
  apply le_trans _ (add_le_add (hb lam ((le_max_left _ _).trans hl) θ)
    (hg lam ((le_max_right _ _).trans hl) θ hθ))
  unfold rowBad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun s _ => (C i).nonneg _ _)
  by_cases hc : relCheck C apx i lam θ w <;> by_cases ht : relScore (β i) θ w = 0 <;> simp [hc,ht]
end NoisyOWMPC
end


namespace NoisyOWMPC
open Classical ReleaseSymmetry Polynomial
noncomputable section

private theorem product_smooth {T : Type} (f : T → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (P : ℝ[X]) (b : ℝ) (hb : 0 ≤ b) (H : ∀ j, P.coeff j ≤ b)
    (rest : Finset T) : ∀ j, (P * ∏ s ∈ rest, bernPoly (f s)).coeff j ≤ b := by
  classical
  induction rest using Finset.induction_on with
  | empty => simpa using H
  | insert a rest ha ih =>
    intro j
    rw [Finset.prod_insert ha]
    simpa [mul_comm,mul_assoc,mul_left_comm] using
      bern_smooth (P * ∏ s ∈ rest, bernPoly (f s)) b hb ih (f a) (hf a).1 (hf a).2 j

private theorem score_bound {X A : Type} [Fintype A] (D : DMC X A) (β : X → A → Bool)
    (v : X × Bool) (hp : 0 < bitProb D β v) (hh : bitProb D β v ≤ 1/2)
    {t m : ℕ} (hm : 0 < m) (θ : Fin t → X × Bool) (bal : RelBalanced m θ) :
    (∑ w : Fin t → A, (∏ s, D.P (θ s).1 (w s)) * (if relScore β θ w = 0 then 1 else 0)) ≤
      Real.sqrt (1/bitProb D β v) / (m:ℝ)^4 := by
  let p := bitProb D β v
  let f := fun s => bitProb D β (θ s)
  let B := Real.sqrt (1/p) / (m:ℝ)^4
  have base (j : ℕ) : (bernPoly p ^ (m^8)).coeff j ≤ B := by
    have h := bern_coeff_sq p hp hh (m^8) j
    push_cast at h
    dsimp only [B]
    rw [le_div_iff₀ (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg ((bernPoly p ^ (m^8)).coeff j)) hp.le]
  have group : (∏ s ∈ Finset.univ.filter (fun s => θ s=v), bernPoly (f s)) = bernPoly p ^ (m^8) := by
    rw [Finset.prod_congr rfl (g := fun _ => bernPoly p) (by
      intro s hs
      have hv := (Finset.mem_filter.mp hs).2
      simp [f,p,hv]), Finset.prod_const]
    rcases v with ⟨x,e⟩
    rw [bal x e]
  rw [tie_coeff, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s => θ s=v)
      (fun s => bernPoly (bitProb D β (θ s)))]
  change ((∏ s ∈ Finset.univ.filter (fun s => θ s=v), bernPoly (f s)) * _).coeff _ ≤ B
  rw [group]
  exact product_smooth f (fun s => bitProb_range D β (θ s)) _ B (by dsimp [B,p]; positivity) base _ _

theorem lemma_5_12 {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i)) (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx) :
    ∃ K₁ : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam, ∃ p' : ℝ,
      (lam₀ ≤ lam → |p' - 1 / 2| ≤ K₁ / (M lam : ℝ) ^ 3) ∧
      ∀ Θ : RelSec X M lam,
        ∑ d : Fin (nRel X M lam) → Y i,
          (∏ s, (C i).P ((releaseHalf C apx β M i).word lam Θ s) (d s)) *
            (if relQ C apx β i M lam Θ d then 1 else 0) = p' := by
  apply release_unbiased_of_tie_estimate C β i hβ apx hapx
  obtain ⟨u,hu,hu'⟩ := hβ.1
  change 0 < bitProb (C i) (β i) (u,true) at hu
  change bitProb (C i) (β i) (u,true) < 1 at hu'
  obtain ⟨v,hp,hh⟩ : ∃ v : X × Bool, 0 < bitProb (C i) (β i) v ∧ bitProb (C i) (β i) v ≤ 1/2 := by
    by_cases h : bitProb (C i) (β i) (u,true) ≤ 1/2
    · exact ⟨(u,true), hu, h⟩
    · refine ⟨(u,false), ?_, ?_⟩ <;> rw [bitProb_flip] <;> linarith
  refine ⟨Real.sqrt (1/bitProb (C i) (β i) v), Real.sqrt_nonneg _, fun M hm =>
    ⟨0,fun lam _ θ hθ => ?_⟩⟩
  obtain ⟨a,ha⟩ := (hm.2 lam).1
  exact score_bound (C i) (β i) v hp hh (by omega) θ hθ
end
end NoisyOWMPC

open NoisyOWMPC
noncomputable section
theorem solution {k : ℕ} {X : Type} [Fintype X] {Y : Fin k → Type} [∀ i, Fintype (Y i)]
    (C : ∀ i, DMC X (Y i)) (β : ∀ i, X → Y i → Bool) (i : Fin k)
    (hβ : NoisePreservingAt C i (β i)) (apx : ℕ → ∀ i, X → Y i → ℚ) (hapx : IsApx C apx) :
    ∃ K₁ : ℝ, ∀ M : ℕ → ℕ, AdmissibleM M → ∃ lam₀ : ℕ, ∀ lam, ∃ p' : ℝ,
      (lam₀ ≤ lam → |p' - 1 / 2| ≤ K₁ / (M lam : ℝ) ^ 3) ∧
      ∀ Θ : RelSec X M lam,
        ∑ d : Fin (nRel X M lam) → Y i,
          (∏ s, (C i).P ((releaseHalf C apx β M i).word lam Θ s) (d s)) *
            (if relQ C apx β i M lam Θ d then 1 else 0) = p' :=
  NoisyOWMPC.lemma_5_12 C β i hβ apx hapx
end
#print axioms solution
