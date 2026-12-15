-- Prove2me | solution 1 for ITPIRPreproc.MatchVec.Supplement.claim_7_4_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:04:27.806853+00:00
-- url     : https://prove2.me/submissions/523e4155-d7b0-4bbe-93c1-b715337fbc10

import Mathlib
import Definitions.hex_30.hex_e1.Def_ITPIRPreproc_MatchVec_Supplement_Majority

open scoped ENNReal

section

section

section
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

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

/-- A fair k-step walk hits any one value with probability at most
sqrt(2/k), including both parities of k. -/
theorem binomial_atom {k : ℕ} (hk : 0<k) (j : ℕ) :
    (k.choose j : ℝ)/(2:ℝ)^k ≤ sqrt (2/(k:ℝ)) := by
  have sq := NoisyOWMPC.ReleaseSymmetry.walk_atom k j
  have castSq : ((k/2 : ℕ)+1:ℝ)*(k.choose j:ℝ)^2 ≤ ((2:ℝ)^k)^2 := by exact_mod_cast sq
  have half : (k:ℝ)≤2*((k/2:ℕ)+1:ℝ) := by exact_mod_cast (show k≤2*(k/2+1) by omega)
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [div_pow,div_le_div_iff₀ (by positivity) (by exact_mod_cast hk)]
  nlinarith only [castSq,mul_le_mul_of_nonneg_right half (sq_nonneg (k.choose j : ℝ))]

/-- With independent copies of a symmetric integer-valued variable W,
the strict event W₁ > |W₂| occupies at most one quadrant. Ties cost nothing. -/
theorem strict_quadrant {A : Type} [Fintype A] (score : A → ℤ) (negate : A ≃ A)
    (flip : ∀ a,score (negate a) = -score a) :
    4*(univ.filter fun p : A×A => |score p.2| < score p.1).card ≤ Fintype.card (A×A) := by
  classical
  let P (a b : A) : ℕ := if |score b| < score a then 1 else 0
  have disj (a b) : P a b+P (negate a) b+P b a+P (negate b) a ≤ 1 := by
    have ha := le_abs_self (score a); have hna := neg_le_abs (score a)
    have hb := le_abs_self (score b); have hnb := neg_le_abs (score b)
    dsimp [P]; simp only [flip]; split_ifs <;> omega
  have rev : ∑ a,∑ b,P (negate a) b = ∑ a,∑ b,P a b := negate.sum_comp (fun a => ∑ b,P a b)
  have rev' : ∑ a,∑ b,P (negate b) a = ∑ a,∑ b,P a b := by
    rw [Finset.sum_comm]; exact rev
  have swap : ∑ a,∑ b,P b a = ∑ a,∑ b,P a b := Finset.sum_comm
  have h := Finset.sum_le_sum (s:=univ) (fun a _ => Finset.sum_le_sum (s:=univ) (fun b _ => disj a b))
  simp only [sum_add_distrib,rev,rev',swap] at h
  have count : (univ.filter fun p : A×A => |score p.2| < score p.1).card = ∑ a,∑ b,P a b := by
    rw [← Fintype.sum_prod_type (fun p : A×A => P p.1 p.2)]
    simp [P,Finset.sum_boole]
  rw [count,Fintype.card_prod]; simp at h; omega

/-- If an integer perturbation opens a positive quadrant that was closed,
the first score lies in an interval of length at most the perturbation.
The same interval works whichever of the two blocks carries the excess. -/
theorem boundary {x y e : ℤ} (accepted : |y| < x+e ∨ |y+e| < x) (closed : ¬ |y|<x) :
    |y|-|e| < x ∧ x≤|y| := by
  have tri : |y|≤|y+e|+|e| := by simpa using abs_sub (y+e) e
  have he := le_abs_self e
  rcases accepted with h|h <;> constructor <;> omega

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset
noncomputable section

/-- Count scores landing in the integer half-open interval of possible
boundary crossings. Its length is exactly the magnitude of the excess. -/
theorem band_count {A : Type} [Fintype A] (score : A → ℤ) (peak : ℕ)
    (atom : ∀ z,(univ.filter fun a => score a=z).card ≤ peak) (s e : ℤ) :
    (univ.filter fun a => |s|-|e|<score a ∧ score a≤|s|).card ≤ e.natAbs*peak := by
  classical
  let band := Ioc (|s|-|e|) |s|
  let fiber (z : ℤ) := univ.filter fun a => score a=z
  have sub : (univ.filter fun a => |s|-|e|<score a ∧ score a≤|s|) ⊆ band.biUnion fiber := by
    intro a ha; obtain ⟨_,h⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨score a,mem_Ioc.mpr h,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have size : band.card=e.natAbs := by dsimp [band]; rw [Int.card_Ioc,sub_sub_cancel]; rw [Int.abs_eq_natAbs,Int.toNat_natCast]
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul band fiber peak (fun z _ => atom z)).trans_eq
    (congrArg (·*peak) size))

/-- In a balanced pair of symmetric walks, an excess walk can only increase
the strict-quadrant count by the peak atom times its total absolute displacement. -/
theorem perturbed_quadrant {A E : Type} [Fintype A] [Fintype E]
    (score : A → ℤ) (negate : A ≃ A) (flip : ∀ a,score (negate a) = -score a)
    (extra : E → ℤ) (peak : ℕ) (atom : ∀ z,(univ.filter fun a => score a=z).card ≤ peak)
    (ok : (A×A)×E → Prop) [DecidablePred ok]
    (meaning : ∀ a b e,ok ((a,b),e) →
       |score b| < score a+extra e ∨ |score b+extra e| < score a) :
    4*(univ.filter ok).card ≤ Fintype.card ((A×A)×E) +
      4*Fintype.card A*peak*(∑ e,(extra e).natAbs) := by
  classical
  let base (a b : A) : ℕ := if |score b|<score a then 1 else 0
  let band (a b : A) (e : E) : ℕ := if |score b|-|extra e|<score a ∧ score a≤|score b| then 1 else 0
  have one (a b : A) (e : E) : (if ok ((a,b),e) then 1 else 0) ≤ base a b+band a b e := by
    by_cases y : ok ((a,b),e)
    · by_cases z : |score b|<score a
      · simp [y,z,base]
      · simp [y,z,base,band,boundary (meaning a b e y) z]
    · simp [y]
  have total : (univ.filter ok).card ≤ (∑ a,∑ b,base a b)*Fintype.card E +
          Fintype.card A*peak*(∑ e,(extra e).natAbs) := by
    calc
      _ = ∑ p : (A×A)×E, if ok p then 1 else 0 := by simp [Finset.sum_boole]
      _ ≤ ∑ p : (A×A)×E, (base p.1.1 p.1.2+band p.1.1 p.1.2 p.2) :=
        sum_le_sum fun p _ => one .. 
      _ = (∑ a,∑ b,base a b)*Fintype.card E + ∑ b,∑ e,∑ a,band a b e := by
        simp only [sum_add_distrib,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul]
        congr 1
        · simp [Finset.mul_sum,Finset.sum_mul,mul_comm]
        · rw [Finset.sum_comm]; apply sum_congr rfl; intro b _; rw [Finset.sum_comm]
      _ ≤ _ := by
        apply Nat.add_le_add_left
        calc
          _ ≤ ∑ _b : A,∑ e : E, (extra e).natAbs*peak := by
            apply sum_le_sum; intro b _; apply sum_le_sum; intro e _
            simpa [band,Finset.sum_boole] using band_count score peak atom (score b) (extra e)
          _ = _ := by simp [← Finset.sum_mul]; ring
  have q := strict_quadrant score negate flip
  have repl : (univ.filter fun p : A×A => |score p.2| < score p.1).card=∑ a,∑ b,base a b := by
    rw [← Fintype.sum_prod_type (fun p : A×A => base p.1 p.2)]; simp [base,Finset.sum_boole]
  rw [repl] at q
  have mul := Nat.mul_le_mul_right (Fintype.card E) q
  rw [Fintype.card_prod (α:=A×A) (β:=E)]
  nlinarith only [total,mul]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end


end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

abbrev Walk (k : ℕ) := Fin k → Bool

def step (b : Bool) : ℤ := if b then 1 else -1

def score {k : ℕ} (w : Walk k) : ℤ := ∑ t, step (w t)

theorem score_cons {k : ℕ} (b : Bool) (w : Walk k) :
    score (Fin.cons b w) = step b + score w := by
  simp [score, Fin.sum_univ_succ]

/-- Summing over the initial step cancels the mixed term. -/
theorem second_moment (k : ℕ) :
    ∑ w : Walk k, (score w : ℝ)^2 = (2:ℝ)^k*k := by
  classical
  induction k with
  | zero => simp [score]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool)
    have h (p : Bool × Walk k) : score (e p)=step p.1+score p.2 := score_cons .. 
    rw [← e.sum_comp (fun w => (score w : ℝ)^2)]
    simp_rw [h,Int.cast_add]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    have term (w : Walk k) : ((step true:ℝ)+(score w:ℝ))^2 +
        ((step false:ℝ)+(score w:ℝ))^2 = 2*(score w:ℝ)^2 + 2 := by norm_num [step]; ring
    simp_rw [term]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp [Walk,pow_succ]; ring

/-- The mean absolute displacement of k independent fair signs is at most √k. -/
theorem absolute_moment (k : ℕ) :
    ((∑ w : Walk k,(score w).natAbs : ℕ) : ℝ) ≤ (2:ℝ)^k*sqrt k := by
  have cs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun w : Walk k => |(score w:ℝ)|)
  simp only [sq_abs,second_moment,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] at cs
  push_cast
  simp_rw [Nat.cast_natAbs,Int.cast_abs]
  have eqsq : ((2:ℝ)^k*sqrt k)^2 = (2:ℝ)^k*((2:ℝ)^k*k) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  exact le_of_sq_le_sq (cs.trans_eq eqsq.symm) (by positivity)

def plusSet {k : ℕ} (w : Walk k) := univ.filter (fun t => w t = true)

private theorem plus_inj {k : ℕ} : Function.Injective (plusSet (k:=k)) := by
  intro u v eq
  funext t
  have mem : t∈plusSet u ↔ t∈plusSet v := by rw [eq]
  simp only [plusSet,mem_filter,mem_univ,true_and] at mem
  cases a : u t <;> cases b : v t <;> simp [a,b] at *

theorem score_eq {k : ℕ} (w : Walk k) : score w=2*((plusSet w).card:ℤ)-k := by
  have each (t : Fin k) : step (w t)=2*(if w t=true then (1:ℤ) else 0)-1 := by
    cases h : w t <;> simp [h,step]
  unfold score; simp_rw [each]; rw [sum_sub_distrib,← mul_sum]; simp [Finset.sum_boole,plusSet]

/-- A fixed walk score determines the number of positive steps. -/
theorem walk_atom_count (k : ℕ) (z : ℤ) :
    (univ.filter fun w : Walk k => score w=z).card ≤ k.choose (k/2) := by
  classical
  let hits := univ.filter (fun w : Walk k => score w=z)
  change hits.card ≤ _
  by_cases H : hits.Nonempty
  · obtain ⟨w,hw⟩ := H
    let j := (plusSet w).card
    have hz := (mem_filter.mp hw).2
    have sub : hits.image plusSet ⊆ univ.powersetCard j := by
      intro S hS; obtain ⟨v,hv,rfl⟩ := mem_image.mp hS
      apply mem_powersetCard.mpr; refine ⟨subset_univ _,?_⟩
      have hvz := (mem_filter.mp hv).2
      have a := score_eq v; have b := score_eq w; dsimp [j]; change score w=z at hz
      change score v=z at hvz; omega
    calc
      _ = (hits.image plusSet).card := (card_image_of_injective _ plus_inj).symm
      _ ≤ _ := (card_le_card sub).trans (by simpa using Nat.choose_le_middle j k)
  · simp [not_nonempty_iff_eq_empty.mp H]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

private def negateWalk (k : ℕ) : Walk k ≃ Walk k where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv _ := by funext; simp
  right_inv _ := by funext; simp

private theorem score_flip {k : ℕ} (w : Walk k) : score (negateWalk k w) = -score w := by
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl; intro t _
  change step (!(w t)) = -step (w t)
  cases w t <;> decide

/-- With k balanced coordinates of each kind and s excess coordinates,
the excess above one quarter is at most √(2/k) √s. -/
theorem balanced_walk_bound {k s : ℕ} (hk : 0<k)
    (ok : (Walk k × Walk k) × Walk s → Prop) [DecidablePred ok]
    (meaning : ∀ a b e,ok ((a,b),e) →
       |score b| < score a + score e ∨ |score b + score e| < score a) :
    ((univ.filter ok).card:ℝ)/(((2:ℝ)^k)^2*2^s) ≤ 1/4 + sqrt (2/(k:ℝ))*sqrt s := by
  classical
  let K := (2:ℝ)^k
  let S := (2:ℝ)^s
  let A := (univ.filter ok).card
  let peak := k.choose (k/2)
  let M := ∑ e : Walk s,(score e).natAbs
  have total := perturbed_quadrant score (negateWalk k) score_flip (@score s) peak
    (walk_atom_count k) ok meaning
  have num : 4*(A:ℝ) ≤ K^2*S + 4*K*(peak:ℝ)*(M:ℝ) := by
    dsimp [K,S,A,peak,M]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at total
    rw [sq]
    exact_mod_cast total
  have mass : (peak:ℝ) ≤ sqrt (2/(k:ℝ))*K :=
    (div_le_iff₀ (by positivity)).mp (binomial_atom hk (k/2))
  have am : (M:ℝ) ≤ S*sqrt s := absolute_moment s
  have err := mul_le_mul mass am (by positivity) (by positivity)
  change (A:ℝ)/(K^2*S) ≤ _
  apply (div_le_iff₀ (show 0<K^2*S by dsimp [K,S]; positivity)).mpr
  nlinarith only [num, mul_le_mul_of_nonneg_left err (show 0≤4*K by dsimp [K]; positivity)]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

theorem count_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (p : B → Prop) [DecidablePred p] :
    (univ.filter fun a => p (e a)).card = (univ.filter p).card := by
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · intro a _ b _ h; exact e.injective h
  · intro b hb; refine ⟨e.symm b,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply _⟩
    simpa using (mem_filter.mp hb).2

private def join (k s : ℕ) : (Walk k × Walk s) ≃ Walk (k+s) :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin s) Bool).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl Bool))

private theorem score_join {k s : ℕ} (w : Walk k × Walk s) :
    score (join k s w)=score w.1+score w.2 := by
  change (∑ i, step ((join k s w) i))=_
  rw [← finSumFinEquiv.sum_comp (fun i => step ((join k s w) i)),Fintype.sum_sum_type]
  rcases w with ⟨a,b⟩; simp [join,Equiv.arrowCongr,score]

private def growLeft (k s : ℕ) : ((Walk k × Walk k) × Walk s) ≃ (Walk (k+s) × Walk k) where
  toFun p := (join k s (p.1.1,p.2),p.1.2)
  invFun p := ((((join k s).symm p.1).1,p.2),((join k s).symm p.1).2)
  left_inv := by rintro ⟨⟨a,b⟩,c⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

private def growRight (k s : ℕ) : ((Walk k × Walk k) × Walk s) ≃ (Walk k × Walk (k+s)) where
  toFun p := (p.1.1,join k s (p.1.2,p.2))
  invFun p := ((p.1,((join k s).symm p.2).1),((join k s).symm p.2).2)
  left_inv := by rintro ⟨⟨a,b⟩,c⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

def quadCount (m n : ℕ) :=
  (univ.filter fun p : Walk m × Walk n => |score p.2| < score p.1).card

/-- Probability of a strict quadrant for independent simple walks of unequal lengths. -/
theorem unequal_walk_bound (m n : ℕ) (hk : 0 < min m n) :
    (quadCount m n : ℝ)/(2:ℝ)^(m+n) ≤ 1/4 + sqrt ((2:ℝ)/(min m n:ℕ))*sqrt (max m n-min m n:ℕ) := by
  classical
  rcases le_total n m with h|h
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [min_eq_right (Nat.le_add_right ..),max_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left] at *
    let P := fun p : Walk (n+s) × Walk n => |score p.2| < score p.1
    have bound := balanced_walk_bound (s:=s) hk (fun p => P (growLeft n s p)) (by
      intro a b e hit; left; change |score b| < score (join n s (a,e)) at hit; rwa [score_join] at hit)
    rw [count_reindex (growLeft n s) P] at bound
    convert bound using 2 <;> simp [quadCount,P,pow_add,pow_two] <;> ring
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [min_eq_left (Nat.le_add_right ..),max_eq_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at *
    let P := fun p : Walk m × Walk (m+s) => |score p.2| < score p.1
    have bound := balanced_walk_bound (s:=s) hk (fun p => P (growRight m s p)) (by
      intro a b e hit; right; change |score (join m s (b,e))| < score a at hit; rwa [score_join] at hit)
    rw [count_reindex (growRight m s) P] at bound
    convert bound using 2 <;> simp [quadCount,P,pow_add,pow_two] <;> ring

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

private def bitEquiv (u : ℤˣ) : ℤˣ ≃ Bool where
  toFun r := decide (r=u)
  invFun b := if b then u else -u
  left_inv r := by rcases Int.units_eq_one_or u with hu|hu <;> rcases Int.units_eq_one_or r with hr|hr <;> simp [hu,hr]
  right_inv b := by cases b <;> rcases Int.units_eq_one_or u with h|h <;> simp [h]

private theorem step_bit (r u : ℤˣ) : step (bitEquiv u r) = (r:ℤ)*(u:ℤ) := by
  rcases Int.units_eq_one_or r with h|h <;> rcases Int.units_eq_one_or u with g|g <;> simp [step,bitEquiv,h,g]

variable {d : ℕ} (u v : Fin d → ℤˣ)
private abbrev Pos := {i : Fin d // u i=v i}
private abbrev Neg := {i : Fin d // ¬u i=v i}
private abbrev m := Fintype.card (Pos u v)
private abbrev n := Fintype.card (Neg u v)
private def coords : Fin (m u v) ⊕ Fin (n u v) ≃ Fin d :=
  ((Fintype.equivFin (Pos u v)).symm.sumCongr (Fintype.equivFin (Neg u v)).symm).trans
    (Equiv.sumCompl (fun i => u i=v i))

private theorem same (j : Fin (m u v)) : u (coords u v (.inl j))=v (coords u v (.inl j)) :=
  ((Fintype.equivFin (Pos u v)).symm j).property

private theorem opposite (j : Fin (n u v)) : v (coords u v (.inr j)) = -u (coords u v (.inr j)) := by
  let i := coords u v (.inr j)
  have ne : u i≠v i := ((Fintype.equivFin (Neg u v)).symm j).property
  change v i = -u i
  rcases Int.units_eq_one_or (v i) with a|a <;> rcases Int.units_eq_one_or (u i) with b|b <;> simp_all

private theorem dimension : m u v+n u v=d := by simpa using Fintype.card_congr (coords u v)
private theorem sq_unit (x : ℤˣ) : (x:ℤ)*(x:ℤ)=1 := by rcases Int.units_eq_one_or x with h|h <;> simp [h]

private theorem correlation : ip u v=(m u v:ℤ)-(n u v:ℤ) := by
  unfold ip
  rw [← (coords u v).sum_comp (fun i => (u i:ℤ)*(v i:ℤ)),Fintype.sum_sum_type]
  simp_rw [← same u v,opposite u v,Units.val_neg,mul_neg,sq_unit]
  simp; ring

private def split : (Fin d → ℤˣ) ≃ (Walk (m u v) × Walk (n u v)) :=
  ((Equiv.piCongrRight (fun i => bitEquiv (u i))).trans
    ((coords u v).symm.arrowCongr (Equiv.refl Bool))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem scores (r : Fin d → ℤˣ) :
    ip r u=score (split u v r).1+score (split u v r).2 ∧
    ip r v=score (split u v r).1-score (split u v r).2 := by
  have first : score (split u v r).1 = ∑ j : Fin (m u v),
      (r (coords u v (.inl j)):ℤ)*(u (coords u v (.inl j)):ℤ) := by
    apply sum_congr rfl; intro j _; exact step_bit .. 
  have second : score (split u v r).2 = ∑ j : Fin (n u v),
      (r (coords u v (.inr j)):ℤ)*(u (coords u v (.inr j)):ℤ) := by
    apply sum_congr rfl; intro j _; exact step_bit ..
  rw [first,second]
  constructor
  · unfold ip; rw [← (coords u v).sum_comp (fun i => (r i:ℤ)*(u i:ℤ)),Fintype.sum_sum_type]
  · unfold ip; rw [← (coords u v).sum_comp (fun i => (r i:ℤ)*(v i:ℤ)),Fintype.sum_sum_type]
    simp_rw [← same u v,opposite u v,Units.val_neg,mul_neg,Finset.sum_neg_distrib]; ring

theorem quadrant_count : (univ.filter fun r : Fin d → ℤˣ => 0 < ip r u ∧ 0 < ip r v).card =
    quadCount (m u v) (n u v) := by
  let q := fun p : Walk (m u v) × Walk (n u v) => |score p.2| < score p.1
  change _ = (univ.filter q).card
  rw [← count_reindex (split u v) q]
  congr 1
  apply filter_congr; intro r _
  have z := scores u v r
  dsimp [q]; rw [z.1,z.2,abs_lt]; omega

/-- The denominator is 2^d and the excess block has length |⟨u,v⟩|. -/
theorem geometric_reduction :
    ∃ m n : ℕ,m+n=d ∧ ip u v=(m:ℤ)-(n:ℤ) ∧
      (univ.filter fun r : Fin d → ℤˣ => 0 < ip r u ∧ 0 < ip r v).card = quadCount m n :=
  ⟨_,_,dimension ..,correlation ..,quadrant_count ..⟩

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset Real MajorityPair
noncomputable section

private theorem oriented_ip {d : ℕ} (r v : Fin d → ℤˣ) (b : ℤˣ) :
    ip r (fun j => b*v j) = (b:ℤ)*ip r v := by
  unfold ip; rw [mul_sum]; apply sum_congr rfl; intro i _
  simp only [Units.val_mul]; ring

private theorem oriented_correlation {d : ℕ} (v w : Fin d → ℤˣ) (b c : ℤˣ) :
    |(ip (fun j => b*v j) (fun j => c*w j):ℝ)|=|(ip v w:ℝ)| := by
  have eq : ip (fun j => b*v j) (fun j => c*w j)=(b:ℤ)*(c:ℤ)*ip v w := by
    unfold ip; rw [mul_sum]; apply sum_congr rfl; intro i _; simp only [Units.val_mul]; ring
  rw [eq]; rcases Int.units_eq_one_or b with f|f <;> rcases Int.units_eq_one_or c with g|g <;> simp [f,g]

/-- The strict quadrant comparison actually gives the excess √(2s/k), with
s the absolute sign imbalance and k the smaller coordinate class. -/
theorem lemma_7_2 (d : ℕ) (hd : Odd d) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (v v' : Fin d → ℤˣ) (hvv : |((ip v v' : ℤ) : ℝ)| ≤ μ * d) (b b' : ℤˣ) :
    (((Finset.univ.filter fun r : Fin d → ℤˣ =>
        0 < (b : ℤ) * ip r v ∧ 0 < (b' : ℤ) * ip r v').card : ℝ) / (2 : ℝ) ^ d) ≤
      1 / 4 + 8 * Real.sqrt μ + 4 / Real.sqrt d := by
  classical
  let u := fun j => b*v j
  let w := fun j => b'*v' j
  obtain ⟨m,n,dim,corr,count⟩ := geometric_reduction u w
  have matchCount : (univ.filter fun r : Fin d → ℤˣ => 0 < (b:ℤ)*ip r v ∧ 0 < (b':ℤ)*ip r v').card=quadCount m n := by
    simpa only [u,w,oriented_ip] using count
  rw [matchCount]
  let k := min m n
  let s := max m n-k
  have size : 2*k+s=d := by dsimp [k,s]; omega
  have imbalance : (s:ℝ) ≤ μ*d := by
    have eq : (s:ℝ)=|(ip u w:ℝ)| := by
      rw [corr,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      dsimp [s,k]
      rcases le_total m n with h|h
      · rw [max_eq_right h,min_eq_left h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
      · rw [max_eq_left h,min_eq_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    rwa [eq,show |(ip u w:ℝ)|=|(ip v v':ℝ)| from oriented_correlation ..]
  have dp : 0<d := hd.pos
  have D : (0:ℝ)<d := by exact_mod_cast dp
  have dimR : 2*(k:ℝ)+(s:ℝ)=d := by exact_mod_cast size
  have lo : (d:ℝ) ≤ 4*(k:ℝ) := by nlinarith only [dimR,imbalance,mul_le_mul_of_nonneg_right hμ1 D.le]
  have kp : (0:ℝ)<k := by linarith
  have hk : 0<k := by exact_mod_cast kp
  have base := unequal_walk_bound m n hk
  rw [dim] at base
  change (quadCount m n:ℝ)/2^d ≤ 1/4+sqrt ((2:ℝ)/k)*sqrt (s:ℝ) at base
  have prod : 2/(k:ℝ)*s ≤ 64*μ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ kp]
    nlinarith only [imbalance,mul_le_mul_of_nonneg_left lo hμ0,mul_nonneg kp.le hμ0]
  have sq : sqrt ((2:ℝ)/k)*sqrt (s:ℝ) ≤ 8*sqrt μ := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ ≤ sqrt (64*μ) := Real.sqrt_le_sqrt prod
      _ = 8*sqrt μ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  exact base.trans (by linarith [show 0≤4/sqrt (d:ℝ) by positivity])

end
end ITPIRPreproc.MatchVec.Supplement

end



end

section

section

namespace ITPIRPreproc.MatchVec.Supplement.Sampler
open scoped ENNReal
noncomputable section

theorem no_tie {H : ℕ} (r v : Fin (dim H) → ℤˣ) : ip r v ≠ 0 := by
  let n (j) : ℤ := if r j*v j= -1 then 1 else 0
  have atom (j) : (r j : ℤ)*(v j : ℤ)=1-2*n j := by
    rcases Int.units_eq_one_or (r j) with hr|hr <;>
      rcases Int.units_eq_one_or (v j) with hv|hv <;> simp [n,hr,hv]
  have eq : ip r v=(dim H:ℤ)-2*∑ j,n j := by
    simp [ip,atom,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [eq]; unfold dim; push_cast; omega

private theorem ip_neg {d : ℕ} (r v : Fin d → ℤˣ) : ip (-r) v= -ip r v := by
  simp [ip,Finset.sum_neg_distrib]

private def tag {H : ℕ} (v r : Fin (dim H) → ℤˣ) : ℤˣ := if 0 < ip r v then 1 else -1

private theorem tag_neg {H : ℕ} (v r : Fin (dim H) → ℤˣ) : tag v (-r)= -tag v r := by
  have nz := no_tie r v
  by_cases h : 0 < ip r v
  · simp [tag,ip_neg,h,show ¬0 < -ip r v by omega] <;> omega
  · simp [tag,ip_neg,h,show 0 < -ip r v by omega] <;> omega

private theorem sign_tag {H : ℕ} (v r : Fin (dim H) → ℤˣ) : Int.sign (ip r v)=(tag v r : ℤ) := by
  have nz := no_tie r v
  by_cases h : 0 < ip r v
  · simp [tag,h,Int.sign_eq_one_of_pos h]
  · simp [tag,h,Int.sign_eq_neg_one_of_neg (show ip r v<0 by omega)]

private theorem flip_to (x b : ℤˣ) (hne : x≠b) : -x=b := by
  rcases Int.units_eq_one_or x with hx|hx <;> rcases Int.units_eq_one_or b with hb|hb <;> simp_all

private def flags {h H : ℕ} (σ : Seed h H) (i : MPos h) (r : Key h H) (t : Fin h) :=
  decide (tag (rowVec σ i.1) (r t) ≠ i.2 t)

private def act {h H : ℕ} (u : Fin h → Bool) (r : Key h H) : Key h H :=
  fun t => if u t then -(r t) else r t

private theorem act_twice {h H} (u : Fin h → Bool) (r : Key h H) : act u (act u r)=r := by
  funext t; cases hu : u t <;> simp [act,hu]

private theorem sampler_eq {h H} (σ : Seed h H) (i : MPos h) (r : Key h H) :
    majSampler σ i r=act (flags σ i r) r := by
  funext t; unfold majSampler; rw [sign_tag]; simp only [Units.val_inj]
  by_cases eq : tag (rowVec σ i.1) (r t)=i.2 t <;> simp [act,flags,eq]

private theorem normalized {h H} (σ : Seed h H) (i : MPos h) (r : Key h H) :
    majSel σ (act (flags σ i r) r) i := by
  funext t
  change tag _ (if flags σ i r t then _ else _) = _
  by_cases eq : tag (rowVec σ i.1) (r t)=i.2 t
  · simp [flags,eq]
  · simp [flags,eq,tag_neg,flip_to _ _ eq]

private theorem recover_flags {h H} (σ : Seed h H) (i : MPos h) (r : Key h H)
    (hr : majSel σ r i) (u : Fin h → Bool) : flags σ i (act u r)=u := by
  funext t
  have ok : tag (rowVec σ i.1) (r t)=i.2 t := congrFun hr t
  have neg : -(i.2 t) ≠ i.2 t := by rcases Int.units_eq_one_or (i.2 t) with e|e <;> simp [e]
  cases hbit : u t <;> simp [flags,act,hbit,ok,tag_neg,neg]

/-- The uniform key space splits into one compatible key and h independent
flip bits. The first coordinate is the published conditional sampler. -/
def keyEquiv {h H} (σ : Seed h H) (i : MPos h) :
    Key h H ≃ {r : Key h H // majSel σ r i} × (Fin h → Bool) where
  toFun r := (⟨act (flags σ i r) r,normalized σ i r⟩,flags σ i r)
  invFun p := act p.2 p.1.val
  left_inv r := act_twice _ _
  right_inv p := by
    rcases p with ⟨⟨r,hr⟩,u⟩
    apply Prod.ext
    · apply Subtype.ext; exact (congrArg (fun w => act w (act u r)) (recover_flags σ i r hr u)).trans (act_twice u r)
    · exact recover_flags σ i r hr u

theorem sampler_projection {h H} (σ : Seed h H) (i : MPos h) (r : Key h H) :
    ((keyEquiv σ i r).1 : Key h H)=majSampler σ i r := (sampler_eq σ i r).symm

end
end ITPIRPreproc.MatchVec.Supplement.Sampler

end

section

namespace ITPIRPreproc.MatchVec.Supplement.Sampler
open scoped ENNReal
open Finset
noncomputable section

theorem key_count {h H : ℕ} (σ : Seed h H) (i : MPos h) :
    Fintype.card (Key h H)=(majCompat σ i).card * 2^h := by
  simpa [majCompat,Fintype.card_prod,Fintype.card_subtype] using Fintype.card_congr (keyEquiv σ i)

theorem fiber_count {h H : ℕ} (σ : Seed h H) (i : MPos h) (r : Key h H) :
    (univ.filter fun r₀ => majSampler σ i r₀=r).card = if majSel σ r i then 2^h else 0 := by
  classical
  let e := keyEquiv σ i
  let I := {r : Key h H // majSel σ r i}
  let f (p : I × (Fin h → Bool)) : ℕ := if p.1.val=r then 1 else 0
  have proj (r₀ : Key h H) : (if majSampler σ i r₀=r then 1 else 0)=f (e r₀) := by
    dsimp [f,e]; rw [sampler_projection]
  calc
    _ = ∑ r₀ : Key h H, (if majSampler σ i r₀=r then 1 else 0) := by simp [Finset.sum_boole]
    _ = ∑ p : I × (Fin h → Bool),f p := by simp_rw [proj]; exact e.sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      by_cases hr : majSel σ r i
      · let s : I := ⟨r,hr⟩
        have eq (x : I) : x.val=r ↔ x=s := by change x.val=s.val ↔ x=s; exact Subtype.ext_iff.symm
        simp only [f,eq,if_pos hr]
        rw [Finset.sum_eq_single s]
        · simp
        · intro b _ ne; simp [ne]
        · simp
      · have ne (x : I) : x.val≠r := fun hx => hr (hx ▸ x.property)
        simp [f,ne,hr]

/-- Claims 7.4.1(1) and (3) for every seed, without any lower bound on h or H. -/
theorem compatibility_and_sampling {h H : ℕ} (σ : Seed h H) (i : MPos h) :
    (Fintype.card (Key h H) : ℝ≥0∞)⁻¹ * (majCompat σ i).card = ((2:ℝ≥0∞)^h)⁻¹ ∧
    ∀ r : Key h H,(Fintype.card (Key h H) : ℝ≥0∞)⁻¹ *
        (univ.filter fun r₀ => majSampler σ i r₀=r).card =
      if majSel σ r i then ((majCompat σ i).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have count := key_count σ i
  have nc : (majCompat σ i).card≠0 := by
    intro hz; rw [hz,zero_mul] at count; exact Fintype.card_ne_zero count
  let m : ℝ≥0∞ := (majCompat σ i).card
  let n : ℝ≥0∞ := (2:ℝ≥0∞)^h
  have mne : m≠0 := by dsimp [m]; exact_mod_cast nc
  have nt : n≠⊤ := by dsimp [n]; finiteness
  have nn : n≠0 := by dsimp [n]; positivity
  have mt : m≠⊤ := by simp [m]
  have cnt : (Fintype.card (Key h H) : ℝ≥0∞)=m*n := by dsimp [m,n]; exact_mod_cast count
  rw [cnt,ENNReal.mul_inv (Or.inr nt) (Or.inr nn)]
  constructor
  · change m⁻¹*n⁻¹*m=n⁻¹
    rw [mul_right_comm,ENNReal.inv_mul_cancel mne mt,one_mul]
  · intro r
    rw [fiber_count]
    split_ifs
    · change m⁻¹*n⁻¹*↑(2^h : ℕ)=m⁻¹
      rw [show ((2^h : ℕ) : ℝ≥0∞)=n by simp [n],mul_assoc,ENNReal.inv_mul_cancel nn nt,mul_one]
    · simp

end
end ITPIRPreproc.MatchVec.Supplement.Sampler

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset Real
open scoped ENNReal
noncomputable section

/-- The only input from Lemma 7.2 needed by the majority-key construction. -/
def JointMajorities : Prop :=
  ∀ (d : ℕ),Odd d → ∀ (μ : ℝ),0 ≤ μ → μ ≤ 1/2 → ∀ (v w : Fin d → ℤˣ),
    |((ip v w : ℤ) : ℝ)| ≤ μ*d → ∀ b c : ℤˣ,
    ((univ.filter fun r : Fin d → ℤˣ => 0 < (b:ℤ)*ip r v ∧ 0 < (c:ℤ)*ip r w).card : ℝ) / (2:ℝ)^d ≤
      1/4+8*sqrt μ+4/sqrt d

namespace Overlap

private theorem block_iff {H : ℕ} (r v : Fin (dim H) → ℤˣ) (b : ℤˣ) :
    (if 0 < ip r v then (1 : ℤˣ) else -1) = b ↔ 0<(b:ℤ)*ip r v := by
  have hn := Sampler.no_tie r v
  rcases Int.units_eq_one_or b with eb|eb <;> by_cases hp : 0 < ip r v <;> simp [eb,hp] <;> omega

private abbrev event {h H : ℕ} (σ : Seed h H) (i j : MPos h) (t : Fin h) (r : Fin (dim H) → ℤˣ) :=
  0 < (i.2 t : ℤ)*ip r (rowVec σ i.1) ∧ 0 < (j.2 t : ℤ)*ip r (rowVec σ j.1)

private theorem joint_count {h H : ℕ} (σ : Seed h H) (i j : MPos h) :
    (univ.filter fun r : Key h H => majSel σ r i ∧ majSel σ r j).card =
      ∏ t, (univ.filter (event σ i j t)).card := by
  classical
  let U := {r : Key h H // majSel σ r i ∧ majSel σ r j}
  let V := ∀ t, {r : Fin (dim H) → ℤˣ // event σ i j t r}
  let e : U ≃ V := {
    toFun := fun r t => ⟨r.val t, (block_iff _ _ _).mp (congrFun r.property.1 t),
      (block_iff _ _ _).mp (congrFun r.property.2 t)⟩
    invFun := fun w => ⟨fun t => (w t).val,funext (fun t => (block_iff _ _ _).mpr (w t).property.1),
      funext (fun t => (block_iff _ _ _).mpr (w t).property.2)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa [U,V,Fintype.card_pi,Fintype.card_subtype] using Fintype.card_congr e

/-- The single-block loss at (19) stays below a factor of two after h blocks. -/
private theorem constants (h H : ℕ) (hH : h+64≤H) :
    (4*(1/4+8*sqrt (mu H)+4/sqrt (dim H:ℝ)))^h ≤ 2 := by
  have H64 : (64:ℝ)≤H := by exact_mod_cast (show 64≤H by omega)
  have Hp : (0:ℝ)<H := by linarith
  have hle : (h:ℝ)≤H := by exact_mod_cast (show h≤H by omega)
  have smu : sqrt (mu H) = 1/(H:ℝ)^3 := by
    unfold mu; rw [Real.sqrt_inv,show (H:ℝ)^6=((H:ℝ)^3)^2 by ring,Real.sqrt_sq (by positivity),one_div]
  have sd : (H:ℝ)^3 ≤ sqrt (dim H:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    unfold dim; push_cast
    have grow : (H:ℝ)^6 ≤ (H:ℝ)^14 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [show ((H:ℝ)^3)^2=(H:ℝ)^6 by ring]
  let x := 48/(H:ℝ)^3
  have bd : 4*(1/4+8*sqrt (mu H)+4/sqrt (dim H:ℝ)) ≤ 1+x := by
    have h4 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (show 0<(H:ℝ)^3 by positivity) sd
    rw [smu]; dsimp [x]; simp only [div_eq_mul_inv] at h4 ⊢; linarith only [h4]
  have hx : (h:ℝ)*x ≤ 1/2 := by
    dsimp [x]; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have sq : (64:ℝ)^2 ≤ (H:ℝ)^2 := pow_le_pow_left₀ (by norm_num) H64 2
    nlinarith [mul_nonneg (sub_nonneg.mpr sq) Hp.le]
  calc
    _ ≤ (exp x)^h := pow_le_pow_left₀ (by positivity) (bd.trans (by linarith [Real.add_one_le_exp x])) _
    _ = exp ((h:ℝ)*x) := (Real.exp_nat_mul x h).symm
    _ ≤ exp (log 2) := Real.exp_le_exp.mpr (hx.trans (by linarith [Real.log_two_gt_d9]))
    _ = 2 := Real.exp_log (by norm_num)

private theorem pair_bound (analytic : JointMajorities) (h H : ℕ) (hH : h+64≤H)
    (σ : Seed h H) (good : IsGood σ) (i j : MPos h) (ne : i≠j) :
    (((univ.filter fun r : Key h H => majSel σ r i ∧ majSel σ r j).card : ℕ) : ℝ) *
       ((2:ℝ)^h)^2 ≤ (Fintype.card (Key h H):ℝ)*2 := by
  classical
  by_cases same : i.1=j.1
  · have excl (r : Key h H) : ¬(majSel σ r i ∧ majSel σ r j) := by
      rintro ⟨l,r'⟩; apply ne; exact Prod.ext same ((l.symm.trans (congrArg (selCol σ r) same)).trans r')
    simp [excl]
  let ρ := 1/4+8*sqrt (mu H)+4/sqrt (dim H:ℝ)
  have H64 : (64:ℝ)≤H := by exact_mod_cast (show 64≤H by omega)
  have pos : (0:ℝ)<H := by linarith
  have muSmall : mu H≤1/2 := by
    unfold mu; rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
    have ht : (64:ℝ)^6≤(H:ℝ)^6 := pow_le_pow_left₀ (by norm_num) H64 6
    linarith
  have block (t : Fin h) : ((univ.filter (event σ i j t)).card : ℝ) ≤ (2:ℝ)^dim H*ρ := by
    have b := analytic _ ⟨H^14,by unfold dim; omega⟩ _ (by unfold mu; positivity) muSmall
      _ _ (good i.1 j.1 same) (i.2 t) (j.2 t)
    simpa only [event,ρ,mul_comm (2:ℝ) _] using ((div_le_iff₀ (by positivity)).mp b).trans_eq (mul_comm ..)
  have product := Finset.prod_le_prod (s:=univ) (fun t _ => Nat.cast_nonneg _) (fun t _ => block t)
  rw [joint_count,Nat.cast_prod]
  have bound : 0≤((2:ℝ)^h)^2 := by positivity
  calc
    _ ≤ ((2:ℝ)^dim H*ρ)^h*((2:ℝ)^h)^2 := by
      apply mul_le_mul_of_nonneg_right _ bound
      simpa using product
    _ = ((2:ℝ)^dim H)^h*(4*ρ)^h := by
      rw [mul_pow,mul_pow]; have z : ((2:ℝ)^h)^2=4^h := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [z]; ring
    _ ≤ ((2:ℝ)^dim H)^h*2 := mul_le_mul_of_nonneg_left (constants h H hH) (by positivity)
    _ = _ := by simp [Key,Fintype.card_fun,Fintype.card_units_int]

theorem overlap_of_joint_majorities (analytic : JointMajorities) (h H : ℕ) (hH : h+64≤H)
    (σ : Seed h H) (good : IsGood σ) (i j : MPos h) (ne : i≠j) :
    avgOver (majCompat σ i) (fun r => if majSel σ r j then 1 else 0) ≤ 2/(2:ℝ≥0∞)^h := by
  classical
  let U := (univ.filter fun r : Key h H => majSel σ r i ∧ majSel σ r j).card
  let V := (majCompat σ i).card
  have kv := Sampler.key_count σ i
  have nv : V≠0 := by intro hz; change (majCompat σ i).card=0 at hz; rw [hz,zero_mul] at kv; exact Fintype.card_ne_zero kv
  have p := pair_bound analytic h H hH σ good i j ne
  rw [kv,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at p
  have realBound : (U:ℝ)*(2:ℝ)^h ≤ (V:ℝ)*2 := by
    apply le_of_mul_le_mul_right (a:=(2:ℝ)^h) _ (by positivity)
    change _ ≤ _; dsimp [U,V]; nlinarith only [p]
  have inner : avgOver (majCompat σ i) (fun r => if majSel σ r j then 1 else 0) =
      (V:ℝ≥0∞)⁻¹*(U:ℝ≥0∞) := by
    unfold avgOver; congr 1; simp [U,majCompat,Finset.sum_boole,Finset.filter_filter]
  rw [inner]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  have vpos : 0<(V:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nv
  rw [← div_eq_inv_mul,div_le_div_iff₀ vpos (by positivity)]
  linarith

end Overlap

theorem claim_7_4_1_of_joint_majorities (analytic : JointMajorities) (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) :
    (∀ (σ : Seed h H) (i : MPos h),
      (Fintype.card (Key h H) : ℝ≥0∞)⁻¹ * (majCompat σ i).card = ((2 : ℝ≥0∞) ^ h)⁻¹) ∧
    (∀ σ : Seed h H, IsGood σ → ∀ i j : MPos h, i ≠ j →
      avgOver (majCompat σ i) (fun R => if majSel σ R j then 1 else 0) ≤ 2 / (2 : ℝ≥0∞) ^ h) ∧
    (∀ (σ : Seed h H) (i : MPos h) (R : Key h H),
      (Fintype.card (Key h H) : ℝ≥0∞)⁻¹ *
          (Finset.univ.filter fun R₀ => majSampler σ i R₀ = R).card =
        if majSel σ R i then ((majCompat σ i).card : ℝ≥0∞)⁻¹ else 0) :=
  ⟨fun σ i => (Sampler.compatibility_and_sampling σ i).1,
    Overlap.overlap_of_joint_majorities analytic h H hH,fun σ i => (Sampler.compatibility_and_sampling σ i).2⟩

end
end ITPIRPreproc.MatchVec.Supplement

end


end

open ITPIRPreproc.MatchVec ITPIRPreproc.MatchVec.Supplement

theorem solution (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) :
    (∀ (σ : Seed h H) (i : MPos h),
      (Fintype.card (Key h H) : ℝ≥0∞)⁻¹ * (majCompat σ i).card = ((2 : ℝ≥0∞) ^ h)⁻¹) ∧
    (∀ σ : Seed h H, IsGood σ → ∀ i j : MPos h, i ≠ j →
      avgOver (majCompat σ i) (fun R => if majSel σ R j then 1 else 0) ≤ 2 / (2 : ℝ≥0∞) ^ h) ∧
    (∀ (σ : Seed h H) (i : MPos h) (R : Key h H),
      (Fintype.card (Key h H) : ℝ≥0∞)⁻¹ *
          (Finset.univ.filter fun R₀ => majSampler σ i R₀ = R).card =
        if majSel σ R i then ((majCompat σ i).card : ℝ≥0∞)⁻¹ else 0) :=
  claim_7_4_1_of_joint_majorities lemma_7_2 h H hh hH

#print axioms solution
