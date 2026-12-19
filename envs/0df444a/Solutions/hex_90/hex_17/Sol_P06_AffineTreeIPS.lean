-- Prove2me | solution 1 for P06_AffineTreeIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:19:11.78507+00:00
-- url     : https://prove2.me/submissions/f5203ce3-e32d-4f9c-9f55-0e82a747b936

import Definitions.hex_5e.hex_4c.Def_P06_AffineTreeModel
import Mathlib.Tactic.Ring

noncomputable section
namespace AffineIPS
open MvPolynomial
variable {V J W : Type}

theorem degree_substitution (g : V → P W) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : P V) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply le_trans _ (le_totalDegree hm)
  apply (totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hg i)).trans (Nat.mul_one _).le)

theorem Test.degree (q : Test V) (b : Bool) : (q.eqn b).totalDegree ≤ 1 := by
  have hv : q.value.totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · split <;> simp
    · exact totalDegree_finsetSum_le fun i _ => (totalDegree_X i).le
  unfold eqn
  split
  · exact (totalDegree_sub _ _).trans (max_le (by simp) hv)
  · exact hv

theorem defect_add (x y : P V) :
    (x + y) ^ 2 - (x + y) = (x ^ 2 - x) + (y ^ 2 - y) := by
  have h : (2 : P V) = 0 := by simpa using CharP.cast_eq_zero (P V) 2
  rw [add_sq, h]; ring

theorem Test.defect (q : Test V) (b : Bool) :
    q.eqn b ^ 2 - q.eqn b = ∑ i ∈ q.support, (X i ^ 2 - X i) := by
  classical
  have hs (s : Finset V) :
      (∑ i ∈ s, (X i : P V)) ^ 2 - (∑ i ∈ s, X i) = ∑ i ∈ s, (X i ^ 2 - X i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, defect_add, ih]
  have hv : q.value ^ 2 - q.value = ∑ i ∈ q.support, (X i ^ 2 - X i) := by
    rw [value, defect_add, hs]
    split <;> simp
  rw [← hv]
  unfold eqn
  split <;> ring

def liftDefect (q : Test V) : Cert V J := -(∑ i ∈ q.support, X (.inr (.inr i)))

theorem lift_le (q : Test V) : (liftDefect (J := J) q).totalDegree ≤ 1 := by
  rw [liftDefect, totalDegree_neg]
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_X _).le

theorem lift_zero (f : J → P V) (q : Test V) : plug f false (liftDefect q) = 0 := by
  simp [liftDefect, plug]

theorem lift_value (f : J → P V) (q : Test V) (b : Bool) :
    plug f true (liftDefect q) = (1 - q.eqn b) * q.eqn b := by
  simp only [liftDefect, plug, map_neg, map_sum, aeval_X, Sum.elim_inr, if_true]
  rw [← q.defect b]; ring

/-- Eliminate the newest path slot; all older slots and all raw inputs remain indeterminates. -/
def replace (u : Cert V J) : Inputs V (Option J) → Cert V J
  | .inl i => X (.inl i)
  | .inr (.inl none) => u
  | .inr (.inl (some j)) => X (.inr (.inl j))
  | .inr (.inr i) => X (.inr (.inr i))

theorem replace_le (p : Cert V (Option J)) {u : Cert V J} (h : u.totalDegree ≤ 1) :
    (aeval (replace u) p).totalDegree ≤ p.totalDegree := by
  apply degree_substitution
  rintro (i | (_ | j) | i) <;> simp [replace, h]

theorem replace_dvd (p : Cert V (Option J)) (u : Cert V J) :
    u ∣ aeval (replace u) p - aeval (replace 0) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hi : u ∣ replace u i - replace (0 : Cert V J) i := by
      rcases i with i | (_ | j) | i <;> simp [replace]
    rw [map_mul, map_mul, aeval_X, aeval_X]
    convert dvd_add (dvd_mul_of_dvd_left hp (replace u i))
      (dvd_mul_of_dvd_right hi (aeval (replace (0 : Cert V J)) p)) using 1
    ring

theorem divided (p : Cert V (Option J)) {u : Cert V J} (h : u.totalDegree ≤ 1) :
    ∃ D : Cert V J, D.totalDegree ≤ p.totalDegree ∧
      aeval (replace u) p = aeval (replace 0) p + u * D := by
  let r : Cert V J := aeval (replace u) p - aeval (replace 0) p
  by_cases hz : r = 0
  · exact ⟨0, by simp, by rw [mul_zero, add_zero]; exact sub_eq_zero.mp hz⟩
  obtain ⟨D, hd⟩ := replace_dvd p u
  have hD : D ∣ r := ⟨u, hd.trans (mul_comm _ _)⟩
  have hdeg : r.totalDegree ≤ p.totalDegree :=
    (totalDegree_sub _ _).trans (max_le (replace_le p h) (replace_le p (by simp)))
  refine ⟨D, (totalDegree_le_of_dvd_of_isDomain hD hz).trans hdeg, ?_⟩
  rw [← hd]; ring

end AffineIPS
namespace AffineIPS
open MvPolynomial
variable {V J : Type}

def raw (u : P V) : Cert V J := rename Sum.inl u

theorem raw_plug (f : J → P V) (on : Bool) (u : P V) : plug f on (raw u) = u := by
  rw [plug, raw, aeval_rename]
  change aeval X u = u
  rw [aeval_X_left]; rfl

theorem commute (f : J → P V) (on : Bool) (u : P V) (p : Cert V (Option J)) :
    plug f on (aeval (replace (if on then raw u else 0)) p) = plug (extend f u) on p := by
  have he : (plug f on).comp (aeval (replace (if on then raw u else 0))) =
      plug (extend f u) on := by
    apply MvPolynomial.algHom_ext
    rintro (i | (_ | j) | i) <;> cases on <;>
      simp [plug, replace, extend, raw, aeval_rename]
    change aeval X u = u
    rw [aeval_X_left]; rfl
  exact DFunLike.congr_fun he p

theorem eliminate (f : J → P V) (q : Test V) (b : Bool) (g : P V) (h B : ℕ)
    (w : derives (extend f (q.eqn b)) g (h + 1) B) :
    derives f ((1 - q.eqn b) * g) h B := by
  obtain ⟨p, hd, hz, ho⟩ := w
  let u : Cert V J := raw (q.eqn b)
  let p₀ : Cert V J := aeval (replace 0) p
  have du : u.totalDegree ≤ 1 := (totalDegree_rename_le _ _).trans (q.degree b)
  have dp : p₀.totalDegree ≤ p.totalDegree := replace_le p (by simp)
  obtain ⟨D, dD, diff⟩ := divided p du
  refine ⟨(1 - u) * p₀ + liftDefect q * D, ?_, ?_, ?_⟩
  · have dg : (1 - u).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le (by simp) du)
    have bound : ((1 - u) * p₀ + liftDefect q * D).totalDegree ≤ 1 + p.totalDegree :=
      (totalDegree_add _ _).trans (max_le
        ((totalDegree_mul _ _).trans (Nat.add_le_add dg dp))
        ((totalDegree_mul _ _).trans (Nat.add_le_add (lift_le q) dD)))
    exact (Nat.add_le_add_right bound h).trans (by omega)
  · have z : plug f false p₀ = 0 := (commute f false (q.eqn b) p).trans hz
    rw [map_add, map_mul, z, mul_zero, map_mul, lift_zero, zero_mul, add_zero]
  · have e : plug f true (p₀ + u * D) = g := by
      rw [show p₀ + u * D = _ from diff.symm]
      exact (commute f true (q.eqn b) p).trans ho
    have v : plug f true u = q.eqn b := raw_plug _ _ _
    rw [← e, map_add, map_mul, map_mul, lift_value f q b, map_sub, map_one, v,
      map_add, map_mul, v]
    ring

namespace Tree

theorem partition (t : Tree V) : t.guardSum = 1 := by
  induction t with
  | leaf => rfl
  | fork q l r hl hr =>
    rw [guardSum, hl, hr]
    simp only [Test.eqn, Bool.false_eq_true, if_false, if_true]
    ring

theorem splice (t : Tree V) (f : J → P V) (h B : ℕ) (w : t.leaves f h B) :
    derives f t.guardSum h B := by
  induction t generalizing J h with
  | leaf => exact w
  | fork q l r ihl ihr =>
    rw [leaves] at w
    obtain ⟨p, hp, pz, po⟩ := eliminate f q false _ h B (ihl _ _ w.1)
    obtain ⟨s, hs, sz, so⟩ := eliminate f q true _ h B (ihr _ _ w.2)
    refine ⟨p + s, ?_, by rw [map_add, pz, sz, add_zero], by rw [map_add, po, so, guardSum]⟩
    exact (Nat.add_le_add_right (totalDegree_add _ _) h).trans (by omega)

end Tree
end AffineIPS

theorem solution : AffineIPS.Statement := by
  intro V t
  refine ⟨t.partition, ?_⟩
  intro J f B h
  simpa only [t.partition] using t.splice f 0 B h
