-- Prove2me | solution 1 for P06_AffineTreeLinearIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:29:56.163659+00:00
-- url     : https://prove2.me/submissions/29bd50c1-bf91-40c3-bc10-8607d324b9f9

import Definitions.hex_1b.hex_a5.Def_P06_AffineTreeLinearModel
import Mathlib.Tactic.Ring

noncomputable section
namespace AffineIPS.Linear
open MvPolynomial
variable {V J W : Type}

private theorem degree_subst (g : V → P W) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : P V) :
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

private theorem eqn_le (q : Test V) (b : Bool) : (1 - q.eqn b).totalDegree ≤ 1 := by
  have hv : q.value.totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · split <;> simp
    · exact totalDegree_finsetSum_le fun i _ => (totalDegree_X i).le
  apply (totalDegree_sub _ _).trans
  refine max_le (by simp) ?_
  unfold Test.eqn
  split
  · exact (totalDegree_sub _ _).trans (max_le (by simp) hv)
  · exact hv

private theorem defect (q : Test V) (b : Bool) :
    q.eqn b ^ 2 - q.eqn b = ∑ i ∈ q.support, (X i ^ 2 - X i) := by
  classical
  have add (x y : P V) : (x + y) ^ 2 - (x + y) = (x ^ 2 - x) + (y ^ 2 - y) := by
    have h : (2 : P V) = 0 := by simpa using CharP.cast_eq_zero (P V) 2
    rw [add_sq, h]; ring
  have hs (s : Finset V) :
      (∑ i ∈ s, (X i : P V)) ^ 2 - (∑ i ∈ s, X i) = ∑ i ∈ s, (X i ^ 2 - X i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, ih]
  have hv : q.value ^ 2 - q.value = ∑ i ∈ q.support, (X i ^ 2 - X i) := by
    rw [Test.value, add, hs]
    split <;> simp
  rw [← hv]
  unfold Test.eqn
  split <;> ring

def old (c : Coeff V (Option J)) : Coeff V J :=
  Sum.elim (fun j => c (.inl (some j))) (fun i => c (.inr i))

def fresh (c : Coeff V (Option J)) : P V := c (.inl none)

variable [Fintype V] [Fintype J]

theorem expand (c : Coeff V J) (r : V → P W) (z : J ⊕ V → P W) :
    aeval (Sum.elim r z) (form c) = ∑ s, aeval r (c s) * z s := by
  simp only [form, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
  rfl

theorem plug_zero (f : J → P V) (c : Coeff V J) : plug f false (form c) = 0 := by
  rw [plug, expand]
  apply Finset.sum_eq_zero
  rintro (i | j) _ <;> simp

theorem plug_form (f : J → P V) (c : Coeff V J) :
    plug f true (form c) = (∑ j, c (.inl j) * f j) + ∑ i, c (.inr i) * (X i ^ 2 - X i) := by
  rw [plug, expand, Fintype.sum_sum_type, aeval_X_left]
  rfl

theorem plug_extended (f : J → P V) (u : P V) (c : Coeff V (Option J)) :
    plug (extend f u) true (form c) = fresh c * u + plug f true (form (old c)) := by
  rw [plug_form, plug_form, Fintype.sum_option, add_assoc]
  rfl

theorem fresh_le (c : Coeff V (Option J)) : (fresh c).totalDegree ≤ (form c).totalDegree := by
  let z : Option J ⊕ V → P V := Sum.elim (fun i => i.elim 1 (fun _ => 0)) (fun _ => 0)
  have h := degree_subst (Sum.elim X z) (by rintro (i | (_ | j) | i) <;> simp [z]) (form c)
  rw [expand, Fintype.sum_sum_type, Fintype.sum_option, aeval_X_left] at h
  simpa [z, fresh] using h

theorem old_le (c : Coeff V (Option J)) : (form (old c)).totalDegree ≤ (form c).totalDegree := by
  let r : V → Cert V J := fun i => X (.inl i)
  let z : Option J ⊕ V → Cert V J := Sum.elim
    (fun i => i.elim 0 (fun j => X (.inr (.inl j)))) (fun i => X (.inr (.inr i)))
  have hr : aeval (R := K) r = rename (Sum.inl : V → Inputs V J) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, rename_X]
  have h := degree_subst (Sum.elim r z)
    (by rintro (i | (_ | j) | i) <;> simp [r, z]) (form c)
  rw [expand, Fintype.sum_sum_type, Fintype.sum_option, hr] at h
  rw [form, Fintype.sum_sum_type]
  simpa only [old, z, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
    mul_zero, zero_add] using h

end AffineIPS.Linear
namespace AffineIPS.Linear
open MvPolynomial
open scoped Classical
variable {V J : Type} [Fintype V] [Fintype J]

/-- Only the native Boolean coefficients are changed by this correction. -/
def correction (q : Test V) : Coeff V J :=
  Sum.elim (fun _ => 0) (fun i => if i ∈ q.support then -1 else 0)

theorem correction_value (f : J → P V) (q : Test V) (b : Bool) :
    plug f true (form (correction q)) = (1 - q.eqn b) * q.eqn b := by
  rw [plug_form]
  simp only [correction, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
    zero_add, ite_mul, neg_one_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib, ← defect q b]
  ring

theorem correction_le (q : Test V) : (form (correction (J := J) q)).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro s _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  suffices h : (correction q s : P V).totalDegree = 0 by
    exact (Nat.add_le_add_right (totalDegree_rename_le _ _) 1).trans (by simp [h])
  cases s with
  | inl j => simp [correction]
  | inr i => simp only [correction, Sum.elim_inr]; split <;> simp [totalDegree_neg]

theorem form_add (c d : Coeff V J) : form (c + d) = form c + form d := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem form_scale (u : P V) (c : Coeff V J) :
    form (fun i => u * c i) = rename Sum.inl u * form c := by
  simp only [form, map_mul, Finset.mul_sum, mul_assoc]

theorem multiply_le (u : P V) (c : Coeff V J) :
    (form (fun i => u * c i)).totalDegree ≤ u.totalDegree + (form c).totalDegree := by
  rw [form_scale]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_rename_le _ _) _)

theorem multiply_value (f : J → P V) (u : P V) (c : Coeff V J) :
    plug f true (form (fun i => u * c i)) = u * plug f true (form c) := by
  rw [form_scale, map_mul]
  congr 1
  rw [plug, aeval_rename]
  change aeval X u = u
  rw [aeval_X_left]; rfl

def descend (q : Test V) (b : Bool) (c : Coeff V (Option J)) : Coeff V J :=
  (fun i => (1 - q.eqn b) * old c i) + (fun i => fresh c * correction q i)

theorem descend_le (q : Test V) (b : Bool) (c : Coeff V (Option J)) :
    (form (descend q b c)).totalDegree ≤ (form c).totalDegree + 1 := by
  rw [descend, form_add]
  apply (totalDegree_add _ _).trans
  apply max_le
  · rw [add_comm (form c).totalDegree]
    exact (multiply_le _ _).trans (Nat.add_le_add (eqn_le q b) (old_le c))
  · exact (multiply_le _ _).trans (Nat.add_le_add (fresh_le c) (correction_le q))

theorem descend_value (f : J → P V) (q : Test V) (b : Bool) (c : Coeff V (Option J)) :
    plug f true (form (descend q b c)) =
      (1 - q.eqn b) * plug (extend f (q.eqn b)) true (form c) := by
  rw [descend, form_add, map_add, multiply_value, multiply_value, correction_value f q b,
    plug_extended]
  ring

theorem splice (t : Tree V) (f : J → P V) (h B : ℕ) (w : leaves t f h B) :
    proves f 1 h B := by
  induction t generalizing J h with
  | leaf => exact w
  | fork q l r ihl ihr =>
    rw [leaves] at w
    obtain ⟨c, hc, _, ec⟩ := ihl _ _ w.1
    obtain ⟨d, hd, _, ed⟩ := ihr _ _ w.2
    refine ⟨descend q false c + descend q true d, ?_, plug_zero _ _, ?_⟩
    · rw [form_add]
      apply (Nat.add_le_add_right (totalDegree_add _ _) h).trans
      have hl := descend_le q false c
      have hr := descend_le q true d
      omega
    · rw [form_add, map_add, descend_value, descend_value, ec, ed]
      simp only [Test.eqn, Bool.false_eq_true, if_false, if_true]
      ring

end AffineIPS.Linear

theorem solution : AffineIPS.Linear.Statement := by
  intro V J _ _ t f B h
  exact AffineIPS.Linear.splice t f 0 B h
