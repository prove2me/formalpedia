-- Prove2me | solution 1 for P06_ProjectedBadStateRepair
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:40:35.406124+00:00
-- url     : https://prove2.me/submissions/1944d53f-0887-42f3-ae6a-7bf9b81c89a1

import Definitions.hex_b4.hex_3f.Def_P06_ProjectedRepairModel
import Mathlib.Tactic.Ring

noncomputable section
namespace ProjectedRepair
open MvPolynomial
variable {V W I : Type}

theorem prod_degree (s : Finset I) (p : I → Poly V) (q : ℕ) (hp : ∀ i, (p i).totalDegree ≤ q) :
    (∏ i ∈ s, (1 + p i)).totalDegree ≤ s.card * q := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, q := Finset.sum_le_sum fun i _ =>
      (totalDegree_add _ _).trans (max_le (by simp) (hp i))
    _ = _ := by simp

theorem subst_degree (g : W → Poly V) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : Poly W) :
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

variable [Fintype V]

def Lift (d : ℕ) (p : Poly V) : Prop := ∃ r, LinearFix r ∧ Repairs p r ∧ r.totalDegree ≤ d

namespace Lift
variable {d e : ℕ} {p t : Poly V}

theorem mono (h : Lift d p) (de : d ≤ e) : Lift e p := by
  obtain ⟨r, a, b, c⟩ := h
  exact ⟨r, a, b, c.trans de⟩

theorem zero (d : ℕ) : Lift d (0 : Poly V) :=
  ⟨0, ⟨fun _ => 0, by simp⟩, by simp [Repairs], by simp⟩

theorem boolean (x : V) : Lift 1 (boolGen x) := by
  classical
  refine ⟨X (.inr x), ⟨fun i => if i = x then 1 else 0, ?_⟩, ?_, by simp⟩
  · simp [apply_ite, ite_mul]
  · simp [Repairs, fixSlots]

theorem add (h : Lift d p) (h' : Lift d t) : Lift d (p + t) := by
  obtain ⟨r, ⟨a, ha⟩, ⟨rz, rb⟩, rd⟩ := h
  obtain ⟨s, ⟨b, hb⟩, ⟨sz, sb⟩, sd⟩ := h'
  refine ⟨r + s, ⟨fun i => a i + b i, ?_⟩, ?_, (totalDegree_add _ _).trans (max_le rd sd)⟩
  · simp only [ha, hb, map_add, add_mul, Finset.sum_add_distrib]
  · simp [Repairs, rz, sz, rb, sb]

theorem scale (h : Lift d p) (u : Poly V) : Lift (d + u.totalDegree) (p * u) := by
  obtain ⟨r, ⟨a, ha⟩, ⟨rz, rb⟩, rd⟩ := h
  have he (b : Bool) : aeval (fixSlots b) (rename Sum.inl u) = u := by
    rw [aeval_rename]
    change aeval X u = u
    rw [aeval_X_left]; rfl
  refine ⟨r * rename Sum.inl u, ⟨fun i => a i * u, ?_⟩, ?_,
    (totalDegree_mul _ _).trans (Nat.add_le_add rd (totalDegree_rename_le _ _))⟩
  · rw [ha, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]; ring
  · simp only [Repairs, map_mul, he, rz, rb, zero_mul, and_self]

end Lift

/-- Use support to avoid charging high-degree terms that cancel in a presentation. -/
theorem lift_induction (H : Poly W → Poly V) (base q : ℕ)
    (hc : ∀ a, H (C a) = 0) (ha : ∀ p t, H (p + t) = H p + H t)
    (hm : ∀ p i, p ≠ 0 → Lift (base + q * p.totalDegree) (H p) →
      Lift (base + q * (p.totalDegree + 1)) (H (p * X i))) (p : Poly W) :
    Lift (base + q * p.totalDegree) (H p) := by
  classical
  have h0 : H 0 = 0 := by simpa using hc 0
  have mon (s : W →₀ ℕ) (a : K) :
      Lift (base + q * (monomial s a).totalDegree) (H (monomial s a)) := by
    apply MvPolynomial.induction_on_monomial
      (motive := fun t : Poly W => Lift (base + q * t.totalDegree) (H t))
    · intro b; rw [hc]; exact Lift.zero _
    · intro f i ih
      by_cases hf : f = 0
      · rw [hf, zero_mul, h0]; exact Lift.zero _
      rw [totalDegree_mul_of_isDomain hf (X_ne_zero i), totalDegree_X]
      exact hm f i hf ih
  have aux (s : Finset (W →₀ ℕ)) (hs : s ⊆ p.support) :
      Lift (base + q * p.totalDegree) (H (∑ m ∈ s, monomial m (coeff m p))) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, h0]; exact Lift.zero _
    | @insert m s h ih =>
      rw [Finset.sum_insert h, ha]
      apply Lift.add _ (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))
      apply (mon m _).mono
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((totalDegree_monomial_le _ _).trans
        (le_totalDegree (hs (Finset.mem_insert_self _ _))))) _
  simpa only [support_sum_monomial_coeff] using aux p.support (Finset.Subset.refl _)

end ProjectedRepair
namespace ProjectedRepair
open MvPolynomial
variable {V I : Type} [Fintype V]

def defect (p : Poly V) := p ^ 2 + p

theorem lift_defect (p : Poly V) : Lift (2 * p.totalDegree) (defect p) := by
  suffices h : Lift (0 + 2 * p.totalDegree) (defect p) by simpa using h
  apply lift_induction defect 0 2
  · intro a
    have h : ∀ t : K, t ^ 2 + t = 0 := by decide
    rw [defect, ← map_pow, ← map_add, h, map_zero]
  · intro u v
    have h : (2 : Poly V) = 0 := by simpa using CharP.cast_eq_zero (Poly V) 2
    unfold defect
    rw [add_sq, h]; ring
  · intro t i _ ih
    have he : defect (t * X i) = defect t * X i ^ 2 + boolGen i * t := by
      unfold defect boolGen
      rw [← CharTwo.sub_eq_add (t ^ 2) t, ← CharTwo.sub_eq_add (X i ^ 2) (X i),
        ← CharTwo.sub_eq_add ((t * X i) ^ 2) (t * X i)]
      ring
    rw [he]
    apply Lift.add
    · exact (ih.scale _).mono (by rw [totalDegree_X_pow]; omega)
    · exact ((Lift.boolean i).scale t).mono (by omega)

variable [Fintype I] (p : I → Poly V) (q : ℕ) (hq : 2 ≤ q) (hp : ∀ i, (p i).totalDegree ≤ q)

include hp in
theorem projected_input (i : I) : Lift (Fintype.card I * q + q) (bad p * p i) := by
  classical
  let s := (Finset.univ : Finset I).erase i
  let rest := ∏ j ∈ s, (1 + p j)
  have he : bad p * p i = defect (p i) * rest := by
    rw [bad, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    change ((1 + p i) * rest) * p i = _
    rw [defect]; ring
  rw [he]
  apply ((lift_defect _).scale rest).mono
  have hh : s.card + 1 = Fintype.card I := by
    simpa only [s, Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ i)
  apply (Nat.add_le_add (Nat.mul_le_mul_left 2 (hp i)) (prod_degree s p q hp)).trans
  rw [← hh, Nat.add_mul, one_mul]; omega

include hq hp in
theorem input (x : V ⊕ I ⊕ V) :
    Lift (Fintype.card I * q + q) (bad p * (slots p true x - slots p false x)) := by
  rcases x with i | i | i
  · simp only [slots, sub_self, mul_zero]; exact Lift.zero _
  · simpa [slots] using projected_input p q hp i
  · simp only [slots, if_true, Bool.false_eq_true, if_false, sub_zero]
    rw [mul_comm (bad p)]
    apply ((Lift.boolean i).scale (bad p)).mono
    have hd : (bad p).totalDegree ≤ Fintype.card I * q := by
      simpa only [Finset.card_univ, bad] using prod_degree Finset.univ p q hp
    omega

def difference (c : Cert V I) := bad p * (aeval (slots p true) c - aeval (slots p false) c)

include hq hp in
theorem sweep (c : Cert V I) : Lift (Fintype.card I * q + q * c.totalDegree) (difference p c) := by
  apply lift_induction (difference p) (Fintype.card I * q) q
  · intro a; simp [difference]
  · intro u v; simp only [difference, map_add]; ring
  · intro t i _ ih
    have he : difference p (t * X i) = difference p t * slots p true i +
        bad p * (slots p true i - slots p false i) * aeval (slots p false) t := by
      simp only [difference, map_mul, aeval_X]; ring
    rw [he, Nat.mul_add, Nat.mul_one]
    apply Lift.add
    · apply (ih.scale _).mono
      have h : (slots p true i).totalDegree ≤ q := by
        rcases i with j | j | j
        · simp [slots]; omega
        · simpa [slots] using hp j
        · apply (totalDegree_add _ _).trans
          simp only [totalDegree_X_pow, totalDegree_X]; omega
      omega
    · apply ((input p q hq hp i).scale _).mono
      have hh := subst_degree (slots p false) (by rintro (x | x | x) <;> simp [slots]) t
      have hmul : t.totalDegree ≤ q * t.totalDegree := by
        simpa using Nat.mul_le_mul_right t.totalDegree (show 1 ≤ q by omega)
      omega

include hq hp in
theorem reverse (c : Cert V I) (hc : Valid p c) :
    Lift (Fintype.card I * q + q * c.totalDegree) (bad p) := by
  simpa only [difference, hc.1, hc.2, sub_zero, mul_one] using sweep p q hq hp c

end ProjectedRepair
namespace ProjectedRepair
open MvPolynomial
variable {V I J : Type} [Fintype I]

theorem embed_eval (f : J → Poly V) (b : Bool) (r : FixPoly V) :
    aeval (slots f b) (embed r) = aeval (fixSlots b) r := by
  rw [embed, aeval_rename]
  congr 2
  funext s
  cases s <;> rfl

theorem assemble_valid (p : I → Poly V) (f : J → Poly V) (y : I → Cert V J)
    (hz : ∀ i, aeval (slots f false) (y i) = 0) (he : ∀ i, aeval (slots f true) (y i) = p i)
    (r : FixPoly V) (hr : Repairs (bad p) r) : Valid f (assemble y r) := by
  constructor
  · simp only [assemble, map_add, map_one, bad, map_prod, hz, add_zero,
      Finset.prod_const_one, embed_eval, hr.1, CharTwo.add_self_eq_zero]
  · rw [assemble, map_add, map_add, map_one, embed_eval, hr.2]
    simp only [bad, map_prod, map_add, map_one, he, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem assemble_degree (y : I → Cert V J) (hy : ∀ i, (y i).totalDegree ≤ 1) (r : FixPoly V) :
    (assemble y r).totalDegree ≤ max (Fintype.card I) r.totalDegree := by
  apply (totalDegree_add _ _).trans
  apply max_le_max _ (totalDegree_rename_le _ _)
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) ?_
  simpa [bad] using prod_degree Finset.univ y 1 hy

theorem forward (p : I → Poly V) (r : FixPoly V) (hr : Repairs (bad p) r) :
    Valid p (assemble source r) ∧
    (assemble (source (I := I)) r).totalDegree ≤ max (Fintype.card I) r.totalDegree := by
  exact ⟨assemble_valid p p source (by simp [source, slots]) (by simp [source, slots]) r hr,
    assemble_degree _ (by simp [source]) r⟩

theorem matrix [Fintype J] (A : I → J → K) (f : J → Poly V) (r : FixPoly V)
    (hr : Repairs (bad (project A f)) r) : Valid f (assemble (project A source) r) ∧
    (assemble (project A source) r).totalDegree ≤ max (Fintype.card I) r.totalDegree := by
  constructor
  · apply assemble_valid (project A f) f _ _ _ r hr
    · simp [project, source, slots]
    · simp [project, source, slots, algebraMap_eq]
  · apply assemble_degree
    intro i
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp [source])

end ProjectedRepair

open ProjectedRepair

theorem solution : ProjectedRepair.Statement := by
  intro V I _ _ p
  refine ⟨⟨?_, fun ⟨r, hr⟩ => ⟨_, (forward p r hr).1⟩⟩, forward p,
    fun q hq hp => ProjectedRepair.reverse p q hq hp, ?_⟩
  · rintro ⟨c, hc⟩
    let q := max 2 (Finset.univ.sup fun i => (p i).totalDegree)
    have hp (i : I) : (p i).totalDegree ≤ q :=
      le_max_of_le_right (Finset.le_sup (f := fun j => (p j).totalDegree) (Finset.mem_univ i))
    obtain ⟨r, _, hr, _⟩ := ProjectedRepair.reverse p q (le_max_left _ _) hp c hc
    exact ⟨r, hr⟩
  · intro J _ A f e r hr
    exact matrix A f r (e ▸ hr)
