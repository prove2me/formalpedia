-- Prove2me | solution 1 for MatSemiBurnside.diameter_le_card
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:14:34.57882+00:00
-- url     : https://prove2.me/submissions/d119db15-744c-4f90-bd1b-42d743461505

import Definitions.hex_7d.hex_4d.Def_MatSemiBurnside_IsProdRepr
import Mathlib.Algebra.Group.Subsemigroup.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
namespace MatSemiBurnside

/-- **Diameter at most cardinality.** Guttenberg, Lhote, Shirmohammadi, Worrell, *Burnside Problems for Matrix Semigroup Quotients
with Applications to Border Complexity*, STOC 2027 submission (held version, sha256 1bc61d4e…), Appendix B, proof of Theorem 1, p.31: "Finally, a product
of minimum length in its class has pairwise incongruent nonempty prefix products. Otherwise, the
factor between two congruent prefixes could be omitted to obtain a shorter representative. Its
length is therefore at most the cardinality of the quotient."

**Formalization Note.** For a finite quotient ⟨X⟩/∼, every class has length at most |⟨X⟩/∼|
(`Nat.card`, which is the true cardinality since the quotient is finite). -/
theorem _root_.solution {d : ℕ} (hd : 0 < d) (X : Finset (Matrix (Fin d) (Fin d) ℚ)) (hX : X.Nonempty)
    (c : Con (Subsemigroup.closure (X : Set (Matrix (Fin d) (Fin d) ℚ)))) (hfin : Finite c.Quotient) :
    DiameterLE X c (Nat.card c.Quotient) := by
  classical
  let M := Matrix (Fin d) (Fin d) ℚ
  let A := Subsemigroup.closure (X : Set M)
  have list_mem (l : List M) (hne : l ≠ []) (hXl : ∀ x ∈ l, x ∈ X) : l.prod ∈ A := by
    induction l with
    | nil => exact (hne rfl).elim
    | cons x l ih =>
      have hx : x ∈ A := Subsemigroup.subset_closure (hXl x (by simp))
      by_cases hnil : l = []
      · simpa [hnil] using hx
      · exact A.mul_mem hx (ih hnil (fun y hy => hXl y (List.mem_cons_of_mem _ hy)))
  have lists (x : M) (hx : x ∈ A) : ∃ l : List M, l ≠ [] ∧ (∀ y ∈ l, y ∈ X) ∧ l.prod = x := by
    refine Subsemigroup.closure_induction (s := (X : Set M)) ?_ ?_ hx
    · intro y hy
      exact ⟨[y], by simp, by simpa using hy, by simp⟩
    · intro y z _ _ hy hz
      obtain ⟨l, hln, hl, hly⟩ := hy
      obtain ⟨r, hrn, hr, hrz⟩ := hz
      refine ⟨l ++ r, by simp [hln], ?_, by simp [List.prod_append, hly, hrz]⟩
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hl w hw
      · exact hr w hw
  intro a
  let repr (l : List M) := IsProdRepr X c l (a : c.Quotient)
  have exists_repr : ∃ k : ℕ, ∃ l : List M, l.length = k ∧ repr l := by
    obtain ⟨l, hne, hl, hprod⟩ := lists a.val a.property
    refine ⟨l.length, l, rfl, hne, hl, list_mem l hne hl, ?_⟩
    exact congrArg (fun x : A => (x : c.Quotient)) (Subtype.ext hprod)
  obtain ⟨l, hlen, hl⟩ := Nat.find_spec exists_repr
  refine ⟨l, ?_, hl⟩
  obtain ⟨hne, hgen, hprod, hclass⟩ := hl
  have pref_mem (i : Fin l.length) : (l.take (i.val+1)).prod ∈ A := by
    apply list_mem
    · intro he
      have h := congrArg List.length he
      simp [List.length_take, Nat.min_eq_left (by omega : i.val+1 ≤ l.length)] at h
    · exact fun y hy => hgen y (List.mem_of_mem_take hy)
  let q (i : Fin l.length) : c.Quotient := (⟨(l.take (i.val+1)).prod, pref_mem i⟩ : A)
  have shorter (i j : Fin l.length) (hij : i.val < j.val) (heq : q i = q j) : False := by
    let s := l.drop (j.val+1)
    let p := l.take (i.val+1)
    let r := l.take (j.val+1)
    have hs : r ++ s = l := List.take_append_drop _ _
    have hpn : p ≠ [] := by
      intro he
      have h := congrArg List.length he
      simp [p, List.length_take, Nat.min_eq_left (by omega : i.val+1 ≤ l.length)] at h
    have hg : ∀ y ∈ p ++ s, y ∈ X := by
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact hgen y (List.mem_of_mem_take h)
      · exact hgen y (List.mem_of_mem_drop h)
    have hps : p ++ s ≠ [] := by simp [hpn]
    have hmem := list_mem (p ++ s) hps hg
    have hsame : ((⟨(p ++ s).prod, hmem⟩ : A) : c.Quotient) = (a : c.Quotient) := by
      by_cases hempty : s = []
      · have hr : r = l := by simpa [hempty] using hs
        have hpq : ((⟨(p ++ s).prod, hmem⟩ : A) : c.Quotient) = q i := by
          apply congrArg (fun x : A => (x : c.Quotient))
          apply Subtype.ext
          simp [q, p, hempty]
        rw [hpq, heq]
        exact (congrArg (fun x : A => (x : c.Quotient)) (Subtype.ext (congrArg List.prod hr))).trans hclass
      · have hsm := list_mem s hempty (fun y hy => hgen y (List.mem_of_mem_drop hy))
        let u : A := ⟨s.prod, hsm⟩
        have hpq : (⟨(p ++ s).prod, hmem⟩ : A) = (⟨p.prod, pref_mem i⟩ : A) * u := by
          exact Subtype.ext (List.prod_append)
        have hrq : (⟨l.prod, hprod⟩ : A) = (⟨r.prod, pref_mem j⟩ : A) * u := by
          apply Subtype.ext
          exact (congrArg List.prod hs).symm.trans (List.prod_append)
        rw [hpq, Con.coe_mul, show ((⟨p.prod, pref_mem i⟩ : A) : c.Quotient) = q i from rfl, heq]
        rw [← hclass, hrq, Con.coe_mul]
    have hp_len : (p ++ s).length < l.length := by
      simp only [p, s, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : i.val+1 ≤ l.length)]
      omega
    have hmin := Nat.find_min' exists_repr (show ∃ w : List M, w.length = (p ++ s).length ∧ repr w from
      ⟨p ++ s, rfl, hps, hg, hmem, hsame⟩)
    omega
  have hinj : Function.Injective q := by
    intro i j heq
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact shorter i j h heq
    · exact shorter j i h heq.symm
  let : Fintype c.Quotient := Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective q hinj


end MatSemiBurnside
