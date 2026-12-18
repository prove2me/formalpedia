-- Prove2me | solution 1 for EFXMultigraph.caseD_setup_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:44.537218+00:00
-- url     : https://prove2.me/submissions/f85de11e-9b7b-474d-9818-5040b6ddad3d

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual

set_option autoImplicit false

open Classical

namespace EFXMultigraph
namespace PKGEA_setup

/-- Sorting a finite set of agents by a real key: an injective enumeration of `S` whose key
values are nondecreasing. -/
theorem exists_sorted {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) (k : ℕ) (hk : S.card = k) :
    ∃ e : Fin k → Fin n, Function.Injective e ∧ (∀ i, e i ∈ S) ∧ (∀ x ∈ S, ∃ i, e i = x) ∧
      Monotone (fun i => f (e i)) := by
  obtain ⟨L, hperm, hsort⟩ : ∃ L : List (Fin n), L.Perm S.toList ∧
      L.Pairwise (fun x y => decide (f x ≤ f y) = true) :=
    ⟨_, List.mergeSort_perm _ _,
      List.pairwise_mergeSort (fun a b c hab hbc => by simp at hab hbc ⊢; linarith)
        (fun a b => by rcases le_total (f a) (f b) with h | h <;> simp [h]) _⟩
  have hnd : L.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList S)
  have hlen : L.length = k := by rw [hperm.length_eq, Finset.length_toList, hk]
  have hmem : ∀ x, x ∈ L ↔ x ∈ S := fun x => by rw [hperm.mem_iff, Finset.mem_toList]
  refine ⟨fun i => L.get (Fin.cast hlen.symm i), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := (List.Nodup.get_inj_iff hnd).1 hij
    exact Fin.cast_injective _ this
  · intro i; exact (hmem _).1 (List.get_mem _ _)
  · intro x hx
    obtain ⟨i, hi⟩ := List.get_of_mem ((hmem x).2 hx)
    refine ⟨Fin.cast hlen i, ?_⟩
    rw [← hi]; rfl
  · intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · have := List.Pairwise.rel_get_of_lt hsort (a := Fin.cast hlen.symm i)
        (b := Fin.cast hlen.symm j) (by rw [Fin.lt_def]; exact h)
      exact of_decide_eq_true this

end PKGEA_setup
end EFXMultigraph

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X) (h : ∃ x y : Fin n, Resents U X x y) :
    ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n),
      CaseDSetup U X p d q l r := by
  obtain ⟨p, y0, hy0⟩ := h
  have hD : CondD U X := hX.2.2.2.2
  have honly : ∀ x y, Resents U X x y → x = p := fun x y hxy => hD x p ⟨y, hxy⟩ ⟨y0, hy0⟩
  set Q : Finset (Fin n) := Finset.univ.filter (fun y => Resents U X p y) with hQ
  have hQne : Q.Nonempty := ⟨y0, by simp [hQ, hy0]⟩
  obtain ⟨q, hqi, hqQ, hQq, hqm⟩ := PKGEA_setup.exists_sorted Q (fun y => I.v p (U.a p y))
    (Q.card - 1 + 1) (by have := hQne.card_pos; omega)
  set qk := q (Fin.last (Q.card - 1))
  set R : Finset (Fin n) := Finset.univ.filter (fun y => y ≠ p ∧ y ∉ Q) with hR
  obtain ⟨r, hri, hrR, hRr, hrm⟩ := PKGEA_setup.exists_sorted R (fun y => I.v qk (U.a qk y))
    R.card rfl
  refine ⟨p, Q.card - 1, q, R.card, r, hqi, hri, ?_, ?_, ?_, ?_, ?_, hqm, hrm⟩
  · intro i h
    have := hqQ i; simp only [hQ, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1 h.symm
  · intro j h
    have := hrR j; simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1 h
  · intro i j h
    have := hrR j; simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2 (h ▸ hqQ i)
  · intro x
    by_cases hxp : x = p
    · exact Or.inl hxp
    by_cases hxQ : x ∈ Q
    · obtain ⟨i, hi⟩ := hQq x hxQ; exact Or.inr (Or.inl ⟨i, hi.symm⟩)
    · obtain ⟨j, hj⟩ := hRr x (by simp [hR, hxp, hxQ])
      exact Or.inr (Or.inr ⟨j, hj.symm⟩)
  · intro x y
    constructor
    · intro hxy
      have hx := honly x y hxy
      subst hx
      obtain ⟨i, hi⟩ := hQq y (by simp [hQ, hxy])
      exact ⟨rfl, i, hi.symm⟩
    · rintro ⟨rfl, i, rfl⟩
      have := hqQ i; simpa [hQ] using this
