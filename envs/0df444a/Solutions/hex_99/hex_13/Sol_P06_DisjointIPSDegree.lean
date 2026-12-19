-- Prove2me | solution 1 for P06_DisjointIPSDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:47:39.932186+00:00
-- url     : https://prove2.me/submissions/344c32db-686f-4d8a-b7be-22bd015c43fd

import Definitions.hex_38.hex_e0.Def_P06_DisjointIPSModel
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace DisjointIPS
open MvPolynomial PiTensorProduct

namespace System
variable (S : System)

theorem word_cons (a : S.Input) (l : List S.Input) :
    S.word (a :: l) = X a * S.word l := by simp [word]

theorem degree_cons (a : S.Input) (l : List S.Input) :
    S.degree (a :: l) = S.cost a + S.degree l := by simp [degree]

theorem subst_X (b : Bool) (a : S.Input) : S.subst b (X a) = S.value b a :=
  aeval_X _ _

theorem word_cases (l : List S.Input) :
    S.subst false (S.word l) = 0 ∨ S.subst false (S.word l) = S.subst true (S.word l) := by
  induction l with
  | nil => exact .inr (by simp [word])
  | cons a l ih =>
    rw [word_cons, map_mul, map_mul, subst_X, subst_X]
    rcases S.kind a with ha | ha
    · exact .inl (by rw [ha, zero_mul])
    rcases ih with h | h
    · exact .inl (by rw [h, mul_zero])
    · exact .inr (by rw [ha, h])

theorem word_monomial (l : List S.Input) :
    ∃ m : S.Input →₀ ℕ, S.word l = monomial m 1 ∧ S.degree l = Finsupp.weight S.cost m := by
  induction l with
  | nil => exact ⟨0, by simp [word, monomial_zero'], by simp [degree]⟩
  | cons a l ih =>
    obtain ⟨m, hm, hw⟩ := ih
    refine ⟨m + Finsupp.single a 1, ?_, ?_⟩
    · rw [word_cons, hm, monomial_add_single, pow_one, mul_comm]
    · rw [degree_cons, hw, map_add, Finsupp.weight_single, one_smul, add_comm]

theorem monomial_word (m : S.Input →₀ ℕ) :
    ∃ l, S.word l = monomial m 1 ∧ S.degree l = Finsupp.weight S.cost m := by
  induction m using Finsupp.induction₂ with
  | zero => exact ⟨[], by simp [word, monomial_zero'], by simp [degree]⟩
  | add_single a n m _ _ ih =>
    obtain ⟨l, hm, hw⟩ := ih
    refine ⟨l ++ List.replicate n a, ?_, ?_⟩
    · rw [monomial_add_single, ← hm]
      simp [word]
    · rw [map_add, Finsupp.weight_single, ← hw]
      simp [degree]

theorem bounded_iff (p : Poly S.Input) (d : ℕ) :
    p ∈ S.bounded d ↔ p.weightedTotalDegree S.cost ≤ d := by
  classical
  rw [weightedTotalDegree, Finset.sup_le_iff]
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨l, hl, rfl⟩ := hq
      obtain ⟨m, hm, hw⟩ := S.word_monomial l
      rw [hm]
      intro n hn
      have eq := Finset.mem_singleton.mp (support_monomial_subset hn)
      rwa [eq, ← hw]
    | zero => simp
    | add x y _ _ hx hy =>
      intro n hn
      exact (Finset.mem_union.mp (support_add hn)).elim (hx n) (hy n)
    | smul a x _ hx => exact fun n hn => hx n (support_smul hn)
  · intro hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro m hm
    obtain ⟨l, he, hw⟩ := S.monomial_word m
    have hb : monomial m (1 : K) ∈ S.bounded d :=
      Submodule.subset_span ⟨l, hw.trans_le (hp m hm), he⟩
    simpa only [smul_monomial, smul_eq_mul, mul_one] using
      (S.bounded d).smul_mem (coeff m p) hb

theorem separate (d : ℕ) (h : ¬ S.feasible d) :
    ∃ f : Poly S.Var →ₗ[K] K, f 1 ≠ 0 ∧ ∀ l, S.degree l ≤ d →
      f (S.subst false (S.word l)) = f (S.subst true (S.word l)) := by
  let V := (S.bounded d ⊓ LinearMap.ker (S.subst false).toLinearMap).map
    (S.subst true).toLinearMap
  have hn : (1 : Poly S.Var) ∉ V := by
    rintro ⟨p, ⟨hp, hz⟩, ho⟩
    exact h ⟨p, (S.bounded_iff p d).mp hp, hz, ho⟩
  obtain ⟨f, hf, hk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨f, hf, fun l hl => ?_⟩
  rcases S.word_cases l with hz | he
  · have hv : S.subst true (S.word l) ∈ V :=
      ⟨S.word l, ⟨Submodule.subset_span ⟨l, hl, rfl⟩, hz⟩, rfl⟩
    have hm : f (S.subst true (S.word l)) ∈ V.map f := Submodule.mem_map_of_mem hv
    rw [hk, Submodule.mem_bot] at hm
    rw [hz, map_zero, hm]
  · rw [he]

theorem sat_infinite (h : S.satisfiable) : S.minimum = ⊤ := by
  obtain ⟨x, hx⟩ := h
  have eq : (aeval x).comp (S.subst false) = (aeval x).comp (S.subst true) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, subst_X, hx]
  apply top_unique
  refine le_iInf₂ fun d ⟨p, _, hz, ho⟩ => ?_
  have hh := DFunLike.congr_fun eq p
  simp [hz, ho] at hh

end System

theorem CNF.sat_infinite (C : CNF) (w : ℕ) (h : C.satisfied) :
    (C.system w).minimum = ⊤ := by
  obtain ⟨x, hx⟩ := h
  let v : Fin C.n → K := fun i => if x i then 1 else 0
  apply System.sat_infinite
  refine ⟨v, ?_⟩
  intro a
  change C.raw ⊕ Fin (C.m + C.n) at a
  cases a with
  | inl i => rfl
  | inr j =>
    change aeval v (0 : Poly (Fin C.n)) =
      aeval v (Fin.append C.violation (fun i : Fin C.n => X i ^ 2 - X i) j)
    rw [map_zero]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, violation, ← List.prod_hom]
      obtain ⟨⟨i, b⟩, hm, he⟩ := hx j
      apply Eq.symm
      apply List.prod_eq_zero
      rw [List.map_map]
      apply List.mem_map.mpr
      refine ⟨(i, b), hm, ?_⟩
      change x i = b at he
      cases b <;> simp [v, he]
    | right i =>
      rw [Fin.append_right, map_sub, map_pow, aeval_X]
      cases hxi : x i <;> simp [v, hxi]

variable {ι : Type} (S : ι → System)

theorem upper (i : ι) (d : ℕ) (h : (S i).feasible d) : (join S).feasible d := by
  obtain ⟨p, hp, hz, ho⟩ := h
  let e : Poly (S i).Input →ₐ[K] Poly (join S).Input :=
    rename (Sigma.mk (β := fun j => (S j).Input) i)
  let r : Poly (S i).Var →ₐ[K] Poly (join S).Var :=
    rename (Sigma.mk (β := fun j => (S j).Var) i)
  have commute (b : Bool) : ((join S).subst b).comp e = r.comp ((S i).subst b) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, e, rename_X, System.subst_X]
    exact (join S).subst_X b ⟨i, a⟩
  refine ⟨e p, ?_, ?_, ?_⟩
  · clear hz ho
    apply ((join S).bounded_iff _ _).mp
    replace hp := ((S i).bounded_iff _ _).mpr hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨l, hl, rfl⟩ := hq
      apply Submodule.subset_span
      refine ⟨l.map (Sigma.mk (β := fun j => (S j).Input) i), ?_, ?_⟩
      · simpa only [System.degree, List.map_map, Function.comp_def, join] using hl
      · simp [System.word, e, ← List.prod_hom, Function.comp_def]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · change (((join S).subst false).comp e) p = _
    rw [commute, AlgHom.comp_apply, hz, map_zero]
  · change (((join S).subst true).comp e) p = _
    rw [commute, AlgHom.comp_apply, ho, map_one]

abbrev Tensor := PiTensorProduct K (fun i => Poly (S i).Var)

variable [DecidableEq ι]

def split : Poly (join S).Var →ₐ[K] Tensor S :=
  aeval fun a => singleAlgHom (R := K) (A := fun i => Poly (S i).Var) a.1 (X a.2)

theorem split_rename (i : ι) (p : Poly (S i).Var) :
    split S (rename (Sigma.mk i) p) = singleAlgHom i p := by
  have he : (split S).comp (rename (Sigma.mk i)) =
      singleAlgHom (R := K) (A := fun i => Poly (S i).Var) i := by
    apply MvPolynomial.algHom_ext
    intro a
    rw [AlgHom.comp_apply, rename_X, split, aeval_X]
  exact DFunLike.congr_fun he p

theorem factor (l : List (join S).Input) :
    ∃ w : ∀ i, List (S i).Input, (∀ i, (S i).degree (w i) ≤ (join S).degree l) ∧
      ∀ b, split S ((join S).subst b ((join S).word l)) =
        tprod K (fun i => (S i).subst b ((S i).word (w i))) := by
  induction l with
  | nil =>
    refine ⟨fun _ => [], fun i => le_rfl, fun b => ?_⟩
    simp only [System.word, List.map_nil, List.prod_nil, map_one]
    rfl
  | cons a l ih =>
    obtain ⟨i, a⟩ := a
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨Function.update w i (a :: w i), fun j => ?_, fun b => ?_⟩
    · rw [System.degree_cons]
      by_cases h : j = i
      · subst j
        rw [Function.update_self, System.degree_cons]
        exact Nat.add_le_add_left (hw i) _
      · rw [Function.update_of_ne h]
        exact (hw j).trans (Nat.le_add_left _ _)
    · rw [System.word_cons, map_mul, System.subst_X, map_mul, he]
      change split S (rename (Sigma.mk i) ((S i).value b a)) * _ = _
      rw [split_rename, singleAlgHom_apply, tprod_mul_tprod]
      congr 1
      funext j
      rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
      by_cases h : j = i
      · subst j
        rw [Function.update_self, Pi.mulSingle_eq_same, System.word_cons, map_mul, System.subst_X]
      · rw [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h, one_mul]

variable [Fintype ι]

theorem lower (d : ℕ) (h : (join S).feasible d) : ∃ i, (S i).feasible d := by
  by_contra hn
  have no (i : ι) : ¬ (S i).feasible d := fun hi => hn ⟨i, hi⟩
  choose f hf he using fun i => (S i).separate d (no i)
  let L : Tensor S →ₗ[K] K := lift ((MultilinearMap.mkPiAlgebra K ι K).compLinearMap f)
  have eval (x : ∀ i, Poly (S i).Var) : L (tprod K x) = ∏ i, f i (x i) := by
    exact lift.tprod x
  have nz : L 1 ≠ 0 := by
    rw [PiTensorProduct.one_def, eval]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hf i
  have same (p : Poly (join S).Input) (hp : p ∈ (join S).bounded d) :
      L (split S ((join S).subst false p)) = L (split S ((join S).subst true p)) := by
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨l, hl, rfl⟩ := hq
      obtain ⟨w, hw, eq⟩ := factor S l
      rw [eq, eq, eval, eval]
      exact Finset.prod_congr rfl fun i _ => he i (w i) ((hw i).trans hl)
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx => simp only [map_smul, hx]
  obtain ⟨p, hp, hz, ho⟩ := h
  have contra := same p (((join S).bounded_iff _ _).mpr hp)
  rw [hz, ho, map_zero, map_one, map_zero] at contra
  exact nz contra.symm

end DisjointIPS

open DisjointIPS

theorem solution : DisjointIPS.Statement := by
  classical
  refine ⟨?_, CNF.sat_infinite⟩
  intro ι _ S
  have iff (d : ℕ) : (join S).feasible d ↔ ∃ i, (S i).feasible d :=
    ⟨lower S d, fun ⟨i, h⟩ => upper S i d h⟩
  refine ⟨iff, le_antisymm (le_iInf fun i => le_iInf₂ fun d h => ?_) (le_iInf₂ fun d h => ?_),
    fun i => (S i).sat_infinite⟩
  · exact iInf₂_le d (upper S i d h)
  · obtain ⟨i, hi⟩ := (iff d).mp h
    exact (iInf_le (fun j => (S j).minimum) i).trans (iInf₂_le d hi)
