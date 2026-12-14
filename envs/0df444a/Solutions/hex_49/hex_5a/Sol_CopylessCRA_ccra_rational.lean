-- Prove2me | solution 1 for CopylessCRA.ccra_rational
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:27:24.243646+00:00
-- url     : https://prove2.me/submissions/bf09dcdd-f526-44f4-9150-595b6b8c8e7b

import Mathlib
import Definitions.hex_cd.hex_47.Def_CopylessCRA_CCRA
import Definitions.hex_8d.hex_b5.Def_CopylessCRA_IsRep
import Definitions.hex_4f.hex_ba.Def_CopylessCRA_IsCopylessMap

open CopylessCRA

namespace P2M_495a2514

open MvPolynomial

lemma mem_multiaffine_iff {r : ℕ} (p : MvPolynomial (Fin r) ℚ) :
    p ∈ multiaffine r ↔ ∀ i, degreeOf i p ≤ 1 := by
  rw [multiaffine, mem_restrictDegree]
  simp only [degreeOf_le_iff]
  exact ⟨fun h i m hm => h m hm i, fun h m hm i => h i m hm⟩

lemma mul_mem_multiaffine {r : ℕ} {p q : MvPolynomial (Fin r) ℚ} (hp : p ∈ multiaffine r)
    (hq : q ∈ multiaffine r) (hpq : Disjoint p.vars q.vars) : p * q ∈ multiaffine r := by
  rw [mem_multiaffine_iff] at *
  intro i
  refine (degreeOf_mul_le i p q).trans ?_
  by_cases hi : i ∈ p.vars
  · have : i ∉ q.vars := Finset.disjoint_left.mp hpq hi
    rw [mem_vars_iff_degreeOf_ne_zero, not_not] at this
    rw [this]; simpa using hp i
  · rw [mem_vars_iff_degreeOf_ne_zero, not_not] at hi
    rw [hi]; simpa using hq i

lemma prod_mem_multiaffine {r : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) ℚ)
    (hf : ∀ i ∈ s, f i ∈ multiaffine r)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i).vars (f j).vars) :
    (∏ i ∈ s, f i) ∈ multiaffine r := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [mem_multiaffine_iff]; intro i; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply mul_mem_multiaffine (hf a (Finset.mem_insert_self a s))
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)
    · refine Finset.disjoint_of_subset_right (vars_prod _) ?_
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h => ha (h ▸ hj))

lemma pullback_mem_multiaffine {r : ℕ} {P : Fin r → MvPolynomial (Fin r) ℚ}
    (hP : IsCopylessMap P) {h : MvPolynomial (Fin r) ℚ} (hh : h ∈ multiaffine r) :
    pullback P h ∈ multiaffine r := by
  rw [as_sum h, map_sum]
  refine Submodule.sum_mem _ (fun m hm => ?_)
  have hm1 : ∀ i, m i ≤ 1 := by
    rw [multiaffine, mem_restrictDegree] at hh
    exact hh m hm
  rw [pullback, AlgHom.toLinearMap_apply, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have : (m.prod fun i k => P i ^ k) = ∏ i ∈ m.support, P i := by
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have h0 : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have : m i = 1 := by have := hm1 i; omega
    rw [this, pow_one]
  rw [this]
  classical
  exact prod_mem_multiaffine _ _ (fun i _ => hP.1 i) (fun i _ j _ hij => hP.2 hij)

lemma expr_toPoly {r : ℕ} (e : Expr r) (he : e.vars.Nodup) :
    e.toPoly ∈ multiaffine r ∧ e.toPoly.vars ⊆ e.vars.toFinset := by
  induction e with
  | var i =>
    refine ⟨?_, ?_⟩
    · rw [mem_multiaffine_iff]; intro j
      simp only [Expr.toPoly, degreeOf_X]
      split_ifs <;> simp
    · simp [Expr.toPoly, Expr.vars, vars_X]
  | const c =>
    refine ⟨?_, ?_⟩
    · rw [mem_multiaffine_iff]; intro j; simp [Expr.toPoly]
    · simp [Expr.toPoly, vars_C]
  | add e e' ih ih' =>
    simp only [Expr.vars] at he
    rw [Multiset.nodup_add] at he
    obtain ⟨h1, h1'⟩ := ih he.1
    obtain ⟨h2, h2'⟩ := ih' he.2.1
    refine ⟨Submodule.add_mem _ h1 h2, ?_⟩
    simp only [Expr.toPoly, Expr.vars, Multiset.toFinset_add]
    exact (vars_add_subset _ _).trans (Finset.union_subset_union h1' h2')
  | mul e e' ih ih' =>
    simp only [Expr.vars] at he
    rw [Multiset.nodup_add] at he
    obtain ⟨h1, h1'⟩ := ih he.1
    obtain ⟨h2, h2'⟩ := ih' he.2.1
    refine ⟨?_, ?_⟩
    · apply mul_mem_multiaffine h1 h2
      refine Finset.disjoint_of_subset_left h1' (Finset.disjoint_of_subset_right h2' ?_)
      rw [Multiset.disjoint_toFinset]
      exact he.2.2
    · simp only [Expr.toPoly, Expr.vars, Multiset.toFinset_add]
      exact (vars_mul _ _).trans (Finset.union_subset_union h1' h2')

lemma tuple_copyless {r r' : ℕ} (e : Fin r' → Expr r) (he : IsCopylessTuple e) :
    (∀ i, (e i).vars.Nodup) ∧ ∀ i j, i ≠ j → Disjoint (e i).vars (e j).vars := by
  unfold IsCopylessTuple at he
  rw [Multiset.nodup_iff_count_le_one] at he
  constructor
  · intro i
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    refine le_trans ?_ (he a)
    rw [Multiset.count_sum']
    exact Finset.single_le_sum (f := fun k => Multiset.count a (e k).vars)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro i j hij
    rw [Multiset.disjoint_left]
    intro a hai haj
    have := he a
    rw [Multiset.count_sum'] at this
    have h2 : Multiset.count a (e i).vars + Multiset.count a (e j).vars ≤
        ∑ k, Multiset.count a (e k).vars := by
      have := Finset.sum_le_sum_of_subset (f := fun k => Multiset.count a (e k).vars)
        (Finset.subset_univ {i, j})
      rw [Finset.sum_pair hij] at this
      exact this
    have hi := Multiset.count_pos.mpr hai
    have hj := Multiset.count_pos.mpr haj
    omega

lemma updPoly_copyless {α : Type*} (C : CCRA α) (s : C.S) (a : α) :
    IsCopylessMap (C.updPoly s a) := by
  obtain ⟨h1, h2⟩ := tuple_copyless _ (C.upd_copyless s a)
  refine ⟨fun i => (expr_toPoly _ (h1 i)).1, ?_⟩
  intro i j hij
  have hi := (expr_toPoly _ (h1 i)).2
  have hj := (expr_toPoly _ (h1 j)).2
  refine Finset.disjoint_of_subset_left hi (Finset.disjoint_of_subset_right hj ?_)
  rw [Multiset.disjoint_toFinset]
  exact h2 i j hij

lemma toPoly_eval {r : ℕ} (e : Expr r) (x : Fin r → ℚ) :
    MvPolynomial.eval x e.toPoly = e.eval x := by
  induction e with
  | var i => simp [Expr.toPoly, Expr.eval]
  | const c => simp [Expr.toPoly, Expr.eval]
  | add e e' ih ih' => simp [Expr.toPoly, Expr.eval, ih, ih']
  | mul e e' ih ih' => simp [Expr.toPoly, Expr.eval, ih, ih']

lemma eval_aeval' {r : ℕ} (P : Fin r → MvPolynomial (Fin r) ℚ) (q : MvPolynomial (Fin r) ℚ)
    (x : Fin r → ℚ) :
    MvPolynomial.eval x (aeval P q) = MvPolynomial.eval (fun i => MvPolynomial.eval x (P i)) q := by
  have := comp_aeval_apply (f := P) (aeval x : MvPolynomial (Fin r) ℚ →ₐ[ℚ] ℚ) q
  simpa using this

lemma linOps_apply {α : Type*} (C : CCRA α) (w : List α) (s : C.S) (x : Fin C.r → ℚ) :
    MvPolynomial.eval x ((w.map C.linOp).prod C.linOut s) =
      (C.out (w.foldl C.step (s, x)).1).eval (w.foldl C.step (s, x)).2 := by
  induction w generalizing s x with
  | nil => simp [CCRA.linOut, toPoly_eval]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    show MvPolynomial.eval x (pullback (C.updPoly s a)
      ((w.map C.linOp).prod C.linOut (C.δ s a))) = _
    rw [pullback, AlgHom.toLinearMap_apply, eval_aeval', List.foldl_cons]
    have h1 : (fun i => MvPolynomial.eval x (C.updPoly s a i)) =
        fun i => (C.upd s a i).eval x := by
      funext i; simp [CCRA.updPoly, toPoly_eval]
    rw [h1, ih]
    rfl

lemma wordMat_nil' {α ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℚ) :
    wordMat M ([] : List α) = 1 := by
  simp [wordMat]

lemma wordMat_cons' {α ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℚ)
    (a : α) (w : List α) : wordMat M (a :: w) = M a * wordMat M w := by
  simp [wordMat]

end P2M_495a2514

open P2M_495a2514

theorem solution {α : Type*} (C : CCRA α) :
    (∀ (a : α) (h : C.S → MvPolynomial (Fin C.r) ℚ), (∀ s, h s ∈ multiaffine C.r) →
        ∀ s, C.linOp a h s ∈ multiaffine C.r) ∧
    (∀ w : List α, C.eval w = C.linInit ((w.map C.linOp).prod C.linOut)) ∧
    (∀ P P' : Fin C.r → MvPolynomial (Fin C.r) ℚ, IsCopylessMap P → IsCopylessMap P' →
        pullback (compMap P P') = pullback P' * pullback P) ∧
    ∃ (d : ℕ) (lam : Fin d → ℚ) (M : α → Matrix (Fin d) (Fin d) ℚ) (γ : Fin d → ℚ),
      IsRep C.eval lam M γ := by
  have part2 : ∀ w : List α, C.eval w = C.linInit ((w.map C.linOp).prod C.linOut) := by
    intro w
    rw [CCRA.linInit, LinearMap.comp_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply,
      MvPolynomial.aeval_eq_eval, linOps_apply]
    rfl
  refine ⟨?_, part2, ?_, ?_⟩
  · intro a h hh s
    show pullback (C.updPoly s a) (h (C.δ s a)) ∈ multiaffine C.r
    exact pullback_mem_multiaffine (updPoly_copyless C s a) (hh _)
  · intro P P' _ _
    apply LinearMap.ext
    intro h
    simp only [pullback, Module.End.mul_apply, AlgHom.toLinearMap_apply]
    exact (MvPolynomial.comp_aeval_apply (f := P) (MvPolynomial.aeval P') h).symm
  · have : Module.Finite ℚ (multiaffine C.r) := by
      show Module.Finite ℚ (MvPolynomial.restrictDegree (Fin C.r) ℚ 1)
      infer_instance
    let V := multiaffine C.r
    let B : α → Module.End ℚ (C.S → V) := fun a =>
      LinearMap.pi (fun s => ((pullback (C.updPoly s a)).restrict
        (fun h hh => pullback_mem_multiaffine (updPoly_copyless C s a) hh)) ∘ₗ
          LinearMap.proj (C.δ s a))
    let o : C.S → V := fun s => ⟨(C.out s).toPoly, (expr_toPoly _ (C.out_copyless s)).1⟩
    let L : (C.S → V) →ₗ[ℚ] ℚ :=
      (MvPolynomial.aeval C.x0).toLinearMap ∘ₗ V.subtype ∘ₗ LinearMap.proj C.s0
    have hB : ∀ w : List α, ∀ s,
        (((w.map B).prod o) s : MvPolynomial (Fin C.r) ℚ) = (w.map C.linOp).prod C.linOut s := by
      intro w
      induction w with
      | nil => intro s; rfl
      | cons a w ih =>
        intro s
        simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
        show pullback (C.updPoly s a) (((w.map B).prod o) (C.δ s a) : MvPolynomial _ ℚ) =
          pullback (C.updPoly s a) ((w.map C.linOp).prod C.linOut (C.δ s a))
        rw [ih]
    have hL : ∀ w : List α, C.eval w = L ((w.map B).prod o) := by
      intro w
      rw [part2 w]
      show MvPolynomial.aeval C.x0 ((w.map C.linOp).prod C.linOut C.s0) =
        MvPolynomial.aeval C.x0 (((w.map B).prod o) C.s0 : MvPolynomial _ ℚ)
      rw [hB]
    let b := Module.finBasis ℚ (C.S → V)
    refine ⟨Module.finrank ℚ (C.S → V), fun i => L (b i), fun a => LinearMap.toMatrix b b (B a),
      b.repr o, ?_⟩
    intro w
    have hW : wordMat (fun a => LinearMap.toMatrix b b (B a)) w =
        LinearMap.toMatrix b b ((w.map B).prod) := by
      induction w with
      | nil => rw [wordMat_nil', List.map_nil, List.prod_nil, LinearMap.toMatrix_one]
      | cons a w ih => rw [wordMat_cons', ih, List.map_cons, List.prod_cons, LinearMap.toMatrix_mul]
    rw [hW, LinearMap.toMatrix_mulVec_repr, hL]
    generalize (w.map B).prod o = y
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
