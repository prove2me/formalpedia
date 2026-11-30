-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.random_looking
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:56:41.186629+00:00
-- url     : https://prove2.me/submissions/bfe80829-733c-429c-87c3-5231977cc3a2

import Mathlib
import Definitions.hex_85.hex_17.Def_GraphIsoTesting_FixedGraph_BinarySystems

namespace GraphIsoTesting.FixedGraph
namespace BINAux

open Finset

lemma card_comp_mul {G H : Type} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (Q : H → Prop)
    [DecidablePred Q] :
    (univ.filter fun x => Q (f x)).card * Fintype.card H =
      (univ.filter Q).card * Fintype.card G := by
  set c := (univ.filter fun g => f g = 0).card with hcdef
  have hc : ∀ w, (univ.filter fun g => f g = w).card = c := fun w =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf w) ⟨0, map_zero f⟩
  have h1 : (univ.filter fun x => Q (f x)).card = (univ.filter Q).card * c := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter Q)
      (by intro x hx; simpa using hx)]
    rw [sum_congr rfl (g := fun _ => c)]
    · simp
    intro w hw
    rw [← hc w, filter_filter]
    congr 1
    apply filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]; simpa using hw
  have h2 : Fintype.card G = Fintype.card H * c := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)]
    rw [sum_congr rfl (g := fun _ => c) (fun w _ => hc w)]
    simp
  rw [h1, h2]; ring

/-- Counting lemma: for a predicate depending only on coordinates in an independent row set. -/
lemma count_eq {m k : ℕ} (A : BinaryMatrix m k) (D : Finset (Fin m))
    (hD : LinearIndependent Bit (fun j : D => A j.val))
    (P : (Fin m → Bit) → Prop) [DecidablePred P]
    (hP : ∀ b b' : Fin m → Bit, (∀ j ∈ D, b j = b' j) → (P b ↔ P b')) :
    (univ.filter fun x => P (A.mulVec x)).card * 2 ^ m =
      (univ.filter P).card * 2 ^ k := by
  classical
  let B : Matrix D (Fin k) Bit := A.submatrix (fun j : D => j.val) id
  have hBrows : LinearIndependent Bit B.row := hD
  have hrank : B.rank = Fintype.card D := hBrows.rank_matrix
  have hsurjB : Function.Surjective B.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hrank
  let R : (Fin m → Bit) →ₗ[Bit] (D → Bit) := LinearMap.funLeft Bit Bit (fun j : D => j.val)
  have hsurjR : Function.Surjective R :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  let Q : (D → Bit) → Prop := fun w => ∃ b, R b = w ∧ P b
  have hBx : ∀ x, B.mulVecLin x = R (A.mulVec x) := by
    intro x; funext j; rfl
  have hQR : ∀ b, Q (R b) ↔ P b := by
    intro b
    constructor
    · rintro ⟨b', hb', hP'⟩
      refine (hP b' b ?_).1 hP'
      intro j hj
      have := congrFun hb' ⟨j, hj⟩
      simpa [R] using this
    · intro h; exact ⟨b, rfl, h⟩
  have e1 := card_comp_mul B.mulVecLin.toAddMonoidHom hsurjB Q
  have e2 := card_comp_mul R.toAddMonoidHom hsurjR Q
  have e1' : (univ.filter fun x => P (A.mulVec x)).card * Fintype.card (D → Bit) =
      (univ.filter Q).card * Fintype.card (Fin k → Bit) := by
    convert e1 using 3
    ext x; simp only [mem_filter, mem_univ, true_and]; exact (hQR _).symm
  have e2' : (univ.filter P).card * Fintype.card (D → Bit) =
      (univ.filter Q).card * Fintype.card (Fin m → Bit) := by
    convert e2 using 3
    ext x; simp only [mem_filter, mem_univ, true_and]; exact (hQR _).symm
  clear e1 e2
  have e1 := e1'
  have e2 := e2'
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at e1 e2
  have hpos : 0 < 2 ^ Fintype.card D := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (univ.filter fun x => P (A.mulVec x)).card * 2 ^ m * 2 ^ Fintype.card D
      = ((univ.filter fun x => P (A.mulVec x)).card * 2 ^ Fintype.card D) * 2 ^ m := by ring
    _ = (univ.filter Q).card * 2 ^ k * 2 ^ m := by rw [e1]
    _ = ((univ.filter Q).card * 2 ^ m) * 2 ^ k := by ring
    _ = ((univ.filter P).card * 2 ^ Fintype.card D) * 2 ^ k := by rw [e2]
    _ = (univ.filter P).card * 2 ^ k * 2 ^ Fintype.card D := by ring

/-- `τ` is a root-to-leaf transcript of the tree. -/
def PathOK {Q R : Type} : (q : ℕ) → QueryTree Q R q → List (Q × R) → Prop
  | 0, _, τ => τ = []
  | _ + 1, .inl _, τ => τ = []
  | q + 1, .inr (qry, next), τ =>
      match τ with
      | [] => False
      | (qq, a) :: τ' => qq = qry ∧ PathOK q (next a) τ'

lemma exec_fst_iff {Q R : Type} (q : ℕ) (t : QueryTree Q R q) (b : Q → R)
    (τ : List (Q × R)) :
    (execute q t b).1 = τ ↔ PathOK q t τ ∧ ∀ p ∈ τ, b p.1 = p.2 := by
  induction q generalizing τ with
  | zero =>
    simp only [execute, PathOK]
    constructor
    · intro h; subst h; simp
    · intro h; exact h.1.symm
  | succ q ih =>
    rcases t with out | ⟨qry, next⟩
    · simp only [execute, PathOK]
      constructor
      · intro h; subst h; simp
      · intro h; exact h.1.symm
    · rcases τ with _ | ⟨⟨qq, a⟩, τ'⟩
      · simp [execute, PathOK]
      · simp only [execute, PathOK, List.cons.injEq, Prod.mk.injEq, List.mem_cons,
          forall_eq_or_imp]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have := (ih (next (b qry)) τ').1 h3
          exact ⟨⟨h1.symm, h2 ▸ this.1⟩, h1 ▸ h2, this.2⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          have e : b qry = a := h1 ▸ h3
          refine ⟨⟨h1.symm, e⟩, ?_⟩
          rw [e]; exact (ih (next a) τ').2 ⟨h2, h4⟩

lemma pathOK_length {Q R : Type} (q : ℕ) (t : QueryTree Q R q) (τ : List (Q × R))
    (h : PathOK q t τ) : τ.length ≤ q := by
  induction q generalizing τ with
  | zero => simp only [PathOK] at h; subst h; simp
  | succ q ih =>
    rcases t with out | ⟨qry, next⟩
    · simp only [PathOK] at h; subst h; simp
    · rcases τ with _ | ⟨⟨qq, a⟩, τ'⟩
      · simp
      · simp only [PathOK] at h
        have := ih (next a) τ' h.2
        simp; omega

lemma tree_map_eq {m k q : ℕ} (A : BinaryMatrix m k)
    (hrows : IndependentRowsUpTo A (q : ℝ)) (t : QueryTree (Fin m) Bit q) :
    (PMF.uniformOfFintype (Fin k → Bit)).map (fun x => (execute q t (A.mulVec x)).1) =
      (PMF.uniformOfFintype (Fin m → Bit)).map (fun b => (execute q t b).1) := by
  classical
  ext τ
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [Finset.sum_ite, Finset.sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  -- cardinal identity
  have key : (univ.filter fun x : Fin k → Bit => τ = (execute q t (A.mulVec x)).1).card * 2 ^ m =
      (univ.filter fun b : Fin m → Bit => τ = (execute q t b).1).card * 2 ^ k := by
    by_cases hp : PathOK q t τ
    · let D : Finset (Fin m) := (τ.map Prod.fst).toFinset
      have hD : LinearIndependent Bit (fun j : D => A j.val) := by
        apply hrows
        have h1 : D.card ≤ τ.length := by
          calc D.card ≤ (τ.map Prod.fst).length := List.toFinset_card_le _
            _ = τ.length := by simp
        have := pathOK_length q t τ hp
        exact_mod_cast h1.trans this
      have h := count_eq A D hD (fun b => ∀ p ∈ τ, b p.1 = p.2) (by
        intro b b' hbb'
        constructor
        · intro h p hp'
          rw [← hbb' p.1 (by simp [D]; exact ⟨p.2, hp'⟩)]; exact h p hp'
        · intro h p hp'
          rw [hbb' p.1 (by simp [D]; exact ⟨p.2, hp'⟩)]; exact h p hp')
      convert h using 3
      · apply filter_congr; intro x _
        rw [eq_comm, exec_fst_iff]; simp [hp]
      · apply filter_congr; intro x _
        rw [eq_comm, exec_fst_iff]; simp [hp]
    · have e1 : (univ.filter fun x : Fin k → Bit => τ = (execute q t (A.mulVec x)).1) = ∅ := by
        apply filter_false_of_mem; intro x _ h
        exact hp ((exec_fst_iff q t _ τ).1 h.symm).1
      have e2 : (univ.filter fun b : Fin m → Bit => τ = (execute q t b).1) = ∅ := by
        apply filter_false_of_mem; intro x _ h
        exact hp ((exec_fst_iff q t _ τ).1 h.symm).1
      rw [e1, e2]; simp
  set X := (univ.filter fun x : Fin k → Bit => τ = (execute q t (A.mulVec x)).1).card
  set Y := (univ.filter fun b : Fin m → Bit => τ = (execute q t b).1).card
  have key' : (X : ENNReal) * 2 ^ m = (Y : ENNReal) * 2 ^ k := by exact_mod_cast key
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  rw [ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
  rw [mul_comm, key', mul_comm]

end BINAux
end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph in
theorem solution {m k q : ℕ} (A : BinaryMatrix m k)
    (hrows : IndependentRowsUpTo A (q : ℝ))
    (T : RandomizedTester (Fin m) Bit q) :
    transcriptLaw T (PMF.uniformOfFintype (Fin k → Bit)) (fun x => A.mulVec x) =
      transcriptLaw T (PMF.uniformOfFintype (Fin m → Bit)) (fun b => b) := by
  simp only [transcriptLaw, ← PMF.bind_pure_comp]
  rw [PMF.bind_comm (PMF.uniformOfFintype (Fin k → Bit)) T,
    PMF.bind_comm (PMF.uniformOfFintype (Fin m → Bit)) T]
  refine congrArg T.bind (funext fun tree => ?_)
  have := BINAux.tree_map_eq A hrows tree
  simp only [← PMF.bind_pure_comp] at this
  exact this
