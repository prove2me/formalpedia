-- Prove2me | solution 1 for ApproxPolySatCH.Main.positive_valuation_implies_APS
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:17:15.043663+00:00
-- url     : https://prove2.me/submissions/d29dabe3-9fee-4af1-9ed9-d5bac9c2b080

import Definitions.hex_ae.hex_0a.Def_ApproxPolySatCH_Main_ResultantLanguages

set_option autoImplicit false

open ApproxPolySatCH.Main

namespace P2M_95c66cdf

theorem v_const_nonneg {k : Type} [Field k] (v : EpsilonValuation k) (c : Constants k) :
    0 ≤ v.val (constantsMap k c) := by
  by_cases hc : c = 0
  · rw [hc, map_zero, v.zero]; exact le_top
  · rw [v.constant c hc]

theorem v_neg {k : Type} [Field k] (v : EpsilonValuation k) (x : ValuedClosure k) :
    v.val (-x) = v.val x := by
  have h1 : (-x) = constantsMap k (-1) * x := by rw [map_neg, map_one]; ring
  rw [h1, v.multiply, v.constant (-1) (by simp), zero_add]

theorem pos_add {k : Type} [Field k] (v : EpsilonValuation k) {x y : ValuedClosure k}
    (hx : 0 < v.val x) (hy : 0 < v.val y) : 0 < v.val (x + y) :=
  lt_of_lt_of_le (lt_min hx hy) (v.add x y)

theorem pos_sum {k : Type} [Field k] (v : EpsilonValuation k) {ι : Type*} (s : Finset ι)
    (g : ι → ValuedClosure k) (h : ∀ i ∈ s, 0 < v.val (g i)) :
    0 < v.val (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, v.zero]; exact WithTop.coe_lt_top 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pos_add v (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem pos_mul_of_nonneg {k : Type} [Field k] (v : EpsilonValuation k) {x y : ValuedClosure k}
    (hx : 0 ≤ v.val x) (hy : 0 < v.val y) : 0 < v.val (x * y) := by
  rw [v.multiply]
  exact lt_of_lt_of_le hy (le_add_of_nonneg_left hx)

theorem pos_mul {k : Type} [Field k] (v : EpsilonValuation k) {x y : ValuedClosure k}
    (hx : 0 < v.val x) (hy : 0 < v.val y) : 0 < v.val (x * y) :=
  pos_mul_of_nonneg v hx.le hy

theorem pos_pow {k : Type} [Field k] (v : EpsilonValuation k) {x : ValuedClosure k}
    (hx : 0 < v.val x) (m : ℕ) (hm : m ≠ 0) : 0 < v.val (x ^ m) := by
  induction m with
  | zero => exact absurd rfl hm
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simpa using hx
    · rw [pow_succ]; exact pos_mul v (ih (by omega)) hx

theorem pos_prod {k : Type} [Field k] (v : EpsilonValuation k) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (g : ι → ValuedClosure k) (h : ∀ i ∈ s, 0 < v.val (g i)) :
    0 < v.val (∏ i ∈ s, g i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (by simp)
  | cons a s ha hs ih =>
    rw [Finset.prod_cons]
    exact pos_mul v (h a (Finset.mem_cons_self a s))
      (ih (fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem eval_pos_of_coeff_zero {k : Type} [Field k] (v : EpsilonValuation k) {N : ℕ}
    (y : Fin N → ValuedClosure k) (hy : ∀ i, 0 < v.val (y i))
    (p : MvPolynomial (Fin N) (Constants k)) (hp : MvPolynomial.coeff 0 p = 0) :
    0 < v.val (MvPolynomial.eval₂ (constantsMap k) y p) := by
  rw [MvPolynomial.eval₂_eq]
  apply pos_sum
  intro m hm
  apply pos_mul_of_nonneg v (v_const_nonneg v _)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hm) hp
  apply pos_prod v
  · exact Finsupp.support_nonempty_iff.mpr hm0
  · intro i hi
    exact pos_pow v (hy i) _ (Finsupp.mem_support_iff.mp hi)

theorem main {k : Type} [Field k] {n : ℕ} (f : Fin (n + 1) → Poly k n)
    (v : EpsilonValuation k) (a : Fin n → Constants k)
    (x : Fin n → ValuedClosure k) (hx : x ∈ prescribedFiber f a)
    (hlast : 0 < v.val (evaluateValued (f (Fin.last n)) x)) : APS f := by
  unfold APS RSCapacity.zClosure
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro g hg
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hg
  set G : MvPolynomial (Fin n) (Constants k) :=
    MvPolynomial.bind₁ (fun i => MvPolynomial.map (algebraMap k (Constants k)) (f i)) g
    with hGdef
  have hG : G = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    have h1 := hg _ ⟨z, rfl⟩
    show (MvPolynomial.eval₂Hom (RingHom.id _) z) _ = 0
    rw [MvPolynomial.eval₂Hom_bind₁]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.id_comp]
    exact h1
  set y : Fin (n + 1) → ValuedClosure k := fun i => evaluateValued (f i) x with hydef
  have hyg : MvPolynomial.eval₂ (constantsMap k) y g = 0 := by
    have h1 : MvPolynomial.eval₂ (constantsMap k) x G = 0 := by
      rw [hG, MvPolynomial.eval₂_zero]
    rw [hGdef, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_bind₁] at h1
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map] at h1
    exact h1
  have hypos : ∀ i, 0 < v.val (y i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · show 0 < v.val (evaluateValued (f j.castSucc) x)
      rw [hx j, v.multiply, v.parameter]
      exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (v_const_nonneg v _))
  have hR := eval_pos_of_coeff_zero v y hypos
    (g - MvPolynomial.C (MvPolynomial.coeff 0 g)) (by simp)
  have hc0 : MvPolynomial.coeff 0 g = 0 := by
    by_contra hne
    have h2 : constantsMap k (MvPolynomial.coeff 0 g) =
        -(MvPolynomial.eval₂ (constantsMap k) y (g - MvPolynomial.C (MvPolynomial.coeff 0 g))) := by
      rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, hyg]
      ring
    have h3 := v.constant _ hne
    rw [h2, v_neg] at h3
    rw [h3] at hR
    exact lt_irrefl _ hR
  rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_zero]
  simpa [MvPolynomial.constantCoeff] using hc0

end P2M_95c66cdf

theorem solution {k : Type} [Field k] {n : ℕ}
    (hn : 1 ≤ n) (f : Fin (n + 1) → Poly k n)
    (hf : ApproxPolySatCH.Main.MinimallyDependent f) (H : Poly k (n + 1))
    (hH : ApproxPolySatCH.Main.AnnihilatorPresentation f H) (v : ApproxPolySatCH.Main.EpsilonValuation k)
    (a : Fin n → ApproxPolySatCH.Main.Constants k) :
    (∃ x ∈ ApproxPolySatCH.Main.prescribedFiber f a, 0 < v.val (ApproxPolySatCH.Main.evaluateValued (f (Fin.last n)) x)) → ApproxPolySatCH.Main.APS f := by
  rintro ⟨x, hx, hlast⟩
  exact P2M_95c66cdf.main f v a x hx hlast

