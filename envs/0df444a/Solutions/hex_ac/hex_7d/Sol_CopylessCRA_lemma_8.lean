-- Prove2me | solution 1 for CopylessCRA.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:32:45.563037+00:00
-- url     : https://prove2.me/submissions/4d9872de-d979-4efe-8039-77bb35b60760

import Mathlib
import Definitions.hex_cd.hex_47.Def_CopylessCRA_CCRA
import Definitions.hex_4f.hex_ba.Def_CopylessCRA_IsCopylessMap

open CopylessCRA

namespace P2M_ac7db533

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

lemma eval_aeval' {r : ℕ} (P : Fin r → MvPolynomial (Fin r) ℚ) (q : MvPolynomial (Fin r) ℚ)
    (x : Fin r → ℚ) :
    MvPolynomial.eval x (aeval P q) = MvPolynomial.eval (fun i => MvPolynomial.eval x (P i)) q := by
  have := comp_aeval_apply (f := P) (aeval x : MvPolynomial (Fin r) ℚ →ₐ[ℚ] ℚ) q
  simpa using this

/-- On a coordinate line, a multiaffine polynomial is an affine function. -/
lemma line_affine {r : ℕ} {p : MvPolynomial (Fin r) ℚ} (hp : p ∈ multiaffine r)
    (z : Fin r → ℚ) (j : Fin r) (t : ℚ) :
    eval (Function.update z j t) p =
      eval (Function.update z j 0) p +
        t * (eval (Function.update z j 1) p - eval (Function.update z j 0) p) := by
  have hdeg : ∀ d ∈ p.support, d j ≤ 1 := by
    rw [multiaffine, mem_restrictDegree] at hp
    exact fun d hd => hp d hd j
  have hT : ∀ d : Fin r →₀ ℕ, ∀ s : ℚ, (∏ i, (Function.update z j s i) ^ (d i)) =
      s ^ (d j) * ∏ i ∈ Finset.univ.erase j, z i ^ (d i) := by
    intro d s
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [eval_eq']
  have key : ∀ d ∈ p.support,
      p.coeff d * ∏ i, (Function.update z j t i) ^ (d i) =
        p.coeff d * ∏ i, (Function.update z j 0 i) ^ (d i) +
          t * (p.coeff d * ∏ i, (Function.update z j 1 i) ^ (d i) -
            p.coeff d * ∏ i, (Function.update z j 0 i) ^ (d i)) := by
    intro d hd
    rw [hT d t, hT d 0, hT d 1]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdeg d hd) with h | h <;> rw [h] <;> ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

lemma line_invariant {r : ℕ} {p : MvPolynomial (Fin r) ℚ} (hp : p ∈ multiaffine r)
    (hc : ∀ (z : Fin r → ℚ) (j : Fin r),
      eval (Function.update z j 0) p = eval (Function.update z j 1) p) :
    ∀ u v : Fin r → ℚ, eval u p = eval v p := by
  have h1 : ∀ (z : Fin r → ℚ) (j : Fin r) (t : ℚ), eval (Function.update z j t) p = eval z p := by
    intro z j t
    have e1 := line_affine hp z j t
    have e2 := line_affine hp z j (z j)
    rw [Function.update_eq_self] at e2
    rw [e1, e2, hc z j]; ring
  have h2 : ∀ (s : Finset (Fin r)) (u v : Fin r → ℚ), (∀ i ∉ s, u i = v i) →
      eval u p = eval v p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro u v huv
      have : u = v := funext fun i => huv i (Finset.notMem_empty i)
      rw [this]
    | insert a s ha ih =>
      intro u v huv
      rw [← h1 u a (v a)]
      apply ih
      intro i hi
      by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]
        exact huv i (by simp [hia, hi])
  intro u v
  exact h2 Finset.univ u v (fun i hi => absurd (Finset.mem_univ i) hi)

lemma exists_line {r : ℕ} {p : MvPolynomial (Fin r) ℚ} (hp : p ∈ multiaffine r)
    (hnc : ¬ ∃ c : ℚ, p = C c) :
    ∃ (z : Fin r → ℚ) (j : Fin r),
      eval (Function.update z j 0) p ≠ eval (Function.update z j 1) p := by
  by_contra hcon
  push Not at hcon
  apply hnc
  refine ⟨eval 0 p, ?_⟩
  apply MvPolynomial.funext
  intro x
  rw [eval_C]
  exact line_invariant hp hcon x 0

lemma surj_of_nonconst {r : ℕ} {p : MvPolynomial (Fin r) ℚ} (hp : p ∈ multiaffine r)
    (hnc : ¬ ∃ c : ℚ, p = C c) (y : ℚ) : ∃ x : Fin r → ℚ, eval x p = y := by
  obtain ⟨z, j, hne⟩ := exists_line hp hnc
  have hBA : eval (Function.update z j 1) p - eval (Function.update z j 0) p ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hne)
  refine ⟨Function.update z j ((y - eval (Function.update z j 0) p) /
    (eval (Function.update z j 1) p - eval (Function.update z j 0) p)), ?_⟩
  rw [line_affine hp z j, div_mul_cancel₀ _ hBA]
  ring

lemma range_eq {r : ℕ} (P : Fin r → MvPolynomial (Fin r) ℚ) (hP : IsCopylessMap P) :
    Set.range (evalMap P) = coordSubspace P := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ i c hc
    simp [evalMap, hc]
  · intro hy
    have hx : ∀ i, ∃ x : Fin r → ℚ, eval x (P i) = y i := by
      intro i
      by_cases hfree : ∃ c : ℚ, P i = C c
      · obtain ⟨c, hc⟩ := hfree
        exact ⟨0, by rw [hc, eval_C, hy i c hc]⟩
      · exact surj_of_nonconst (hP.1 i) hfree (y i)
    choose xs hxs using hx
    classical
    let x : Fin r → ℚ := fun v => if h : ∃ i, v ∈ (P i).vars then xs h.choose v else 0
    refine ⟨x, funext fun i => ?_⟩
    show eval x (P i) = y i
    rw [← hxs i]
    refine eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
    have h : ∃ i, v ∈ (P i).vars := ⟨i, hv⟩
    have hi : h.choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP.2 hne) h.choose_spec hv
    simp only [x, dif_pos h, hi]

lemma ker_iff {r : ℕ} (P : Fin r → MvPolynomial (Fin r) ℚ) (hP : IsCopylessMap P)
    (h : MvPolynomial (Fin r) ℚ) :
    pullback P h = 0 ↔ ∀ x ∈ coordSubspace P, eval x h = 0 := by
  rw [← range_eq P hP]
  constructor
  · rintro hh _ ⟨x, rfl⟩
    have := congrArg (eval x) hh
    rw [pullback, AlgHom.toLinearMap_apply, eval_aeval', map_zero] at this
    exact this
  · intro hh
    apply MvPolynomial.funext
    intro x
    rw [pullback, AlgHom.toLinearMap_apply, eval_aeval', map_zero]
    exact hh _ ⟨x, rfl⟩

lemma finrank_eq {r : ℕ} (P : Fin r → MvPolynomial (Fin r) ℚ) (hP : IsCopylessMap P) :
    Module.finrank ℚ ((multiaffine r).map (pullback P)) = 2 ^ numFree P := by
  classical
  let cv : Fin r → ℚ := fun i => if h : ∃ c, P i = C c then h.choose else 0
  have hcv : ∀ i, ¬ IsFreeCoord P i → P i = C (cv i) := by
    intro i hi
    unfold IsFreeCoord at hi
    push Not at hi
    simp only [cv, dif_pos hi]
    exact hi.choose_spec
  let Q : Finset {i // IsFreeCoord P i} → MvPolynomial (Fin r) ℚ := fun J => ∏ i ∈ J, P i.val
  let Φ := Fintype.linearCombination ℚ Q
  have hrange : LinearMap.range Φ = (multiaffine r).map (pullback P) := by
    rw [Fintype.range_linearCombination]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨J, rfl⟩
      refine ⟨∏ i ∈ J, X i.val, ?_, ?_⟩
      · apply prod_mem_multiaffine
        · intro i _
          rw [mem_multiaffine_iff]; intro k; rw [degreeOf_X]; split_ifs <;> simp
        · intro i _ j _ hij
          rw [vars_X, vars_X]
          simp only [Finset.disjoint_singleton]
          exact fun h => hij (Subtype.ext h)
      · simp [Q, pullback, map_prod]
    · rw [Submodule.map_le_iff_le_comap]
      intro h hh
      rw [Submodule.mem_comap]
      rw [as_sum h, map_sum]
      refine Submodule.sum_mem _ (fun m hm => ?_)
      have hm1 : ∀ i, m i ≤ 1 := by
        rw [multiaffine, mem_restrictDegree] at hh
        exact hh m hm
      rw [pullback, AlgHom.toLinearMap_apply, aeval_monomial, ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ ?_
      have h1 : (m.prod fun i k => P i ^ k) = ∏ i ∈ m.support, P i := by
        rw [Finsupp.prod]
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have h0 : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have : m i = 1 := by have := hm1 i; omega
        rw [this, pow_one]
      rw [h1, ← Finset.prod_filter_mul_prod_filter_not m.support (fun i => IsFreeCoord P i)]
      have hc2 : ∏ i ∈ m.support.filter (fun i => ¬ IsFreeCoord P i), P i =
          C (∏ i ∈ m.support.filter (fun i => ¬ IsFreeCoord P i), cv i) := by
        rw [map_prod]
        exact Finset.prod_congr rfl (fun i hi => hcv i (Finset.mem_filter.mp hi).2)
      rw [hc2, mul_comm, C_mul']
      refine Submodule.smul_mem _ _
        (Submodule.subset_span ⟨m.support.subtype (fun i => IsFreeCoord P i), ?_⟩)
      simp only [Q]
      rw [Finset.prod_subtype_eq_prod_filter]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hc
    have hval : ∀ y : {i // IsFreeCoord P i} → ℚ, ∑ J, c J * ∏ i ∈ J, y i = 0 := by
      intro y
      let yy : Fin r → ℚ := fun k => if h : IsFreeCoord P k then y ⟨k, h⟩ else cv k
      have hyy : yy ∈ coordSubspace P := by
        intro k c' hk
        have hnf : ¬ IsFreeCoord P k := fun hf => hf ⟨c', hk⟩
        simp only [yy, dif_neg hnf]
        have := hcv k hnf
        rw [hk] at this
        exact ((C_inj ℚ _ _).mp this).symm
      rw [← range_eq P hP] at hyy
      obtain ⟨x, hx⟩ := hyy
      have := congrArg (eval x) hc
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      rw [smul_eval, map_prod]
      congr 1
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have := congrFun hx i.val
      simp only [evalMap] at this
      rw [this]
      simp only [yy, dif_pos i.2]
    funext K
    induction K using Finset.strongInduction with
    | H K ih =>
      have := hval (fun i => if i ∈ K then 1 else 0)
      simp only [Finset.prod_boole] at this
      rw [Finset.sum_eq_single K] at this
      · simpa using this
      · intro J _ hJK
        by_cases hsub : ∀ i ∈ J, i ∈ K
        · have hss : J ⊂ K := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hJK⟩
          have := ih J hss
          simp only [Pi.zero_apply] at this
          rw [this]; simp
        · rw [if_neg hsub, mul_zero]
      · intro h; exact absurd (Finset.mem_univ K) h
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_finset, numFree, Nat.card_eq_fintype_card]

end P2M_ac7db533

open P2M_ac7db533

theorem solution {r : ℕ} (P : Fin r → MvPolynomial (Fin r) ℚ) (hP : IsCopylessMap P) :
    Set.range (evalMap P) = coordSubspace P ∧
    Module.finrank ℚ ((multiaffine r).map (pullback P)) = 2 ^ numFree P ∧
    ∀ h ∈ multiaffine r,
      (pullback P h = 0 ↔ ∀ x ∈ coordSubspace P, MvPolynomial.eval x h = 0) :=
  ⟨range_eq P hP, finrank_eq P hP, fun h _ => ker_iff P hP h⟩
