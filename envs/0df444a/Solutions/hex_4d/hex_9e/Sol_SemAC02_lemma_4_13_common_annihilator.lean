-- Prove2me | solution 1 for SemAC02.lemma_4_13_common_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-11-17T18:38:41.126289+00:00
-- url     : https://prove2.me/submissions/2ab20879-3461-4a40-ac2a-ea9158c75331

import Definitions.hex_e3.hex_e2.Def_AC02Frege_ML
import Definitions.hex_fa.hex_59.Def_AC02Frege_lift
import Definitions.hex_52.hex_6a.Def_SemAC02_Ble
import Definitions.hex_df.hex_98.Def_SemAC02_multiplierSpace
import Mathlib
import Definitions.hex_2b.hex_82.Def_AC02Frege_PC
import Definitions.hex_09.hex_33.Def_SemAC02_nDivision
import Theorems.hex_19.hex_59.Thm_SemAC02_lemma_4_9_product_approximation
import Definitions.hex_a5.hex_8f.Def_SemAC02_Circ
import Definitions.hex_48.hex_9b.Def_SemAC02_arith
import Definitions.hex_f9.hex_69.Def_SemAC02_lift

section
-- Solutions.BooleanAlgebra

open MvPolynomial AC02Frege
namespace AC02Frege.BooleanAlgebra

theorem ml_monomial {V : Type*} (s : V →₀ ℕ) (c : ZMod 2) :
    ML (monomial s c) = monomial (sqfree s) c := by
  have h := (basisMonomials V (ZMod 2)).constr_basis (ZMod 2)
    (fun t => monomial (sqfree t) (1 : ZMod 2)) s
  have hc : monomial s c = c • monomial s (1 : ZMod 2) := by
    simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul]
  change c • ((basisMonomials V (ZMod 2)).constr (ZMod 2)
    (fun t => monomial (sqfree t) (1 : ZMod 2)) (monomial s 1)) = _
  rw [show monomial s (1 : ZMod 2) = basisMonomials V (ZMod 2) s by rfl]
  rw [h]
  simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem ml_multilinear {V : Type*} (p : MvPolynomial V (ZMod 2)) :
    IsMultilinear (ML p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [ml_monomial]
    intro t ht v
    have ht' : t = sqfree s := (Finset.mem_singleton.mp (support_monomial_subset ht))
    subst t
    simp [sqfree, Finsupp.mapRange_apply]
  | add p q hp hq =>
    rw [map_add]
    intro s hs v
    rcases Finset.mem_union.mp (support_add hs) with hs | hs
    · exact hp s hs v
    · exact hq s hs v


theorem sqfree_support {V : Type*} (s : V →₀ ℕ) : (sqfree s).support = s.support := by
  classical
  ext i
  simp only [Finsupp.mem_support_iff, sqfree, Finsupp.mapRange_apply]
  omega

theorem sqfree_eq_self {V : Type*} (s : V →₀ ℕ) (hs : ∀ i, s i ≤ 1) : sqfree s = s := by
  ext i
  simp only [sqfree, Finsupp.mapRange_apply, min_eq_left (hs i)]

theorem ml_of_multilinear {V : Type*} (p : MvPolynomial V (ZMod 2))
    (hp : IsMultilinear p) : ML p = p := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, ml_monomial]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [sqfree_eq_self s (hp s hs)]

theorem ml_idempotent {V : Type*} (p : MvPolynomial V (ZMod 2)) : ML (ML p) = ML p :=
  ml_of_multilinear _ (ml_multilinear p)

theorem eval_ml {V : Type*} (p : MvPolynomial V (ZMod 2)) (x : V → ZMod 2) :
    eval x (ML p) = eval x p := by
  classical
  have hpow (a : ZMod 2) (k : ℕ) : a ^ min k 1 = a ^ k := by
    fin_cases a
    · change (0 : ZMod 2) ^ min k 1 = (0 : ZMod 2) ^ k
      cases k <;> simp
    · change (1 : ZMod 2) ^ min k 1 = (1 : ZMod 2) ^ k
      simp
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [ml_monomial, eval_monomial, eval_monomial]
    congr 1
    simp only [Finsupp.prod, sqfree_support]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [sqfree, Finsupp.mapRange_apply] using hpow (x i) (s i)
  | add p q hp hq => simp only [map_add, hp, hq]

theorem multilinear_ext {V : Type} [Finite V]
    {p q : MvPolynomial V (ZMod 2)}
    (hp : IsMultilinear p) (hq : IsMultilinear q)
    (h : ∀ x : V → ZMod 2, eval x p = eval x q) : p = q := by
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_eq_zero V (ZMod 2) (p - q)
  · intro x; simp only [map_sub, h x, sub_self]
  · have hp' : p ∈ restrictDegree V (ZMod 2) 1 := (mem_restrictDegree V p 1).mpr hp
    have hq' : q ∈ restrictDegree V (ZMod 2) 1 := (mem_restrictDegree V q 1).mpr hq
    simpa only [ZMod.card, Nat.reduceSub] using (restrictDegree V (ZMod 2) 1).sub_mem hp' hq'

theorem ml_mul_left {V : Type} [Finite V] (p q : MvPolynomial V (ZMod 2)) :
    ML (ML p * q) = ML (p * q) := by
  apply multilinear_ext (ml_multilinear _) (ml_multilinear _)
  intro x
  simp only [eval_ml, map_mul]

theorem ml_mul_right {V : Type} [Finite V] (p q : MvPolynomial V (ZMod 2)) :
    ML (p * ML q) = ML (p * q) := by
  rw [mul_comm p (ML q), ml_mul_left, mul_comm]

theorem xMon_eq_monomial {V : Type*} (S : Finset V) :
    xMon S = monomial (Finsupp.indicator S (fun _ _ => 1)) (1 : ZMod 2) := by
  classical
  simpa only [xMon, pow_one] using (prod_X_pow (R := ZMod 2) (fun _ : V => 1) S)

theorem indicator_support {V : Type*} (S : Finset V) :
    (Finsupp.indicator S (fun _ _ => (1 : ℕ))).support = S := by
  classical
  ext i
  simp only [Finsupp.mem_support_iff, Finsupp.indicator_apply]
  split_ifs <;> simp_all

theorem xMon_multilinear {V : Type*} (S : Finset V) : IsMultilinear (xMon S) := by
  classical
  rw [xMon_eq_monomial]
  intro s hs i
  have heq := Finset.mem_singleton.mp (support_monomial_subset hs)
  subst s
  simp only [Finsupp.indicator_apply]
  split_ifs <;> omega

theorem xMon_eval {V : Type*} (S : Finset V) (x : V → ZMod 2) :
    eval x (xMon S) = ∏ i ∈ S, x i := by
  simp only [xMon, map_prod, eval_X]

theorem xMon_totalDegree {V : Type*} (S : Finset V) : (xMon S).totalDegree = S.card := by
  classical
  rw [xMon_eq_monomial, totalDegree_monomial _ (one_ne_zero : (1 : ZMod 2) ≠ 0)]
  simp only [Finsupp.sum, indicator_support]
  have heq : (∑ i ∈ S, (Finsupp.indicator S (fun _ _ => (1 : ℕ))) i) = ∑ _i ∈ S, 1 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finsupp.indicator_apply, hi]
  rw [heq]
  simp

theorem xMon_linearIndependent {V : Type*} :
    LinearIndependent (ZMod 2) (fun S : Finset V => xMon S) := by
  classical
  have hinj : Function.Injective (fun S : Finset V => Finsupp.indicator S (fun _ _ => (1 : ℕ))) := by
    intro S T h
    have := congrArg Finsupp.support h
    simpa only [indicator_support] using this
  have h := (basisMonomials V (ZMod 2)).linearIndependent.comp
    (fun S : Finset V => Finsupp.indicator S (fun _ _ => (1 : ℕ))) hinj
  simpa only [Function.comp_def, coe_basisMonomials, xMon_eq_monomial] using h

end AC02Frege.BooleanAlgebra
end

section
-- Solutions.MajorityFoundation

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra

namespace AC02Frege.MajorityFoundation

open Classical

noncomputable def pointPoly {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) : MvPolynomial V (ZMod 2) :=
  ∏ i : V, if i ∈ S then X i else 1 + X i

theorem pointPoly_indicator {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    pointPoly S = MvPolynomial.indicator (fun i : V => if i ∈ S then (1 : ZMod 2) else 0) := by
  classical
  unfold pointPoly MvPolynomial.indicator
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte, ZMod.card, Nat.reduceSub, pow_one]
  · simp only [map_one, CharTwo.sub_eq_add]
    calc
      X i = X i + (1 + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = 1 + (X i + 1) := by abel
  · simp [CharTwo.sub_eq_add]

theorem pointPoly_multilinear {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    IsMultilinear (pointPoly S) := by
  rw [pointPoly_indicator]
  apply (mem_restrictDegree V _ 1).mp
  simpa only [ZMod.card, Nat.reduceSub] using indicator_mem_restrictDegree
    (fun i : V => if i ∈ S then (1 : ZMod 2) else 0)

theorem pointPoly_eval {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) (x : V → ZMod 2) :
    eval x (pointPoly S) =
      if x = (fun i => if i ∈ S then (1 : ZMod 2) else 0) then 1 else 0 := by
  classical
  rw [pointPoly_indicator]
  split_ifs with h
  · subst x; exact eval_indicator_apply_eq_one _
  · exact eval_indicator_apply_eq_zero _ _ h

theorem multilinear_sum {V ι : Type} (S : Finset ι) (f : ι → MvPolynomial V (ZMod 2))
    (hf : ∀ i ∈ S, IsMultilinear (f i)) : IsMultilinear (∑ i ∈ S, f i) := by
  apply (mem_restrictDegree V _ 1).mp
  exact Submodule.sum_mem _ (fun i hi => (mem_restrictDegree V (f i) 1).mpr (hf i hi))

theorem majOne_multilinear (ℓ : ℕ) : IsMultilinear (majOne ℓ) := by
  unfold majOne
  apply multilinear_sum
  intro S _
  simpa only [pointPoly] using pointPoly_multilinear S

theorem eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

theorem point_of_ones {V : Type} [Fintype V] [DecidableEq V] (x : V → ZMod 2) :
    (fun i => if i ∈ Finset.univ.filter (fun i => x i = 1) then (1 : ZMod 2) else 0) = x := by
  classical
  funext i
  rcases eq_zero_or_one (x i) with hi | hi <;> simp [hi]

theorem ones_of_point {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset.univ.filter (fun i => (if i ∈ S then (1 : ZMod 2) else 0) = 1) = S := by
  classical
  ext i
  simp

theorem majOne_eval (ℓ : ℕ) (x : Fin ℓ → ZMod 2) :
    eval x (majOne ℓ) = if ℓ / 2 < (Finset.univ.filter (fun i => x i = 1)).card
      then 1 else 0 := by
  classical
  unfold majOne
  simp only [map_sum]
  have hev (S : Finset (Fin ℓ)) := pointPoly_eval S x
  simp only [pointPoly] at hev
  simp only [hev]
  have heq (S : Finset (Fin ℓ)) :
      x = (fun i => if i ∈ S then (1 : ZMod 2) else 0) ↔
        S = Finset.univ.filter (fun i => x i = 1) := by
    constructor
    · intro hx; rw [hx, ones_of_point]
    · intro hS; subst S; exact (point_of_ones x).symm
  simp only [heq]
  simp

theorem heavy_monomial_absorbs_majority (ℓ : ℕ) (S : Finset (Fin ℓ))
    (hS : ℓ / 2 < S.card) : ML (xMon S * majOne ℓ) = xMon S := by
  apply multilinear_ext (ml_multilinear _) (xMon_multilinear S)
  intro x
  simp only [eval_ml, map_mul]
  by_cases hx : eval x (xMon S) = 0
  · rw [hx, zero_mul]
  · have hsub : S ⊆ Finset.univ.filter (fun i => x i = 1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hxi : x i ≠ 0 := by
        intro hz
        apply hx
        rw [xMon_eval]
        exact Finset.prod_eq_zero hi hz
      rcases eq_zero_or_one (x i) with hz | ho
      · exact False.elim (hxi hz)
      · exact ho
    have hcard := Finset.card_le_card hsub
    rw [majOne_eval, if_pos (by omega), mul_one]

theorem pointPoly_factor {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) :
    pointPoly S = xMon S * ∏ i ∈ Finset.univ.filter (fun i : V => i ∉ S),
      (1 + X i : MvPolynomial V (ZMod 2)) := by
  simp only [pointPoly, Finset.prod_ite]
  congr 1
  rw [xMon]
  apply Finset.prod_congr
  · ext i; simp
  · intro i _; rfl

theorem support_mul_xMon_degree {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (p : MvPolynomial V (ZMod 2))
    (s : V →₀ ℕ) (hs : s ∈ (xMon S * p).support) : S.card ≤ s.sum (fun _ e => e) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (support_mul (xMon S) p hs)
  have haeq : a = Finsupp.indicator S (fun _ _ => (1 : ℕ)) := by
    rw [xMon_eq_monomial] at ha
    exact Finset.mem_singleton.mp (support_monomial_subset ha)
  subst a
  have hsum : (Finsupp.indicator S (fun _ _ => (1 : ℕ))).sum (fun _ e => e) = S.card := by
    simp only [Finsupp.sum, indicator_support]
    have heq : (∑ i ∈ S, (Finsupp.indicator S (fun _ _ => (1 : ℕ))) i) = ∑ _i ∈ S, 1 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finsupp.indicator_apply, hi]
    rw [heq]; simp
  rw [← hab]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hsum]
  omega

theorem majOne_support_heavy (ℓ : ℕ) (s : Fin ℓ →₀ ℕ)
    (hs : s ∈ (majOne ℓ).support) : ℓ / 2 < s.sum (fun _ e => e) := by
  classical
  unfold majOne at hs
  obtain ⟨S, hS, hsS⟩ := Finset.mem_biUnion.mp (support_sum hs)
  have hheavy := (Finset.mem_filter.mp hS).2
  change s ∈ (pointPoly S).support at hsS
  rw [pointPoly_factor] at hsS
  exact lt_of_lt_of_le hheavy (support_mul_xMon_degree S _ s hsS)

end AC02Frege.MajorityFoundation
end

section
-- Solutions.BooleanBasis

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation

namespace AC02Frege.BooleanBasis

theorem squarefree_eq_indicator {V : Type*} (s : V →₀ ℕ) (hs : ∀ i, s i ≤ 1) :
    s = Finsupp.indicator s.support (fun _ _ => 1) := by
  classical
  ext i
  by_cases hi : i ∈ s.support
  · simp only [Finsupp.indicator_apply, dif_pos hi]
    have hpos := Finsupp.mem_support_iff.mp hi
    exact Nat.le_antisymm (hs i) (by omega)
  · simpa only [Finsupp.indicator_apply, dif_neg hi] using (by simpa only [Finsupp.mem_support_iff, not_not] using hi : s i = 0)

theorem squarefree_monomial {V : Type*} (s : V →₀ ℕ) (c : ZMod 2)
    (hs : ∀ i, s i ≤ 1) : monomial s c = c • xMon s.support := by
  rw [xMon_eq_monomial, smul_monomial, smul_eq_mul, mul_one,
    ← squarefree_eq_indicator s hs]

theorem squarefree_sum {V : Type*} (s : V →₀ ℕ) (hs : ∀ i, s i ≤ 1) :
    s.sum (fun _ e => e) = s.support.card := by
  have heq := squarefree_monomial s (1 : ZMod 2) hs
  have hd := congrArg MvPolynomial.totalDegree heq
  simpa only [totalDegree_monomial _ one_ne_zero, one_smul, xMon_totalDegree] using hd

noncomputable def monomialSpan {V : Type*} (P : Finset V → Prop) :
    Submodule (ZMod 2) (MvPolynomial V (ZMod 2)) :=
  Submodule.span (ZMod 2) {p | ∃ S : Finset V, P S ∧ p = xMon S}

theorem mem_monomialSpan_iff {V : Type*} (P : Finset V → Prop)
    (p : MvPolynomial V (ZMod 2)) : p ∈ monomialSpan P ↔
      IsMultilinear p ∧ ∀ s ∈ p.support, P s.support := by
  classical
  let M := restrictSupport (ZMod 2) {s : V →₀ ℕ | (∀ i, s i ≤ 1) ∧ P s.support}
  have heq : monomialSpan P = M := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro q ⟨S, hS, rfl⟩
      rw [xMon_eq_monomial]
      apply (monomial_mem_restrictSupport (ZMod 2)).mpr
      left
      refine ⟨?_, ?_⟩
      · intro i
        simp only [Finsupp.indicator_apply]
        split_ifs <;> omega
      · simpa only [indicator_support] using hS
    · intro q hq
      have hq' : ∀ s ∈ q.support, (∀ i, s i ≤ 1) ∧ P s.support := hq
      rw [q.as_sum]
      apply Submodule.sum_mem
      intro s hs
      obtain ⟨hml, hP⟩ := hq' s hs
      rw [squarefree_monomial s _ hml]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.support, hP, rfl⟩)
  rw [heq, mem_restrictSupport_iff (ZMod 2)]
  constructor
  · intro hp
    exact ⟨fun s hs i => (hp hs).1 i, fun s hs => (hp hs).2⟩
  · rintro ⟨hml, hP⟩ s hs
    exact ⟨hml s hs, hP s hs⟩

theorem mem_light_iff {V : Type*} (m : ℕ) (p : MvPolynomial V (ZMod 2)) :
    p ∈ monomialSpan (fun S : Finset V => S.card ≤ m) ↔
      IsMultilinear p ∧ p.totalDegree ≤ m := by
  rw [mem_monomialSpan_iff]
  constructor
  · rintro ⟨hp, hP⟩
    refine ⟨hp, Finset.sup_le fun s hs => ?_⟩
    rw [squarefree_sum s (hp s hs)]
    exact hP s hs
  · rintro ⟨hp, hd⟩
    refine ⟨hp, fun s hs => ?_⟩
    rw [← squarefree_sum s (hp s hs)]
    exact (le_totalDegree hs).trans hd

theorem point_interpolation {V : Type} [Fintype V] [DecidableEq V]
    (p : MvPolynomial V (ZMod 2)) (hp : IsMultilinear p) :
    p = ∑ S : Finset V, eval (fun i => if i ∈ S then (1 : ZMod 2) else 0) p • pointPoly S := by
  apply multilinear_ext hp
    (multilinear_sum _ _ (fun S _ =>
      (mem_restrictDegree V _ 1).mp ((restrictDegree V (ZMod 2) 1).smul_mem _
        ((mem_restrictDegree V _ 1).mpr (pointPoly_multilinear S)))))
  intro x
  simp only [map_sum, smul_eval, pointPoly_eval]
  have heq (S : Finset V) :
      x = (fun i => if i ∈ S then (1 : ZMod 2) else 0) ↔
        S = Finset.univ.filter (fun i => x i = 1) := by
    constructor
    · intro h; rw [h, ones_of_point]
    · intro h; subst S; exact (point_of_ones x).symm
  simp only [heq]
  simp
  have hx : (fun i => if x i = 1 then (1 : ZMod 2) else 0) = x := by
    funext i
    rcases eq_zero_or_one (x i) with hi | hi <;> simp [hi]
  rw [hx]

end AC02Frege.BooleanBasis
end

section
-- Solutions.BooleanLocality

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanBasis

namespace SemAC02.BooleanLocality

theorem multilinear_degree_le_card {V : Type} [Fintype V]
    (p : MvPolynomial V (ZMod 2)) (hp : IsMultilinear p) : p.totalDegree ≤ Fintype.card V := by
  classical
  apply Finset.sup_le
  intro s hs
  rw [squarefree_sum s (hp s hs)]
  exact Finset.card_le_univ _

noncomputable def extendAssignment {V : Type} (J : Finset V) (x : J → ZMod 2) : V → Bool := by
  classical
  exact fun i => if hi : i ∈ J then decide (x ⟨i, hi⟩ = 1) else false

theorem represents_local_function {V : Type} [Fintype V] (J : Finset V)
    (f : (V → Bool) → ZMod 2)
    (hf : ∀ z z' : V → Bool, (∀ i ∈ J, z i = z' i) → f z = f z') :
    ∃ r : MvPolynomial V (ZMod 2), r.totalDegree ≤ J.card ∧
      ∀ z : V → Bool, eval (toF2 z) r = f z := by
  classical
  let η : (J → ZMod 2) → ZMod 2 := fun x => f (extendAssignment J x)
  obtain ⟨p, hp⟩ := LinearMap.range_eq_top.mp (MvPolynomial.range_evalᵢ J (ZMod 2)) η
  let p' : restrictDegree J (ZMod 2) (Fintype.card (ZMod 2) - 1) := p
  have hml : IsMultilinear p'.1 := by
    apply (mem_restrictDegree J _ 1).mp
    simpa only [ZMod.card, Nat.reduceSub] using p'.2
  refine ⟨rename Subtype.val p'.1, ?_, ?_⟩
  · apply (totalDegree_rename_le _ _).trans
    simpa only [Fintype.card_coe] using multilinear_degree_le_card p'.1 hml
  · intro z
    rw [eval_rename]
    have he := congrFun hp (fun j : J => toF2 z j.1)
    change eval (fun j : J => toF2 z j.1) p'.1 = f (extendAssignment J (fun j : J => toF2 z j.1)) at he
    change eval (fun j : J => toF2 z j.1) p'.1 = f z
    rw [he]
    apply hf
    intro i hi
    simp only [extendAssignment, dif_pos hi]
    cases h : z i <;> simp [toF2, h]

end SemAC02.BooleanLocality
end

section
-- Solutions.BooleanFlip

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation AC02Frege.BooleanBasis

namespace AC02Frege.BooleanFlip

theorem ml_totalDegree_le {V : Type*} (p : MvPolynomial V (ZMod 2)) :
    (ML p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, ml_monomial]
  apply totalDegree_finsetSum_le
  intro s hs
  apply (totalDegree_monomial_le _ _).trans
  apply le_trans ?_ (le_totalDegree hs)
  simp only [Finsupp.sum, sqfree_support]
  apply Finset.sum_le_sum
  intro i _
  simp only [sqfree, Finsupp.mapRange_apply]
  exact min_le_left _ _

theorem bind_linear_totalDegree_le {V W : Type*} (f : V → MvPolynomial W (ZMod 2))
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial V (ZMod 2)) :
    (bind₁ f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, bind₁_monomial]
  apply totalDegree_finsetSum_le
  intro s hs
  apply le_trans (totalDegree_mul _ _)
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans ?_ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hf i))

noncomputable def flip {V : Type*} (p : MvPolynomial V (ZMod 2)) :
    MvPolynomial V (ZMod 2) := ML (bind₁ (fun i => 1 + X i) p)

theorem flip_multilinear {V : Type*} (p : MvPolynomial V (ZMod 2)) :
    IsMultilinear (flip p) := ml_multilinear _

theorem flip_degree_le {V : Type*} (p : MvPolynomial V (ZMod 2)) :
    (flip p).totalDegree ≤ p.totalDegree := by
  apply (ml_totalDegree_le _).trans
  apply bind_linear_totalDegree_le
  intro i
  exact (totalDegree_add _ _).trans (by simp)

theorem flip_eval {V : Type*} (p : MvPolynomial V (ZMod 2)) (x : V → ZMod 2) :
    eval x (flip p) = eval (fun i => 1 + x i) p := by
  rw [flip, eval_ml]
  simp only [eval, eval₂Hom_bind₁, map_add, map_one, eval₂Hom_X']

theorem flip_involution {V : Type} [Finite V] (p : MvPolynomial V (ZMod 2))
    (hp : IsMultilinear p) : flip (flip p) = p := by
  apply multilinear_ext (flip_multilinear _) hp
  intro x
  simp only [flip_eval, CharTwo.add_cancel_left]

end AC02Frege.BooleanFlip
end

section
-- Solutions.BooleanRestrictions

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation
open AC02Frege.BooleanBasis AC02Frege.BooleanFlip

namespace AC02Frege.BooleanRestrictions

theorem xMon_eval_point {V : Type*} [DecidableEq V] (S T : Finset V) :
    eval (fun i => if i ∈ T then (1 : ZMod 2) else 0) (xMon S) =
      if S ⊆ T then 1 else 0 := by
  classical
  rw [xMon_eval]
  by_cases h : S ⊆ T
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    simp [h hi]
  · rw [if_neg h]
    obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (by simp [hit])

theorem multilinear_exponent_ext {V : Type*} (s t : V →₀ ℕ)
    (hs : ∀ i, s i ≤ 1) (ht : ∀ i, t i ≤ 1) (hst : s.support = t.support) : s = t := by
  rw [squarefree_eq_indicator s hs, squarefree_eq_indicator t ht, hst]

theorem eq_zero_of_support_point_eval_zero {V : Type} [DecidableEq V]
    (p : MvPolynomial V (ZMod 2)) (hp : IsMultilinear p)
    (hv : ∀ s ∈ p.support,
      eval (fun i => if i ∈ s.support then (1 : ZMod 2) else 0) p = 0) : p = 0 := by
  classical
  by_contra hne
  obtain ⟨s, hs, hmin⟩ := p.support.exists_min_image
    (fun t => t.support.card) (support_nonempty.mpr hne)
  have heval : eval (fun i => if i ∈ s.support then (1 : ZMod 2) else 0) p = p.coeff s := by
    have hsum : eval (fun i => if i ∈ s.support then (1 : ZMod 2) else 0) p =
        ∑ t ∈ p.support, p.coeff t * (if t.support ⊆ s.support then (1 : ZMod 2) else 0) := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [squarefree_monomial t _ (hp t ht), smul_eval, xMon_eval_point]
    rw [hsum, Finset.sum_eq_single s]
    · simp
    · intro t ht hts
      have hnot : ¬ t.support ⊆ s.support := by
        intro hsub
        have heq : t.support = s.support := Finset.eq_of_subset_of_card_le hsub (hmin t ht)
        exact hts (multilinear_exponent_ext t s (hp t ht) (hp s hs) heq)
      rw [if_neg hnot, mul_zero]
    · intro hnot
      exact False.elim (hnot hs)
  have hz := hv s hs
  rw [heval] at hz
  exact (mem_support_iff.mp hs) hz

theorem eval_injective_on_monomialSpan {V : Type} [DecidableEq V]
    (P : Finset V → Prop) (p : MvPolynomial V (ZMod 2))
    (hp : p ∈ monomialSpan P)
    (hv : ∀ S : Finset V, P S →
      eval (fun i => if i ∈ S then (1 : ZMod 2) else 0) p = 0) : p = 0 := by
  obtain ⟨hml, hP⟩ := (mem_monomialSpan_iff P p).mp hp
  exact eq_zero_of_support_point_eval_zero p hml (fun s hs => hv s.support (hP s hs))

theorem ml_vars_subset {V : Type} (p : MvPolynomial V (ZMod 2)) :
    (ML p).vars ⊆ p.vars := by
  classical
  intro i hi
  obtain ⟨s, hs, his⟩ := (mem_vars_iff_mem_support i).mp hi
  have hexp : ML p = ∑ t ∈ p.support, monomial (sqfree t) (p.coeff t) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, ml_monomial]
  rw [hexp] at hs
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp (support_sum hs)
  have heq := Finset.mem_singleton.mp (support_monomial_subset hst)
  subst s
  rw [sqfree_support] at his
  exact (mem_vars_iff_mem_support i).mpr ⟨t, ht, his⟩

theorem flip_vars_subset {V : Type} (p : MvPolynomial V (ZMod 2)) :
    (BooleanFlip.flip p).vars ⊆ p.vars := by
  classical
  intro i hi
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp
    (vars_bind₁ (fun j => 1 + X j) p (ml_vars_subset _ hi))
  have hsub : (1 + X j : MvPolynomial V (ZMod 2)).vars ⊆ {j} := by
    simpa using vars_add_subset (1 : MvPolynomial V (ZMod 2)) (X j)
  have heq := Finset.mem_singleton.mp (hsub hij)
  simpa only [heq] using hj

noncomputable def complementMap {V : Type} :
    MvPolynomial V (ZMod 2) →ₗ[ZMod 2] MvPolynomial V (ZMod 2) where
  toFun := BooleanFlip.flip
  map_add' p q := by simp only [BooleanFlip.flip, map_add]
  map_smul' c p := by simp only [BooleanFlip.flip, map_smul, RingHom.id_apply]

theorem flip_mem_monomialSpan {V : Type} (P : Finset V → Prop)
    (hP : ∀ S T, T ⊆ S → P S → P T)
    (p : MvPolynomial V (ZMod 2)) (hp : p ∈ monomialSpan P) :
    BooleanFlip.flip p ∈ monomialSpan P := by
  classical
  have hle : monomialSpan P ≤ (monomialSpan P).comap complementMap := by
    apply Submodule.span_le.mpr
    rintro q ⟨S, hS, rfl⟩
    apply (mem_monomialSpan_iff P _).mpr
    refine ⟨flip_multilinear _, ?_⟩
    intro s hs
    have hsub : s.support ⊆ S := by
      apply (support_subset_vars_of_mem_support hs).trans
      apply (flip_vars_subset _).trans
      rw [xMon_eq_monomial, vars_monomial one_ne_zero, indicator_support]
    exact hP S s.support hsub hS
  exact hle hp

theorem monomialSpan_span_range {V : Type} (P : Finset V → Prop) :
    monomialSpan P = Submodule.span (ZMod 2)
      (Set.range (fun S : {S : Finset V // P S} => xMon S.1)) := by
  apply congrArg (Submodule.span (ZMod 2))
  ext p
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨⟨S, hS⟩, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S.1, S.2, rfl⟩

end AC02Frege.BooleanRestrictions
end

section
-- Solutions.CommonBasis

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation
open AC02Frege.BooleanBasis AC02Frege.BooleanFlip AC02Frege.BooleanRestrictions

namespace SemAC02.CommonBasis

def ones {m : ℕ} (X : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => X i = true)

theorem indicator_ones {m : ℕ} (X : Fin m → Bool) : indicatorVec (ones X) = X := by
  funext i
  cases h : X i <;> simp [indicatorVec, ones, h]

theorem ones_indicator {m : ℕ} (S : Finset (Fin m)) : ones (indicatorVec S) = S := by
  ext i
  simp [indicatorVec, ones]

theorem toF2_indicator {m : ℕ} (S : Finset (Fin m)) :
    toF2 (indicatorVec S) = fun i => if i ∈ S then (1 : ZMod 2) else 0 := by
  funext i
  simp [toF2, indicatorVec]

theorem flip_eval_bool {m : ℕ} (p : MvPolynomial (Fin m) (ZMod 2)) (X : Fin m → Bool) :
    eval (toF2 X) (BooleanFlip.flip p) = eval (toF2 (fun i => !X i)) p := by
  rw [flip_eval]
  have heq : (fun i => 1 + toF2 X i) = toF2 (fun i => !X i) := by
    funext i
    cases h : X i <;> simp [toF2, h, CharTwo.add_self_eq_zero]
  rw [heq]

noncomputable def supportEquiv (m : ℕ) (g : (Fin m → Bool) → Bool) :
    {S : Finset (Fin m) // g (indicatorVec S) = true} ≃
      {X : Fin m → Bool // g X = true} where
  toFun S := ⟨indicatorVec S.1, S.2⟩
  invFun X := ⟨ones X.1, by simpa only [indicator_ones] using X.2⟩
  left_inv S := Subtype.ext (ones_indicator S.1)
  right_inv X := Subtype.ext (indicator_ones X.1)

def complementEquiv (m : ℕ) (g : (Fin m → Bool) → Bool) :
    {X : Fin m → Bool // g X = true} ≃
      {X : Fin m → Bool // g (fun i => !X i) = true} where
  toFun X := ⟨fun i => !X.1 i, by simpa only [Bool.not_not] using X.2⟩
  invFun X := ⟨fun i => !X.1 i, X.2⟩
  left_inv X := Subtype.ext (by funext i; simp)
  right_inv X := Subtype.ext (by funext i; simp)

noncomputable def restriction {m : ℕ} (Ω : Set (Fin m → Bool)) :
    MvPolynomial (Fin m) (ZMod 2) →ₗ[ZMod 2] (Ω → ZMod 2) where
  toFun p X := eval (toF2 X.1) p
  map_add' p q := by ext X; simp
  map_smul' c p := by ext X; simp

theorem downclosed {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g) :
    ∀ S T : Finset (Fin m), T ⊆ S → g (indicatorVec S) = true →
      g (indicatorVec T) = true := by
  intro S T hTS hS
  have hle : indicatorVec T ≤ indicatorVec S := by
    intro i
    by_cases hi : i ∈ T
    · simp [indicatorVec, hi, hTS hi]
    · simp [indicatorVec, hi]
  have h := hg hle
  rw [hS] at h
  exact Bool.eq_true_of_true_le h

theorem restriction_zero (m : ℕ) (g : (Fin m → Bool) → Bool)
    (p : MvPolynomial (Fin m) (ZMod 2))
    (hp : p ∈ monomialSpan (fun S : Finset (Fin m) => g (indicatorVec S) = true))
    (hv : restriction {X : Fin m → Bool | g X = true} p = 0) : p = 0 := by
  apply eval_injective_on_monomialSpan _ p hp
  intro S hS
  have h := congrFun hv ⟨indicatorVec S, hS⟩
  change eval (toF2 (indicatorVec S)) p = 0 at h
  simpa only [toF2_indicator] using h

theorem restriction_complement_zero (m : ℕ) (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (p : MvPolynomial (Fin m) (ZMod 2))
    (hp : p ∈ monomialSpan (fun S : Finset (Fin m) => g (indicatorVec S) = true))
    (hv : restriction {X : Fin m → Bool | g (fun i => !X i) = true} p = 0) : p = 0 := by
  have hf : BooleanFlip.flip p ∈ monomialSpan (fun S : Finset (Fin m) => g (indicatorVec S) = true) :=
    flip_mem_monomialSpan _ (downclosed g hg) p hp
  have hvan : restriction {X : Fin m → Bool | g X = true} (BooleanFlip.flip p) = 0 := by
    funext X
    change eval (toF2 X.1) (BooleanFlip.flip p) = 0
    rw [flip_eval_bool]
    have h := congrFun hv ⟨fun i => !X.1 i, by simpa only [Set.mem_ofPred_eq, Bool.not_not] using X.2⟩
    exact h
  have hz := restriction_zero m g _ hf hvan
  have hml := ((mem_monomialSpan_iff _ _).mp hp).1
  calc
    p = BooleanFlip.flip (BooleanFlip.flip p) := (flip_involution p hml).symm
    _ = BooleanFlip.flip 0 := congrArg (BooleanFlip.flip (V := Fin m)) hz
    _ = 0 := by simp [BooleanFlip.flip]

theorem restriction_independent (m : ℕ) (P : Finset (Fin m) → Prop) (Ω : Set (Fin m → Bool))
    (hinj : ∀ p : MvPolynomial (Fin m) (ZMod 2), p ∈ monomialSpan P → restriction Ω p = 0 → p = 0) :
    LinearIndependent (ZMod 2) (fun S : {S : Finset (Fin m) // P S} => restriction Ω (xMon S.1)) := by
  apply (xMon_linearIndependent.comp Subtype.val Subtype.val_injective).map_injOn
  intro v hv w hw heq
  have hv' : v ∈ monomialSpan P := by rwa [monomialSpan_span_range]
  have hw' : w ∈ monomialSpan P := by rwa [monomialSpan_span_range]
  apply sub_eq_zero.mp
  apply hinj (v - w) (Submodule.sub_mem _ hv' hw')
  rw [map_sub, heq, sub_self]

end SemAC02.CommonBasis
end

section
-- Theorems.Thm_SemAC02_lemma_8_5_common_basis


open MvPolynomial AC02Frege SemAC02 SemAC02.CommonBasis


/-- **Lemma 8.5 (Common monomial basis)** (Alekseev–Gryaznov–Itsykson–Pitassi–Robere–Tzameret, *Hard Instances for Strong Semantic Proof
Systems*, manuscript (STOC 2027 submission), Lemma 8.5, p.64): with
`L = {S ⊆ [m] : g₀(1_S) = 1}`, `Ω₀ = {X : g₀(X) = 1}` and `Ω₁ = {X : g₁(X) = 1}`,
`g₁(X) = g₀(X̄)`, the monomials `x_S = ∏_{j∈S} x_j`, `S ∈ L`, give a basis of both `𝔽₂^{Ω₀}`
and `𝔽₂^{Ω₁}`.

**Formalization Note** Stated for every antitone Boolean function `g₀` on `{0,1}^m` (the
paper's `g₀ = g` from §8.1 is one). "Basis" is linear independence of the restrictions of the
`x_S` to `Ω_b` together with spanning all functions `Ω_b → 𝔽₂`. -/
theorem SemAC02.lemma_8_5_common_basis {m : ℕ} (g₀ : (Fin m → Bool) → Bool) (hg₀ : Antitone g₀) :
    (LinearIndependent (ZMod 2)
        (fun S : {S : Finset (Fin m) // g₀ (indicatorVec S) = true} =>
          fun X : {X : Fin m → Bool // g₀ X = true} =>
            MvPolynomial.eval (toF2 X.1) (AC02Frege.xMon S.1)) ∧
      Submodule.span (ZMod 2) (Set.range
        (fun S : {S : Finset (Fin m) // g₀ (indicatorVec S) = true} =>
          fun X : {X : Fin m → Bool // g₀ X = true} =>
            MvPolynomial.eval (toF2 X.1) (AC02Frege.xMon S.1))) = ⊤) ∧
    (LinearIndependent (ZMod 2)
        (fun S : {S : Finset (Fin m) // g₀ (indicatorVec S) = true} =>
          fun X : {X : Fin m → Bool // g₀ (fun j => !X j) = true} =>
            MvPolynomial.eval (toF2 X.1) (AC02Frege.xMon S.1)) ∧
      Submodule.span (ZMod 2) (Set.range
        (fun S : {S : Finset (Fin m) // g₀ (indicatorVec S) = true} =>
          fun X : {X : Fin m → Bool // g₀ (fun j => !X j) = true} =>
            MvPolynomial.eval (toF2 X.1) (AC02Frege.xMon S.1))) = ⊤) := by
  classical
  let P : Finset (Fin m) → Prop := fun S => g₀ (indicatorVec S) = true
  let Ω₀ : Set (Fin m → Bool) := {X | g₀ X = true}
  let Ω₁ : Set (Fin m → Bool) := {X | g₀ (fun i => !X i) = true}
  have hli0 : LinearIndependent (ZMod 2)
      (fun S : {S : Finset (Fin m) // P S} => restriction Ω₀ (xMon S.1)) :=
    restriction_independent m P Ω₀ (restriction_zero m g₀)
  have hli1 : LinearIndependent (ZMod 2)
      (fun S : {S : Finset (Fin m) // P S} => restriction Ω₁ (xMon S.1)) :=
    restriction_independent m P Ω₁ (restriction_complement_zero m g₀ hg₀)
  have hspan0 := hli0.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr (supportEquiv m g₀))
  have hspan1 := hli1.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr ((supportEquiv m g₀).trans (complementEquiv m g₀)))
  exact ⟨⟨hli0, hspan0⟩, ⟨hli1, hspan1⟩⟩

end

section
-- Solutions.ProductFunctionBasis

open Module
open scoped TensorProduct

namespace ProofComplexity

open PiTensorProduct

noncomputable def functionTensorEquiv
    {R ι : Type*} [CommSemiring R] [Fintype ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] :
    (⨂[R] i, (X i → R)) ≃ₗ[R] (((i : ι) → X i) → R) := by
  classical
  exact (PiTensorProduct.congr (fun i => (Finsupp.linearEquivFunOnFinite R R (X i)).symm)) ≪≫ₗ
    (PiTensorProduct.ofFinsuppEquiv' (R := R) (κ := X)) ≪≫ₗ
    Finsupp.linearEquivFunOnFinite R R ((i : ι) → X i)

@[simp] theorem functionTensorEquiv_tprod
    {R ι : Type*} [CommSemiring R] [Fintype ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] (f : (i : ι) → X i → R) (x : (i : ι) → X i) :
    functionTensorEquiv X (⨂ₜ[R] i, f i) x = ∏ i, f i (x i) := by
  classical
  simp [functionTensorEquiv]

noncomputable def productFunctionBasis
    {R ι : Type*} [CommSemiring R] [Fintype ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {κ : ι → Type*}
    (b : (i : ι) → Basis (κ i) R (X i → R)) :
    Basis ((i : ι) → κ i) R (((i : ι) → X i) → R) :=
  (Basis.piTensorProduct b).map (functionTensorEquiv X)

@[simp] theorem productFunctionBasis_apply
    {R ι : Type*} [CommSemiring R] [Fintype ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {κ : ι → Type*}
    (b : (i : ι) → Basis (κ i) R (X i → R)) (k : (i : ι) → κ i) (x : (i : ι) → X i) :
    productFunctionBasis b k x = ∏ i, b i (k i) (x i) := by
  classical
  simp [productFunctionBasis]

theorem productFunctionBasis_repr
    {R ι : Type*} [CommSemiring R] [Fintype ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {κ : ι → Type*}
    (b : (i : ι) → Basis (κ i) R (X i → R)) (f : (i : ι) → X i → R)
    (k : (i : ι) → κ i) :
    (productFunctionBasis b).repr (fun x => ∏ i, f i (x i)) k =
      ∏ i, (b i).repr (f i) (k i) := by
  classical
  have hfun : (fun x => ∏ i, f i (x i)) = functionTensorEquiv X (⨂ₜ[R] i, f i) := by
    funext x
    exact (functionTensorEquiv_tprod X f x).symm
  rw [hfun]
  change (Basis.piTensorProduct b).repr
    ((functionTensorEquiv X).symm (functionTensorEquiv X (⨂ₜ[R] i, f i))) k = _
  rw [LinearEquiv.symm_apply_apply]
  exact Basis.piTensorProduct_repr_tprod_apply b f k

end ProofComplexity
end

section
-- Solutions.SemanticFibreBasis

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra

namespace SemAC02.FibreBasis

abbrev BlockIndex {m : ℕ} (g : (Fin m → Bool) → Bool) :=
  {S : Finset (Fin m) // g (indicatorVec S) = true}

abbrev BlockFibre {m : ℕ} (g : (Fin m → Bool) → Bool) (b : Bool) :=
  {X : Fin m → Bool // if b then g (fun j => !X j) = true else g X = true}

noncomputable def blockBasis {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g) (b : Bool) :
    Basis (BlockIndex g) (ZMod 2) (BlockFibre g b → ZMod 2) := by
  have h := lemma_8_5_common_basis g hg
  cases b with
  | false => exact Basis.mk h.1.1 h.1.2.ge
  | true => exact Basis.mk h.2.1 h.2.2.ge

@[simp] theorem blockBasis_apply {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (b : Bool) (S : BlockIndex g) (X : BlockFibre g b) :
    blockBasis g hg b S X = eval (toF2 X.1) (xMon S.1) := by
  cases b <;> simp [blockBasis, Basis.mk_apply]

abbrev GlobalIndex {m : ℕ} (g : (Fin m → Bool) → Bool) (n : ℕ) :=
  {A : Finset (Fin n × Fin m) // IsLnSupport g A}

def assemble {n m : ℕ} {g : (Fin m → Bool) → Bool} (S : Fin n → BlockIndex g) :
    Finset (Fin n × Fin m) := Finset.univ.filter (fun v => v.2 ∈ (S v.1).1)

@[simp] theorem section_assemble {n m : ℕ} {g : (Fin m → Bool) → Bool}
    (S : Fin n → BlockIndex g) (i : Fin n) : blockSection (assemble S) i = (S i).1 := by
  ext j
  simp [blockSection, assemble]

def sections {n m : ℕ} {g : (Fin m → Bool) → Bool} (A : GlobalIndex g n) (i : Fin n) :
    BlockIndex g := ⟨blockSection A.1 i, A.2 i⟩

@[simp] theorem assemble_sections {n m : ℕ} {g : (Fin m → Bool) → Bool}
    (A : GlobalIndex g n) : assemble (sections A) = A.1 := by
  ext v
  simp [assemble, sections, blockSection]

def indexEquiv (n : ℕ) {m : ℕ} (g : (Fin m → Bool) → Bool) :
    (Fin n → BlockIndex g) ≃ GlobalIndex g n where
  toFun S := ⟨assemble S, by
    intro i
    rw [section_assemble]
    exact (S i).2⟩
  invFun A := sections A
  left_inv S := by funext i; apply Subtype.ext; exact section_assemble S i
  right_inv A := Subtype.ext (assemble_sections A)

abbrev Fibre {n m : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin n → Bool) :=
  {X : Fin n × Fin m → Bool // InFiber g z X}

def curryEquiv {n m : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin n → Bool) :
    Fibre g z ≃ ((i : Fin n) → BlockFibre g (z i)) where
  toFun X i := ⟨fun j => X.1 (i, j), X.2 i⟩
  invFun X := ⟨fun v => (X v.1).1 v.2, fun i => (X i).2⟩
  left_inv X := Subtype.ext (by funext v; rfl)
  right_inv X := by funext i; apply Subtype.ext; rfl

noncomputable def fibreBasis {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (z : Fin n → Bool) : Basis (GlobalIndex g n) (ZMod 2) (Fibre g z → ZMod 2) :=
  ((ProofComplexity.productFunctionBasis (fun i : Fin n => blockBasis g hg (z i))).reindex
    (indexEquiv n g)).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (curryEquiv g z))

theorem xMon_eval_blocks {n m : ℕ} (A : Finset (Fin n × Fin m))
    (X : Fin n × Fin m → Bool) : eval (toF2 X) (xMon A) =
      ∏ i : Fin n, eval (toF2 (fun j => X (i, j))) (xMon (blockSection A i)) := by
  classical
  simp only [xMon_eval, blockSection, Finset.prod_filter, toF2]
  rw [← Finset.prod_product']
  simp only [Finset.univ_product_univ]
  rw [← Finset.prod_filter]
  simp

@[simp] theorem fibreBasis_apply {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (z : Fin n → Bool) (A : GlobalIndex g n) (X : Fibre g z) :
    fibreBasis g hg z A X = eval (toF2 X.1) (xMon A.1) := by
  classical
  rw [fibreBasis, Basis.map_apply, Basis.reindex_apply]
  change ProofComplexity.productFunctionBasis (fun i : Fin n => blockBasis g hg (z i))
    (sections A) (curryEquiv g z X) = _
  rw [ProofComplexity.productFunctionBasis_apply, xMon_eval_blocks]
  apply Finset.prod_congr rfl
  intro i _
  rw [blockBasis_apply]
  rfl

end SemAC02.FibreBasis
end

section
-- Solutions.SemanticFibreCoordinates

open Module MvPolynomial AC02Frege
open SemAC02 SemAC02.FibreBasis

namespace SemAC02.FibreCoordinates

noncomputable def coordinates {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) (S : GlobalIndex g n) (z : Fin n → Bool) : ZMod 2 :=
  (fibreBasis g hg z).equivFun (fun X => eval (toF2 X.1) p) S

theorem coordinates_expansion {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) (z : Fin n → Bool) (X : Fibre g z) :
    eval (toF2 X.1) p = ∑ S : GlobalIndex g n, coordinates g hg p S z *
      eval (toF2 X.1) (xMon S.1) := by
  classical
  have h := congrFun ((fibreBasis g hg z).equivFun.symm_apply_apply (fun X => eval (toF2 X.1) p)) X
  rw [Basis.equivFun_symm_apply] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fibreBasis_apply, coordinates] using h.symm

theorem coordinates_unique {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (p : MvPolynomial (Fin n × Fin m) (ZMod 2))
    (c : GlobalIndex g n → (Fin n → Bool) → ZMod 2)
    (hc : ∀ (z : Fin n → Bool) (X : Fin n × Fin m → Bool), InFiber g z X →
      eval (toF2 X) p = ∑ S, c S z * eval (toF2 X) (xMon S.1)) :
    ∀ S z, c S z = coordinates g hg p S z := by
  classical
  intro S z
  have he : (fun X : Fibre g z => eval (toF2 X.1) p) =
      (fibreBasis g hg z).equivFun.symm (fun S => c S z) := by
    rw [Basis.equivFun_symm_apply]
    funext X
    rw [hc z X.1 X.2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fibreBasis_apply]
  have h := congrArg (fibreBasis g hg z).equivFun he
  rw [LinearEquiv.apply_symm_apply] at h
  exact (congrFun h S).symm

theorem coordinates_add {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (p q : MvPolynomial (Fin n × Fin m) (ZMod 2)) (S : GlobalIndex g n) (z : Fin n → Bool) :
    coordinates g hg (p + q) S z = coordinates g hg p S z + coordinates g hg q S z := by
  have he : (fun X : Fibre g z => eval (toF2 X.1) (p + q)) =
      (fun X => eval (toF2 X.1) p) + (fun X => eval (toF2 X.1) q) := by
    funext X
    exact map_add _ _ _
  unfold coordinates
  rw [he, map_add]
  rfl

theorem coordinates_smul {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (a : ZMod 2) (p : MvPolynomial (Fin n × Fin m) (ZMod 2))
    (S : GlobalIndex g n) (z : Fin n → Bool) :
    coordinates g hg (a • p) S z = a * coordinates g hg p S z := by
  have he : (fun X : Fibre g z => eval (toF2 X.1) (a • p)) =
      a • (fun X => eval (toF2 X.1) p) := by
    funext X
    simp only [smul_eval, Pi.smul_apply, smul_eq_mul]
  unfold coordinates
  rw [he, map_smul]
  rfl

end SemAC02.FibreCoordinates
end

section
-- Solutions.SemanticProductCoordinates

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra
open SemAC02 SemAC02.FibreBasis SemAC02.FibreCoordinates

namespace SemAC02.ProductCoordinates

noncomputable def blockCoefficient {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : BlockIndex g) (U : Finset (Fin m)) (b : Bool) : ZMod 2 :=
  (blockBasis g hg b).repr (fun X => eval (toF2 X.1) (xMon T.1 * xMon U)) S

theorem blockCoefficient_empty {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : BlockIndex g) (b : Bool) :
    blockCoefficient g hg S T ∅ b = if S = T then 1 else 0 := by
  classical
  have he : (fun X : BlockFibre g b => eval (toF2 X.1) (xMon T.1 * xMon ∅)) =
      blockBasis g hg b T := by
    funext X
    simp only [xMon, Finset.prod_empty, mul_one, blockBasis_apply]
  unfold blockCoefficient
  rw [he, Basis.repr_self]
  by_cases hST : S = T
  · subst S
    rw [Finsupp.single_eq_same, if_pos rfl]
  · rw [Finsupp.single_eq_of_ne hST, if_neg hST]

theorem coordinates_product {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (U : Finset (Fin n × Fin m)) (z : Fin n → Bool) :
    coordinates g hg (xMon T.1 * xMon U) S z =
      ∏ i : Fin n, blockCoefficient g hg (sections S i) (sections T i) (blockSection U i) (z i) := by
  have he : (fun X : Fibre g z => eval (toF2 X.1) (xMon T.1 * xMon U)) =
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (curryEquiv g z))
        (fun X : (i : Fin n) → BlockFibre g (z i) =>
          ∏ i : Fin n, eval (toF2 (X i).1) (xMon (blockSection T.1 i) * xMon (blockSection U i))) := by
    funext X
    change eval (toF2 X.1) (xMon T.1 * xMon U) =
      ∏ i : Fin n, eval (toF2 (fun j => X.1 (i, j)))
        (xMon (blockSection T.1 i) * xMon (blockSection U i))
    simp only [map_mul, xMon_eval_blocks, Finset.prod_mul_distrib]
  unfold coordinates
  rw [he]
  change (ProofComplexity.productFunctionBasis (fun i : Fin n => blockBasis g hg (z i))).repr
    ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (curryEquiv g z)).symm
      ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (curryEquiv g z)) _)) ((indexEquiv n g).symm S) = _
  rw [LinearEquiv.symm_apply_apply]
  exact ProofComplexity.productFunctionBasis_repr (fun i : Fin n => blockBasis g hg (z i))
    (fun i X => eval (toF2 X.1) (xMon (blockSection T.1 i) * xMon (blockSection U i))) (sections S)

theorem blockSection_empty {n m : ℕ} (U : Finset (Fin n × Fin m)) (i : Fin n)
    (hi : i ∉ U.image Prod.fst) : blockSection U i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  apply hi
  have hij : (i, j) ∈ U := (Finset.mem_filter.mp hj).2
  exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩

theorem coordinates_product_local {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (U : Finset (Fin n × Fin m))
    (z z' : Fin n → Bool) (hz : ∀ i ∈ U.image Prod.fst, z i = z' i) :
    coordinates g hg (xMon T.1 * xMon U) S z = coordinates g hg (xMon T.1 * xMon U) S z' := by
  classical
  rw [coordinates_product, coordinates_product]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ U.image Prod.fst
  · rw [hz i hi]
  · rw [blockSection_empty U i hi, blockCoefficient_empty, blockCoefficient_empty]

end SemAC02.ProductCoordinates
end

section
-- Solutions.SemanticCoordinateSpaces

open Module MvPolynomial AC02Frege
open SemAC02 SemAC02.FibreBasis SemAC02.FibreCoordinates

namespace SemAC02.CoordinateSpaces

noncomputable def booleanEvaluation (n : ℕ) :
    MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] ((Fin n → Bool) → ZMod 2) where
  toFun p z := eval (toF2 z) p
  map_add' p q := by funext z; exact map_add _ _ _
  map_smul' a p := by funext z; simp only [smul_eval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

noncomputable def degreeSpace (n D : ℕ) :
    Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2) :=
  (restrictTotalDegree (Fin n) (ZMod 2) D).map (booleanEvaluation n)

theorem mem_degreeSpace {n D : ℕ} (u : (Fin n → Bool) → ZMod 2) :
    u ∈ degreeSpace n D ↔ ∃ r : MvPolynomial (Fin n) (ZMod 2), r.totalDegree ≤ D ∧
      ∀ z : Fin n → Bool, eval (toF2 z) r = u z := by
  constructor
  · rintro ⟨r, hr, heq⟩
    exact ⟨r, (mem_restrictTotalDegree (Fin n) D r).mp hr, fun z => congrFun heq z⟩
  · rintro ⟨r, hr, heq⟩
    exact ⟨r, (mem_restrictTotalDegree (Fin n) D r).mpr hr, funext heq⟩

def localSpace {n : ℕ} (J : Finset (Fin n)) :
    Submodule (ZMod 2) ((Fin n → Bool) → ZMod 2) where
  carrier := {u | ∀ z z', (∀ i ∈ J, z i = z' i) → u z = u z'}
  zero_mem' := by intro z z' hz; rfl
  add_mem' := by intro f h hf hh z z' hz; exact congrArg₂ (· + ·) (hf z z' hz) (hh z z' hz)
  smul_mem' := by intro a f hf z z' hz; exact congrArg (fun x => a • x) (hf z z' hz)

theorem localSpace_mono {n : ℕ} {I J : Finset (Fin n)} (hIJ : I ⊆ J) :
    localSpace I ≤ localSpace J := by
  intro f hf z z' hz
  exact hf z z' (fun i hi => hz i (hIJ hi))

noncomputable def coordinateMap {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S : GlobalIndex g n) :
    MvPolynomial (Fin n × Fin m) (ZMod 2) →ₗ[ZMod 2] ((Fin n → Bool) → ZMod 2) where
  toFun p := coordinates g hg p S
  map_add' p q := by funext z; exact coordinates_add g hg p q S z
  map_smul' a p := by
    funext z
    simpa only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] using coordinates_smul g hg a p S z

end SemAC02.CoordinateSpaces
end

section
-- Solutions.BooleanFunctionPolynomials

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip

namespace SemAC02.BooleanFunctionPolynomials

theorem toF2_surjective {V : Type} (x : V → ZMod 2) : ∃ X : V → Bool, toF2 X = x := by
  refine ⟨fun v => decide (x v = 1), ?_⟩
  funext v
  have h : x v = 0 ∨ x v = 1 := by
    have h01 := AC02Frege.MajorityFoundation.eq_zero_or_one (x v)
    exact h01
  rcases h with h | h <;> simp [toF2, h]

theorem multilinear_ext_bool {V : Type} [Finite V] {p q : MvPolynomial V (ZMod 2)}
    (hp : IsMultilinear p) (hq : IsMultilinear q)
    (he : ∀ X : V → Bool, eval (toF2 X) p = eval (toF2 X) q) : p = q := by
  apply multilinear_ext hp hq
  intro x
  obtain ⟨X, rfl⟩ := toF2_surjective x
  exact he X

theorem exists_polynomial (n : ℕ) (u : (Fin n → Bool) → ZMod 2) :
    ∃ r : MvPolynomial (Fin n) (ZMod 2),
      ∀ z : Fin n → Bool, eval (toF2 z) r = u z := by
  classical
  obtain ⟨r, _, hr⟩ := BooleanLocality.represents_local_function Finset.univ u
    (fun z z' h => congrArg u (funext (fun i => h i (Finset.mem_univ i))))
  exact ⟨r, hr⟩

noncomputable def polynomial {n : ℕ} (u : (Fin n → Bool) → ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) := ML (Classical.choose (exists_polynomial n u))

theorem polynomial_multilinear {n : ℕ} (u : (Fin n → Bool) → ZMod 2) :
    IsMultilinear (polynomial u) := ml_multilinear _

@[simp] theorem eval_polynomial {n : ℕ} (u : (Fin n → Bool) → ZMod 2) (z : Fin n → Bool) :
    eval (toF2 z) (polynomial u) = u z := by
  rw [polynomial, eval_ml]
  exact Classical.choose_spec (exists_polynomial n u) z

theorem polynomial_eq {n : ℕ} (u : (Fin n → Bool) → ZMod 2)
    (r : MvPolynomial (Fin n) (ZMod 2))
    (hr : ∀ z : Fin n → Bool, eval (toF2 z) r = u z) : polynomial u = ML r := by
  apply multilinear_ext_bool
    (polynomial_multilinear u) (ml_multilinear r)
  intro z
  rw [eval_polynomial, eval_ml, hr]

noncomputable def polynomialMap (n : ℕ) :
    ((Fin n → Bool) → ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) where
  toFun := polynomial
  map_add' u v := by
    refine multilinear_ext_bool (polynomial_multilinear _) ?_ ?_
    · exact (mem_restrictDegree (Fin n) _ 1).mp
        (Submodule.add_mem _ ((mem_restrictDegree (Fin n) _ 1).mpr (polynomial_multilinear u))
          ((mem_restrictDegree (Fin n) _ 1).mpr (polynomial_multilinear v)))
    · intro z
      simp only [eval_polynomial, map_add, Pi.add_apply]
  map_smul' a u := by
    refine multilinear_ext_bool (polynomial_multilinear _) ?_ ?_
    · exact (mem_restrictDegree (Fin n) _ 1).mp
        (Submodule.smul_mem _ a ((mem_restrictDegree (Fin n) _ 1).mpr (polynomial_multilinear u)))
    · intro z
      simp only [eval_polynomial, smul_eval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem polynomial_degree {n D : ℕ} (u : (Fin n → Bool) → ZMod 2)
    (hu : u ∈ SemAC02.CoordinateSpaces.degreeSpace n D) : (polynomial u).totalDegree ≤ D := by
  obtain ⟨r, hr, he⟩ := SemAC02.CoordinateSpaces.mem_degreeSpace u |>.mp hu
  rw [polynomial_eq u r he]
  exact (ml_totalDegree_le r).trans hr

end SemAC02.BooleanFunctionPolynomials
end

section
-- Solutions.PCOperations

open MvPolynomial

namespace AC02Frege.Support

theorem derivation_append {σ K : Type*} [Field K]
    (red : MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
    (P : Set (MvPolynomial σ K))
    {π ρ : List (MvPolynomial σ K)}
    (hπ : PCNonBool.IsDerivation red P π)
    (hρ : PCNonBool.IsDerivation red P ρ) :
    PCNonBool.IsDerivation red P (π ++ ρ) := by
  intro k hk
  by_cases h : k < π.length
  · rcases hπ k h with ha | hc | hm
    · left
      simpa only [List.getElem_append_left h] using ha
    · right; left
      obtain ⟨i, j, hi, hj, a, b, hab⟩ := hc
      refine ⟨i, j, hi, hj, a, b, ?_⟩
      simpa only [List.getElem_append_left h,
        List.getElem_append_left (hi.trans h),
        List.getElem_append_left (hj.trans h)] using hab
    · right; right
      obtain ⟨i, hi, v, hiv⟩ := hm
      refine ⟨i, hi, v, ?_⟩
      simpa only [List.getElem_append_left h,
        List.getElem_append_left (hi.trans h)] using hiv
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hk' : k < ρ.length := by simp only [List.length_append] at hk; omega
    have hget (t : ℕ) (ht : t < ρ.length) :
        (π ++ ρ)[π.length + t]'(by simp only [List.length_append]; omega) = ρ[t] := by
      rw [List.getElem_append_right (Nat.le_add_right π.length t)]
      simp only [Nat.add_sub_cancel_left]
    rcases hρ k hk' with ha | hc | hm
    · left
      obtain ⟨a, ha, c, hac⟩ := ha
      exact ⟨a, ha, c, (hget k hk').trans hac⟩
    · right; left
      obtain ⟨i, j, hi, hj, a, b, hab⟩ := hc
      refine ⟨π.length + i, π.length + j, by omega, by omega, a, b, ?_⟩
      rw [hget k hk', hget i (hi.trans hk'), hget j (hj.trans hk')]
      exact hab
    · right; right
      obtain ⟨i, hi, v, hiv⟩ := hm
      refine ⟨π.length + i, by omega, v, ?_⟩
      rw [hget k hk', hget i (hi.trans hk')]
      exact hiv

theorem derivation_snoc {σ K : Type*} [Field K]
    (red : MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
    (P : Set (MvPolynomial σ K)) {π : List (MvPolynomial σ K)}
    (hπ : PCNonBool.IsDerivation red P π) (p : MvPolynomial σ K)
    (hp :
      (∃ a ∈ P, ∃ c : K, p = c • red a) ∨
      (∃ (i j : ℕ) (hi : i < π.length) (hj : j < π.length) (a b : K),
        p = a • π[i] + b • π[j]) ∨
      (∃ (i : ℕ) (hi : i < π.length) (v : σ), p = red (X v * π[i]))) :
    PCNonBool.IsDerivation red P (π ++ [p]) := by
  intro k hk
  by_cases h : k < π.length
  · rcases hπ k h with ha | hc | hm
    · left; simpa only [List.getElem_append_left h] using ha
    · right; left
      obtain ⟨i, j, hi, hj, a, b, hab⟩ := hc
      refine ⟨i, j, hi, hj, a, b, ?_⟩
      simpa only [List.getElem_append_left h,
        List.getElem_append_left (hi.trans h),
        List.getElem_append_left (hj.trans h)] using hab
    · right; right
      obtain ⟨i, hi, v, hiv⟩ := hm
      refine ⟨i, hi, v, ?_⟩
      simpa only [List.getElem_append_left h,
        List.getElem_append_left (hi.trans h)] using hiv
  · have heq : k = π.length := by simp only [List.length_append, List.length_singleton] at hk; omega
    subst k
    have hlast : (π ++ [p])[π.length] = p := by
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    rcases hp with ha | hc | hm
    · left; simpa only [hlast] using ha
    · right; left
      obtain ⟨i, j, hi, hj, a, b, hab⟩ := hc
      refine ⟨i, j, hi, hj, a, b, ?_⟩
      simpa only [hlast, List.getElem_append_left hi, List.getElem_append_left hj] using hab
    · right; right
      obtain ⟨i, hi, v, hiv⟩ := hm
      refine ⟨i, hi, v, ?_⟩
      simpa only [hlast, List.getElem_append_left hi] using hiv

theorem pc_zero {n : ℕ} (F : LiftSAParity.CNF (Fin n)) (D : ℕ) :
    PCDerivable F D 0 := Or.inl rfl

theorem pc_degree {n : ℕ} {F : LiftSAParity.CNF (Fin n)} {D : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : PCDerivable F D p) : p.totalDegree ≤ D := by
  rcases hp with rfl | ⟨π, _, hdeg, hp⟩
  · simp
  · exact hdeg p hp

theorem pc_smul {n : ℕ} (F : LiftSAParity.CNF (Fin n)) (D : ℕ)
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : PCDerivable F D p) (c : ZMod 2) :
    PCDerivable F D (c • p) := by
  rcases hp with rfl | ⟨π, hπ, hdeg, hp⟩
  · simp only [smul_zero]; exact pc_zero F D
  · obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
    refine Or.inr ⟨π ++ [c • p], ?_, ?_, by simp⟩
    · apply derivation_snoc _ _ hπ
      right; left
      exact ⟨i, i, hi, hi, c, 0, by simp only [hpi, zero_smul, add_zero]⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hdeg q hq
      · have heq : q = c • p := List.mem_singleton.mp hq
        subst q
        exact (totalDegree_smul_le c p).trans (hdeg p hp)

theorem pc_add {n : ℕ} (F : LiftSAParity.CNF (Fin n)) (D : ℕ)
    {p q : MvPolynomial (Fin n) (ZMod 2)}
    (hp : PCDerivable F D p) (hq : PCDerivable F D q) :
    PCDerivable F D (p + q) := by
  rcases hp with rfl | ⟨π, hπ, hπdeg, hp⟩
  · simpa only [zero_add] using hq
  rcases hq with rfl | ⟨ρ, hρ, hρdeg, hq⟩
  · simpa only [add_zero] using (show PCDerivable F D p from Or.inr ⟨π, hπ, hπdeg, hp⟩)
  have hboth := derivation_append _ _ hπ hρ
  have hp' : p ∈ π ++ ρ := List.mem_append_left _ hp
  have hq' : q ∈ π ++ ρ := List.mem_append_right _ hq
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp'
  obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq'
  refine Or.inr ⟨(π ++ ρ) ++ [p + q], ?_, ?_, by simp⟩
  · apply derivation_snoc _ _ hboth
    right; left
    exact ⟨i, j, hi, hj, 1, 1, by simp only [hpi, hqj, one_smul]⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hπdeg r hr
      · exact hρdeg r hr
    · have heq : r = p + q := List.mem_singleton.mp hr
      subst r
      exact (totalDegree_add p q).trans (max_le (hπdeg p hp) (hρdeg q hq))

theorem pc_mul_X {n : ℕ} (F : LiftSAParity.CNF (Fin n)) (D : ℕ)
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : PCDerivable F D p)
    (v : Fin n) (hdeg : p.totalDegree + 1 ≤ D) :
    PCDerivable F D (p * X v) := by
  rcases hp with rfl | ⟨π, hπ, hπdeg, hp⟩
  · simp only [zero_mul]; exact pc_zero F D
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
  refine Or.inr ⟨π ++ [p * X v], ?_, ?_, by simp⟩
  · apply derivation_snoc _ _ hπ
    right; right
    exact ⟨i, hi, v, by simp only [hpi, LinearMap.id_apply, mul_comm]⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hπdeg q hq
    · have heq : q = p * X v := List.mem_singleton.mp hq
      subst q
      exact (totalDegree_mul p (X v)).trans (by simpa only [totalDegree_X] using hdeg)

theorem pc_axiom {n : ℕ} (F : LiftSAParity.CNF (Fin n)) (D : ℕ)
    (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p ∈ pcAxioms F)
    (hdeg : p.totalDegree ≤ D) : PCDerivable F D p := by
  refine Or.inr ⟨[p], ?_, by simpa using hdeg, by simp⟩
  intro k hk
  have heq : k = 0 := by simpa using hk
  subst k
  left
  exact ⟨p, hp, 1, by simp⟩

end AC02Frege.Support
end

section
-- Solutions.BooleanPC

open MvPolynomial AC02Frege
open AC02Frege.Support AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip

namespace SemAC02.BooleanPC

def Derivable {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2))) (D : ℕ)
    (p : MvPolynomial (Fin n) (ZMod 2)) : Prop :=
  p = 0 ∨ ∃ π : List (MvPolynomial (Fin n) (ZMod 2)),
    PCNonBool.IsDerivation ML P π ∧ (∀ q ∈ π, q.totalDegree ≤ D) ∧ p ∈ π

theorem pc_zero {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2))) (D : ℕ) :
    Derivable P D 0 := Or.inl rfl

theorem pc_degree {n : ℕ} {P : Set (MvPolynomial (Fin n) (ZMod 2))} {D : ℕ}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : Derivable P D p) : p.totalDegree ≤ D := by
  rcases hp with rfl | ⟨π, _, hdeg, hp⟩
  · simp
  · exact hdeg p hp

theorem pc_smul {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2))) (D : ℕ)
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : Derivable P D p) (c : ZMod 2) :
    Derivable P D (c • p) := by
  rcases hp with rfl | ⟨π, hπ, hdeg, hp⟩
  · simp only [smul_zero]; exact pc_zero P D
  · obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
    refine Or.inr ⟨π ++ [c • p], ?_, ?_, by simp⟩
    · apply derivation_snoc _ _ hπ
      right; left
      exact ⟨i, i, hi, hi, c, 0, by simp only [hpi, zero_smul, add_zero]⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hdeg q hq
      · have heq : q = c • p := List.mem_singleton.mp hq
        subst q
        exact (totalDegree_smul_le c p).trans (hdeg p hp)

theorem pc_add {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2))) (D : ℕ)
    {p q : MvPolynomial (Fin n) (ZMod 2)}
    (hp : Derivable P D p) (hq : Derivable P D q) :
    Derivable P D (p + q) := by
  rcases hp with rfl | ⟨π, hπ, hπdeg, hp⟩
  · simpa only [zero_add] using hq
  rcases hq with rfl | ⟨ρ, hρ, hρdeg, hq⟩
  · simpa only [add_zero] using (show Derivable P D p from Or.inr ⟨π, hπ, hπdeg, hp⟩)
  have hboth := derivation_append _ _ hπ hρ
  have hp' : p ∈ π ++ ρ := List.mem_append_left _ hp
  have hq' : q ∈ π ++ ρ := List.mem_append_right _ hq
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp'
  obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq'
  refine Or.inr ⟨(π ++ ρ) ++ [p + q], ?_, ?_, by simp⟩
  · apply derivation_snoc _ _ hboth
    right; left
    exact ⟨i, j, hi, hj, 1, 1, by simp only [hpi, hqj, one_smul]⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hπdeg r hr
      · exact hρdeg r hr
    · have heq : r = p + q := List.mem_singleton.mp hr
      subst r
      exact (totalDegree_add p q).trans (max_le (hπdeg p hp) (hρdeg q hq))

theorem pc_mul_X {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2))) (D : ℕ)
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : Derivable P D p)
    (v : Fin n) (hdeg : p.totalDegree + 1 ≤ D) :
    Derivable P D (ML (X v * p)) := by
  rcases hp with rfl | ⟨π, hπ, hπdeg, hp⟩
  · simp only [mul_zero, map_zero]; exact pc_zero P D
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
  refine Or.inr ⟨π ++ [ML (X v * p)], ?_, ?_, by simp⟩
  · apply derivation_snoc _ _ hπ
    right; right
    exact ⟨i, hi, v, by rw [hpi]⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hπdeg q hq
    · have heq : q = ML (X v * p) := List.mem_singleton.mp hq
      subst q
      exact (ml_totalDegree_le _).trans ((totalDegree_mul (X v) p).trans (by simpa only [totalDegree_X, Nat.add_comm] using hdeg))

theorem pc_axiom {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2))) (D : ℕ)
    (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p ∈ P)
    (hdeg : (ML p).totalDegree ≤ D) : Derivable P D (ML p) := by
  refine Or.inr ⟨[ML p], ?_, by simpa using hdeg, by simp⟩
  intro k hk
  have heq : k = 0 := by simpa using hk
  subst k
  left
  exact ⟨p, hp, 1, by simp⟩

theorem pc_mono {n : ℕ} {P : Set (MvPolynomial (Fin n) (ZMod 2))} {D E : ℕ}
    (hDE : D ≤ E) {p : MvPolynomial (Fin n) (ZMod 2)} (hp : Derivable P D p) :
    Derivable P E p := by
  rcases hp with h | ⟨π, hπ, hdeg, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨π, hπ, fun q hq => (hdeg q hq).trans hDE, hp⟩

noncomputable def consequenceSpace {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2))) (D : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) where
  carrier := {p | Derivable P D p}
  zero_mem' := pc_zero P D
  add_mem' := pc_add P D
  smul_mem' := fun a _ hp => pc_smul P D hp a

end SemAC02.BooleanPC
end

section
-- Solutions.RelativePC

open MvPolynomial AC02Frege SemAC02
open AC02Frege.Support AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip

namespace SemAC02.RelativePC

def Derivable {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2)))
    (U : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (p : MvPolynomial (Fin n) (ZMod 2)) : Prop :=
  p = 0 ∨ ∃ π : List (MvPolynomial (Fin n) (ZMod 2)),
    PCNonBool.IsDerivation ML P π ∧ (∀ q ∈ π, q ∈ U) ∧ p ∈ π

theorem pc_zero {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2)))
    (U : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) : Derivable P U 0 := Or.inl rfl

theorem pc_mem {n : ℕ} {P : Set (MvPolynomial (Fin n) (ZMod 2))}
    {U : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : Derivable P U p) : p ∈ U := by
  rcases hp with rfl | ⟨π,_,hmem,hp⟩
  · exact U.zero_mem
  · exact hmem p hp

theorem pc_smul {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2)))
    (U : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : Derivable P U p) (c : ZMod 2) :
    Derivable P U (c • p) := by
  rcases hp with rfl | ⟨π,hπ,hmem,hp⟩
  · simp only [smul_zero]; exact pc_zero P U
  obtain ⟨i,hi,hpi⟩ := List.mem_iff_getElem.mp hp
  refine Or.inr ⟨π ++ [c • p], ?_, ?_, by simp⟩
  · apply derivation_snoc _ _ hπ
    right; left
    exact ⟨i,i,hi,hi,c,0,by simp only [hpi,zero_smul,add_zero]⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hmem q hq
    · have he : q = c • p := List.mem_singleton.mp hq
      rw [he]
      exact U.smul_mem c (hmem p hp)

theorem pc_add {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2)))
    (U : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    {p q : MvPolynomial (Fin n) (ZMod 2)} (hp : Derivable P U p) (hq : Derivable P U q) :
    Derivable P U (p+q) := by
  rcases hp with rfl | ⟨π,hπ,hπmem,hp⟩
  · simpa only [zero_add] using hq
  rcases hq with rfl | ⟨ρ,hρ,hρmem,hq⟩
  · simpa only [add_zero] using (show Derivable P U p from Or.inr ⟨π,hπ,hπmem,hp⟩)
  have hboth := derivation_append _ _ hπ hρ
  have hp' : p ∈ π ++ ρ := List.mem_append_left _ hp
  have hq' : q ∈ π ++ ρ := List.mem_append_right _ hq
  obtain ⟨i,hi,hpi⟩ := List.mem_iff_getElem.mp hp'
  obtain ⟨j,hj,hqj⟩ := List.mem_iff_getElem.mp hq'
  refine Or.inr ⟨(π ++ ρ) ++ [p+q], ?_, ?_, by simp⟩
  · apply derivation_snoc _ _ hboth
    right; left
    exact ⟨i,j,hi,hj,1,1,by simp only [hpi,hqj,one_smul]⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hπmem r hr
      · exact hρmem r hr
    · have he : r = p+q := List.mem_singleton.mp hr
      rw [he]
      exact U.add_mem (hπmem p hp) (hρmem q hq)

theorem pc_mul_X {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2)))
    (U : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : Derivable P U p) (v : Fin n)
    (hmem : ML (X v * p) ∈ U) : Derivable P U (ML (X v * p)) := by
  rcases hp with rfl | ⟨π,hπ,hπmem,hp⟩
  · simp only [mul_zero,map_zero]; exact pc_zero P U
  obtain ⟨i,hi,hpi⟩ := List.mem_iff_getElem.mp hp
  refine Or.inr ⟨π ++ [ML (X v * p)], ?_, ?_, by simp⟩
  · apply derivation_snoc _ _ hπ
    right; right
    exact ⟨i,hi,v,by rw [hpi]⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hπmem q hq
    · rwa [List.mem_singleton.mp hq]

theorem pc_axiom {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2)))
    (U : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p ∈ P) (hmem : ML p ∈ U) :
    Derivable P U (ML p) := by
  refine Or.inr ⟨[ML p], ?_, by simpa using hmem, by simp⟩
  intro k hk
  have he : k = 0 := by simpa using hk
  subst k
  left
  exact ⟨p,hp,1,by simp⟩

end SemAC02.RelativePC
end

section
-- Solutions.RelativePCPolynomialMultiplication

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip

namespace SemAC02.RelativePC

theorem pc_polynomial_mul {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2)))
    (U : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (u v : MvPolynomial (Fin n) (ZMod 2)) (hu : Derivable P U u) (huml : IsMultilinear u)
    (hmem : ∀ w : MvPolynomial (Fin n) (ZMod 2), w.totalDegree ≤ v.totalDegree → ML (u*w) ∈ U) :
    Derivable P U (ML (u*v)) := by
  classical
  induction v using MvPolynomial.induction_on'' with
  | C c =>
    have he : u * C c = c • u := by rw [smul_eq_C_mul, mul_comm]
    rw [he, map_smul, ml_of_multilinear u huml]
    exact pc_smul P U hu c
  | monomial_add s c p hnot hc ihp ihm =>
    have hdis : Disjoint (monomial s c).support p.support := by
      apply disjoint_support_monomial
      · exact hnot
      · exact hc
    have hsupp : (monomial s c + p).support = (monomial s c).support ∪ p.support := by
      exact Finsupp.support_add_eq hdis
    have hdm : (monomial s c).totalDegree ≤ (monomial s c + p).totalDegree := by
      apply totalDegree_le_of_support_subset
      rw [hsupp]
      exact Finset.subset_union_left
    have hdp : p.totalDegree ≤ (monomial s c + p).totalDegree := by
      apply totalDegree_le_of_support_subset
      rw [hsupp]
      exact Finset.subset_union_right
    rw [mul_add, map_add]
    exact pc_add P U (ihm (fun w hw => hmem w (hw.trans hdm)))
      (ihp (fun w hw => hmem w (hw.trans hdp)))
  | mul_X p i ih =>
    have hle : p.totalDegree ≤ (p * X i).totalDegree := by
      by_cases hp : p = 0
      · simp [hp]
      · rw [totalDegree_mul_of_isDomain hp (X_ne_zero i), totalDegree_X]
        omega
    have hi := ih (fun w hw => hmem w (hw.trans hle))
    have he : ML (u * (p * X i)) = ML (X i * ML (u*p)) := by
      rw [ml_mul_right]
      congr 1
      ring
    rw [he]
    apply pc_mul_X P U hi i
    rw [← he]
    exact hmem _ le_rfl

end SemAC02.RelativePC
end

section
-- Solutions.SemanticMonomialLocality

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanBasis
open SemAC02 SemAC02.FibreBasis SemAC02.FibreCoordinates
open SemAC02.ProductCoordinates SemAC02.CoordinateSpaces SemAC02.BooleanLocality

namespace SemAC02.MonomialLocality

theorem eval_monomial_squarefree {V : Type} (s : V →₀ ℕ) (a : ZMod 2) (x : V → ZMod 2) :
    eval x (monomial s a) = a * eval x (xMon s.support) := by
  calc
    eval x (monomial s a) = eval x (ML (monomial s a)) := (eval_ml _ _).symm
    _ = a * eval x (xMon s.support) := by
      rw [ml_monomial, squarefree_monomial (sqfree s) a (fun i => by simp [sqfree, Finsupp.mapRange_apply]),
        sqfree_support, smul_eval]

theorem coordinate_monomial {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (s : (Fin n × Fin m) →₀ ℕ) (a : ZMod 2) :
    coordinateMap g hg S (xMon T.1 * monomial s a) =
      a • coordinateMap g hg S (xMon T.1 * xMon s.support) := by
  funext z
  have he : (fun X : Fibre g z => eval (toF2 X.1) (xMon T.1 * monomial s a)) =
      a • (fun X : Fibre g z => eval (toF2 X.1) (xMon T.1 * xMon s.support)) := by
    funext X
    simp only [map_mul, eval_monomial_squarefree, Pi.smul_apply, smul_eq_mul]
    ring
  change (fibreBasis g hg z).equivFun (fun X => eval (toF2 X.1) (xMon T.1 * monomial s a)) S = _
  rw [he, map_smul]
  rfl

theorem support_card_le_sum {V : Type} (s : V →₀ ℕ) : s.support.card ≤ s.sum (fun _ e => e) := by
  classical
  change s.support.card ≤ ∑ i ∈ s.support, s i
  calc
    s.support.card = ∑ _i ∈ s.support, 1 := by simp
    _ ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum (fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))

theorem degreeSpace_mono {n D E : ℕ} (hDE : D ≤ E) : degreeSpace n D ≤ degreeSpace n E := by
  intro u hu
  obtain ⟨r, hr, he⟩ := (mem_degreeSpace u).mp hu
  exact (mem_degreeSpace u).mpr ⟨r, hr.trans hDE, he⟩

theorem squarefree_local {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (U : Finset (Fin n × Fin m)) :
    coordinateMap g hg S (xMon T.1 * xMon U) ∈ localSpace (U.image Prod.fst) := by
  exact coordinates_product_local g hg S T U

theorem squarefree_degree {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (U : Finset (Fin n × Fin m)) :
    coordinateMap g hg S (xMon T.1 * xMon U) ∈ degreeSpace n U.card := by
  have hl := squarefree_local g hg S T U
  obtain ⟨r, hr, he⟩ := represents_local_function (U.image Prod.fst)
    (coordinateMap g hg S (xMon T.1 * xMon U)) hl
  exact (mem_degreeSpace _).mpr ⟨r, hr.trans (Finset.card_image_le), he⟩

theorem monomial_local {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (s : (Fin n × Fin m) →₀ ℕ) (a : ZMod 2) :
    coordinateMap g hg S (xMon T.1 * monomial s a) ∈ localSpace (s.support.image Prod.fst) := by
  rw [coordinate_monomial]
  exact Submodule.smul_mem _ a (squarefree_local g hg S T s.support)

theorem monomial_degree {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (s : (Fin n × Fin m) →₀ ℕ) (a : ZMod 2) :
    coordinateMap g hg S (xMon T.1 * monomial s a) ∈ degreeSpace n (s.sum (fun _ e => e)) := by
  rw [coordinate_monomial]
  apply Submodule.smul_mem
  exact degreeSpace_mono (support_card_le_sum s) (squarefree_degree g hg S T s.support)

end SemAC02.MonomialLocality
end

section
-- Solutions.SemanticCoefficientControl

open Module MvPolynomial AC02Frege
open SemAC02 SemAC02.FibreBasis SemAC02.FibreCoordinates
open SemAC02.CoordinateSpaces SemAC02.MonomialLocality

namespace SemAC02.CoefficientControl

theorem coordinate_polynomial_sum {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S : GlobalIndex g n) (f p : MvPolynomial (Fin n × Fin m) (ZMod 2)) :
    coordinateMap g hg S (f * p) = ∑ s ∈ p.support,
      coordinateMap g hg S (f * monomial s (p.coeff s)) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum, map_sum]

theorem basis_polynomial_degree {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) :
    coordinateMap g hg S (xMon T.1 * p) ∈ degreeSpace n p.totalDegree := by
  classical
  rw [coordinate_polynomial_sum]
  apply Submodule.sum_mem
  intro s hs
  exact degreeSpace_mono (le_totalDegree hs) (monomial_degree g hg S T s (p.coeff s))

theorem basis_polynomial_local {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S T : GlobalIndex g n) (p : MvPolynomial (Fin n × Fin m) (ZMod 2))
    (J : Finset (Fin n)) (hp : ∀ v ∈ p.vars, v.1 ∈ J) :
    coordinateMap g hg S (xMon T.1 * p) ∈ localSpace J := by
  classical
  rw [coordinate_polynomial_sum]
  apply Submodule.sum_mem
  intro s hs
  have hsub : s.support.image Prod.fst ⊆ J := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    exact hp v ((support_subset_vars_of_mem_support hs) hv)
  exact localSpace_mono hsub (monomial_local g hg S T s (p.coeff s))

theorem coefficient_degree {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (f : MvPolynomial (Fin n × Fin m) (ZMod 2)) (hf : f ∈ lnSpan g n)
    (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) (S : GlobalIndex g n) :
    coordinateMap g hg S (f * p) ∈ degreeSpace n p.totalDegree := by
  let L : MvPolynomial (Fin n × Fin m) (ZMod 2) →ₗ[ZMod 2] ((Fin n → Bool) → ZMod 2) :=
    (coordinateMap g hg S).comp (LinearMap.mulRight (ZMod 2) p)
  have hle : lnSpan g n ≤ (degreeSpace n p.totalDegree).comap L := by
    apply Submodule.span_le.mpr
    rintro q ⟨T, hT, rfl⟩
    exact basis_polynomial_degree g hg S ⟨T, hT⟩ p
  exact hle hf

theorem coefficient_locality {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (f : MvPolynomial (Fin n × Fin m) (ZMod 2)) (hf : f ∈ lnSpan g n)
    (p : MvPolynomial (Fin n × Fin m) (ZMod 2))
    (J : Finset (Fin n)) (hp : ∀ v ∈ p.vars, v.1 ∈ J) (S : GlobalIndex g n) :
    coordinateMap g hg S (f * p) ∈ localSpace J := by
  let L : MvPolynomial (Fin n × Fin m) (ZMod 2) →ₗ[ZMod 2] ((Fin n → Bool) → ZMod 2) :=
    (coordinateMap g hg S).comp (LinearMap.mulRight (ZMod 2) p)
  have hle : lnSpan g n ≤ (localSpace J).comap L := by
    apply Submodule.span_le.mpr
    rintro q ⟨T, hT, rfl⟩
    exact basis_polynomial_local g hg S ⟨T, hT⟩ p J hp
  exact hle hf

end SemAC02.CoefficientControl
end

section
-- Solutions.SemanticCoefficientPolynomials

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip
open SemAC02.FibreBasis SemAC02.FibreCoordinates SemAC02.CoordinateSpaces
open SemAC02.BooleanFunctionPolynomials SemAC02.CoefficientControl

namespace SemAC02.CoefficientPolynomials

noncomputable def coefficientMap {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S : GlobalIndex g n) :
    MvPolynomial (Fin n × Fin m) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) :=
  (polynomialMap n).comp (coordinateMap g hg S)

theorem coefficient_multilinear {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S : GlobalIndex g n) (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) :
    IsMultilinear (coefficientMap g hg S p) := polynomial_multilinear _

@[simp] theorem eval_coefficient {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S : GlobalIndex g n) (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) (z : Fin n → Bool) :
    eval (toF2 z) (coefficientMap g hg S p) = coordinates g hg p S z := eval_polynomial _ _

theorem coefficient_congr {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S : GlobalIndex g n) (p q : MvPolynomial (Fin n × Fin m) (ZMod 2))
    (he : ∀ X : Fin n × Fin m → Bool, eval (toF2 X) p = eval (toF2 X) q) :
    coefficientMap g hg S p = coefficientMap g hg S q := by
  apply multilinear_ext_bool (coefficient_multilinear g hg S p) (coefficient_multilinear g hg S q)
  intro z
  simp only [eval_coefficient, coordinates]
  exact congrArg (fun u => (fibreBasis g hg z).equivFun u S)
    (funext (fun X : Fibre g z => he X.1))

@[simp] theorem coefficient_ml {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (S : GlobalIndex g n) (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) :
    coefficientMap g hg S (ML p) = coefficientMap g hg S p :=
  coefficient_congr g hg S _ _ (fun _ => eval_ml _ _)

theorem coefficient_degree_product {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (f : MvPolynomial (Fin n × Fin m) (ZMod 2)) (hf : f ∈ lnSpan g n)
    (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) (S : GlobalIndex g n) :
    (coefficientMap g hg S (f * p)).totalDegree ≤ p.totalDegree :=
  polynomial_degree _ (coefficient_degree g hg f hf p S)

theorem ble_degree {V : Type} (D : ℕ) (p : MvPolynomial V (ZMod 2)) (hp : p ∈ Ble V D) :
    p.totalDegree ≤ D := by
  classical
  have hle : Ble V D ≤ restrictTotalDegree V (ZMod 2) D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    exact (mem_restrictTotalDegree V D _).mpr ((xMon_totalDegree A).trans_le hA)
  exact (mem_restrictTotalDegree V D p).mp (hle hp)

theorem coefficient_degree_multSpace {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (f : MvPolynomial (Fin n × Fin m) (ZMod 2)) (hf : f ∈ lnSpan g n)
    (D : ℕ) (p : MvPolynomial (Fin n × Fin m) (ZMod 2)) (hp : p ∈ multSpace f D)
    (S : GlobalIndex g n) : (coefficientMap g hg S p).totalDegree ≤ D := by
  obtain ⟨q, hq, rfl⟩ := hp
  change (coefficientMap g hg S (ML (f * q))).totalDegree ≤ D
  rw [coefficient_ml]
  exact (coefficient_degree_product g hg f hf q S).trans (ble_degree D q hq)

theorem coordinates_mul {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (p v : MvPolynomial (Fin n × Fin m) (ZMod 2)) (S : GlobalIndex g n) (z : Fin n → Bool) :
    coordinates g hg (p * v) S z = ∑ T : GlobalIndex g n,
      coordinates g hg p T z * coordinates g hg (xMon T.1 * v) S z := by
  classical
  have he : (fun X : Fibre g z => eval (toF2 X.1) (p * v)) =
      ∑ T : GlobalIndex g n, coordinates g hg p T z •
        (fun X : Fibre g z => eval (toF2 X.1) (xMon T.1 * v)) := by
    funext X
    simp only [map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [coordinates_expansion g hg p z X, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T _
    ring
  change (fibreBasis g hg z).equivFun (fun X => eval (toF2 X.1) (p * v)) S = _
  rw [he, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinates]

theorem coefficient_mul {n m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Antitone g)
    (p v : MvPolynomial (Fin n × Fin m) (ZMod 2)) (S : GlobalIndex g n) :
    coefficientMap g hg S (p * v) = ∑ T : GlobalIndex g n,
      ML (coefficientMap g hg T p * coefficientMap g hg S (xMon T.1 * v)) := by
  classical
  refine multilinear_ext_bool (coefficient_multilinear g hg S _) ?_ ?_
  · exact (mem_restrictDegree (Fin n) _ 1).mp
      (Submodule.sum_mem _ (fun _ _ => (mem_restrictDegree (Fin n) _ 1).mpr (ml_multilinear _)))
  · intro z
    simp only [eval_coefficient, map_sum, eval_ml, map_mul]
    exact coordinates_mul g hg p v S z

end SemAC02.CoefficientPolynomials
end

section
-- Solutions.RelativeSpaceAlgebra

open MvPolynomial AC02Frege SemAC02
open AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip AC02Frege.BooleanBasis

namespace SemAC02.RelativeSpaceAlgebra

theorem mem_Ble_iff {V : Type} (D : ℕ) (p : MvPolynomial V (ZMod 2)) :
    p ∈ Ble V D ↔ IsMultilinear p ∧ p.totalDegree ≤ D := by
  have he : Ble V D = monomialSpan (fun A : Finset V => A.card ≤ D) := by
    unfold Ble monomialSpan
    congr 1
    ext q
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact ⟨A,hA,rfl⟩
    · rintro ⟨A,hA,rfl⟩
      exact ⟨A,hA,rfl⟩
  rw [he, mem_light_iff]

theorem mem_multSpace_of_degree {V : Type} [Finite V]
    (f Q : MvPolynomial V (ZMod 2)) (D : ℕ) (hQ : Q.totalDegree ≤ D) :
    mulML f Q ∈ multSpace f D := by
  refine ⟨ML Q, (mem_Ble_iff D _).mpr ⟨ml_multilinear _, (ml_totalDegree_le _).trans hQ⟩, ?_⟩
  change ML (f * ML Q) = ML (f * Q)
  exact ml_mul_right f Q

theorem multSpace_multilinear {V : Type} (f p : MvPolynomial V (ZMod 2)) (D : ℕ)
    (hp : p ∈ multSpace f D) : IsMultilinear p := by
  obtain ⟨Q,_,rfl⟩ := hp
  exact ml_multilinear _

theorem multSpace_degree {V : Type} (f p : MvPolynomial V (ZMod 2)) (k D : ℕ)
    (hf : f ∈ Ble V k) (hp : p ∈ multSpace f D) : p.totalDegree ≤ k+D := by
  obtain ⟨Q,hQ,rfl⟩ := hp
  change (ML (f*Q)).totalDegree ≤ k+D
  exact (ml_totalDegree_le _).trans ((totalDegree_mul f Q).trans
    (Nat.add_le_add ((mem_Ble_iff k f).mp hf).2 ((mem_Ble_iff D Q).mp hQ).2))

theorem relative_polynomial_mul {n : ℕ} (P : Set (MvPolynomial (Fin n) (ZMod 2)))
    (f Q v : MvPolynomial (Fin n) (ZMod 2)) (D : ℕ)
    (hp : RelativePC.Derivable P (multSpace f D) (mulML f Q))
    (hdeg : Q.totalDegree + v.totalDegree ≤ D) :
    RelativePC.Derivable P (multSpace f D) (ML (mulML f Q * v)) := by
  apply RelativePC.pc_polynomial_mul P (multSpace f D) (mulML f Q) v hp (ml_multilinear _)
  intro w hw
  have he : ML (mulML f Q * w) = mulML f (Q*w) := by
    change ML (ML (f*Q) * w) = ML (f*(Q*w))
    rw [ml_mul_left, mul_assoc]
  rw [he]
  apply mem_multSpace_of_degree
  exact (totalDegree_mul Q w).trans (by omega)

end SemAC02.RelativeSpaceAlgebra
end

section
-- Solutions.BooleanDimension

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra

namespace SemAC02.BooleanDimension

abbrev DegreeIndex (n D : ℕ) := {A : Finset (Fin n) // A.card ≤ D}

theorem span_degree_monomials (n D : ℕ) :
    Submodule.span (ZMod 2) (Set.range (fun A : DegreeIndex n D => xMon A.1)) = Ble (Fin n) D := by
  congr 1
  ext p
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨A.1,A.2,rfl⟩
  · rintro ⟨A,hA,rfl⟩
    exact ⟨⟨A,hA⟩,rfl⟩

noncomputable def degreeBasis (n D : ℕ) : Basis (DegreeIndex n D) (ZMod 2) (Ble (Fin n) D) :=
  (Basis.span (xMon_linearIndependent.comp (fun A : DegreeIndex n D => A.1) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (span_degree_monomials n D))

instance finite_Ble (n D : ℕ) : Module.Finite (ZMod 2) (Ble (Fin n) D) :=
  Module.Finite.of_basis (degreeBasis n D)

def degreeIndexEquiv (n D : ℕ) : DegreeIndex n D ≃
    (j : Fin (min D n + 1)) × {A : Finset (Fin n) // A.card = j.1} where
  toFun A := ⟨⟨A.1.card, by
    have hcard := Finset.card_le_univ A.1
    simp only [Fintype.card_fin] at hcard
    omega⟩,A.1,rfl⟩
  invFun B := ⟨B.2.1,by have := B.1.2; have := B.2.2; omega⟩
  left_inv A := by apply Subtype.ext; rfl
  right_inv B := by
    rcases B with ⟨⟨j,hj⟩,A,hA⟩
    cases hA
    rfl

theorem finrank_Ble (n D : ℕ) : finrank (ZMod 2) (Ble (Fin n) D) = Hn n D := by
  classical
  rw [Module.finrank_eq_card_basis (degreeBasis n D), Fintype.card_congr (degreeIndexEquiv n D), Fintype.card_sigma]
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range _ _

theorem Hn_pos (n D : ℕ) : 0 < Hn n D := by
  unfold Hn
  apply lt_of_lt_of_le (show 0 < n.choose 0 by simp)
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)

end SemAC02.BooleanDimension
end

section
-- Solutions.SingletonDivision

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip
open SemAC02.BooleanFunctionPolynomials SemAC02.RelativeSpaceAlgebra

namespace SemAC02.SingletonDivision

def pointEquiv (n : ℕ) : (Fin n → Bool) ≃ nDivOmega n 1 where
  toFun z := ⟨fun v => z v.1, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  invFun X i := X.1 (i,0)
  left_inv z := rfl
  right_inv X := by
    apply Subtype.ext
    funext v
    exact congrArg X.1 (Prod.ext rfl (Subsingleton.elim _ _))

noncomputable def collapse (n : ℕ) :
    (nDivOmega n 1 → ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) :=
  (polynomialMap n).comp (LinearMap.pi (fun z => LinearMap.proj (pointEquiv n z)))

@[simp] theorem eval_collapse (n : ℕ) (u : nDivOmega n 1 → ZMod 2) (z : Fin n → Bool) :
    eval (toF2 z) (collapse n u) = u (pointEquiv n z) := eval_polynomial _ _

theorem collapse_multilinear (n : ℕ) (u : nDivOmega n 1 → ZMod 2) :
    IsMultilinear (collapse n u) := polynomial_multilinear _

theorem collapse_injective (n : ℕ) : Function.Injective (collapse n) := by
  intro u v huv
  funext X
  obtain ⟨z,rfl⟩ := (pointEquiv n).surjective X
  exact (eval_collapse n u z).symm.trans ((congrArg (eval (toF2 z)) huv).trans (eval_collapse n v z))

@[simp] theorem restrOmega_apply (n h : ℕ)
    (p : MvPolynomial (Fin n × Fin h) (ZMod 2)) (X : nDivOmega n h) :
    restrOmega n h p X = eval (toF2 X.1) p := by
  simp only [restrOmega, LinearMap.pi_apply]
  rfl

theorem collapse_restriction (n : ℕ) (p : MvPolynomial (Fin n × Fin 1) (ZMod 2)) :
    collapse n (restrOmega n 1 p) = ML (rename Prod.fst p) := by
  apply multilinear_ext_bool (collapse_multilinear n _) (ml_multilinear _)
  intro z
  rw [eval_collapse, restrOmega_apply, eval_ml, eval_rename]
  rfl

theorem collapse_mul (n : ℕ) (u v : nDivOmega n 1 → ZMod 2) :
    collapse n (u*v) = ML (collapse n u * collapse n v) := by
  apply multilinear_ext_bool (collapse_multilinear n _) (ml_multilinear _)
  intro z
  simp only [eval_collapse, eval_ml, map_mul, Pi.mul_apply]

theorem map_BleF0 (n k : ℕ) : (BleF0 n 1 k).map (collapse n) = Ble (Fin n) k := by
  apply le_antisymm
  · rintro p ⟨u,⟨q,hq,rfl⟩,rfl⟩
    rw [collapse_restriction]
    apply (mem_Ble_iff k _).mpr
    exact ⟨ml_multilinear _, (ml_totalDegree_le _).trans ((totalDegree_rename_le _ _).trans
      ((mem_restrictTotalDegree _ k q).mp hq))⟩
  · intro p hp
    let q := rename (fun i : Fin n => (i,(0 : Fin 1))) p
    have hq : q ∈ restrictTotalDegree (Fin n × Fin 1) (ZMod 2) k :=
      (mem_restrictTotalDegree _ k q).mpr ((totalDegree_rename_le _ p).trans ((mem_Ble_iff k p).mp hp).2)
    refine ⟨restrOmega n 1 q, ⟨q,hq,rfl⟩, ?_⟩
    rw [collapse_restriction]
    dsimp [q]
    rw [rename_rename]
    change ML (rename id p) = p
    rw [rename_id_apply]
    exact ml_of_multilinear p ((mem_Ble_iff k p).mp hp).1

theorem HF0_one (n k : ℕ) : HF0 n 1 k = Hn n k := by
  rw [← BooleanDimension.finrank_Ble n k, ← map_BleF0 n k]
  exact (Submodule.equivMapOfInjective (collapse n) (collapse_injective n) _).finrank_eq

theorem map_error (n k : ℕ) (p : MvPolynomial (Fin n × Fin 1) (ZMod 2)) :
    ((BleF0 n 1 k).map (LinearMap.mulLeft (ZMod 2) (restrOmega n 1 p))).map (collapse n) =
      multSpace (rename Prod.fst p) k := by
  rw [← Submodule.map_comp]
  change (BleF0 n 1 k).map _ = (Ble (Fin n) k).map (mulML (rename Prod.fst p))
  rw [← map_BleF0 n k, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro u
  change collapse n (restrOmega n 1 p * u) = ML (rename Prod.fst p * collapse n u)
  rw [collapse_mul, collapse_restriction, ml_mul_left]

theorem finrank_error (n k : ℕ) (p : MvPolynomial (Fin n × Fin 1) (ZMod 2)) :
    finrank (ZMod 2) ((BleF0 n 1 k).map (LinearMap.mulLeft (ZMod 2) (restrOmega n 1 p))) =
      finrank (ZMod 2) (multSpace (rename Prod.fst p) k) := by
  rw [← map_error n k p]
  exact (Submodule.equivMapOfInjective (collapse n) (collapse_injective n) _).finrank_eq

end SemAC02.SingletonDivision
end

section
-- Solutions.BooleanProductApproximation

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra
open SemAC02.SingletonDivision SemAC02.BooleanDimension

namespace SemAC02.BooleanProductApproximation

theorem rename_back {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) :
    rename Prod.fst (rename (fun i => (i,(0 : Fin 1))) p) = p := by
  rw [rename_rename]
  exact rename_id_apply p

theorem Hn_mono (n : ℕ) : Monotone (Hn n) := by
  intro j k hjk
  rw [← finrank_Ble n j, ← finrank_Ble n k]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨A,hA.trans hjk,rfl⟩

theorem power_decay (α : ℝ) (hα : α ≤ 1) (r : ℕ) :
    (1-α)^r ≤ Real.exp (-((r : ℝ)*α)) := by
  have he : 1-α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1-α) he r
  rw [← Real.exp_nat_mul] at hp
  simpa only [mul_neg] using hp

theorem product_approximation {n : ℕ} (hn : 1 ≤ n) (w k r : ℕ)
    (hw : 1 ≤ w) (hwk : w ≤ k) (hkn : k ≤ n) {J : Type} [Fintype J]
    (gs : J → MvPolynomial (Fin n) (ZMod 2)) (hgs : ∀ j, (gs j).totalDegree ≤ w) :
    ∃ a : MvPolynomial (Fin n) (ZMod 2), a.totalDegree ≤ r*w ∧
      (finrank (ZMod 2) (multSpace ((∏ j,gs j)+a) k) : ℝ) ≤
        (Hn n k : ℝ) * Real.exp (-((r : ℝ) * ((Hn n (k-w) : ℝ)/(2*(Hn n k : ℝ))))) := by
  classical
  let gsL : J → MvPolynomial (Fin n × Fin 1) (ZMod 2) :=
    fun j => rename (fun i => (i,(0 : Fin 1))) (gs j)
  obtain ⟨q,hq,hdeg,hprod,hrank,_⟩ := lemma_4_9_product_approximation n 1 hn (by omega) w k r
    hw hwk hkn gsL (fun j => (totalDegree_rename_le _ _).trans (hgs j))
  let a := rename Prod.fst (∏ l, (1+q l))
  refine ⟨a,(totalDegree_rename_le _ _).trans hdeg,?_⟩
  have herr : rename Prod.fst ((∏ j,gsL j)+∏ l,(1+q l)) = (∏ j,gs j)+a := by
    rw [map_add,map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact rename_back (gs j)
  rw [finrank_error, herr, HF0_one, HF0_one] at hrank
  have hH : (0 : ℝ) < (Hn n k : ℝ) := by exact_mod_cast Hn_pos n k
  have hmono : (Hn n (k-w) : ℝ) ≤ (Hn n k : ℝ) := by
    exact_mod_cast Hn_mono n (Nat.sub_le k w)
  have hα : (Hn n (k-w) : ℝ)/(2*(Hn n k : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*(Hn n k : ℝ))).mpr
    linarith
  exact hrank.trans (mul_le_mul_of_nonneg_left (power_decay _ hα r) hH.le)

end SemAC02.BooleanProductApproximation
end

section
-- Solutions.CircuitApproximationChoice

open Module MvPolynomial AC02Frege

namespace SemAC02.CircuitApproximationChoice

noncomputable def select {n : ℕ} (w k t : ℕ) (ps : List (MvPolynomial (Fin n) (ZMod 2))) :
    MvPolynomial (Fin n) (ZMod 2) := Classical.epsilon (fun a => a.totalDegree ≤ t*w ∧
      (finrank (ZMod 2) (multSpace (ps.prod+a) k) : ℝ) ≤
        (Hn n k : ℝ) * Real.exp (-((t : ℝ)*((Hn n (k-w) : ℝ)/(2*(Hn n k : ℝ))))))

theorem select_spec {n : ℕ} (hn : 1 ≤ n) (w k t : ℕ) (hw : 1 ≤ w) (hwk : w ≤ k) (hkn : k ≤ n)
    (ps : List (MvPolynomial (Fin n) (ZMod 2))) (hps : ∀ p ∈ ps, p.totalDegree ≤ w) :
    (select w k t ps).totalDegree ≤ t*w ∧
      (finrank (ZMod 2) (multSpace (ps.prod+select w k t ps) k) : ℝ) ≤
        (Hn n k : ℝ) * Real.exp (-((t : ℝ)*((Hn n (k-w) : ℝ)/(2*(Hn n k : ℝ))))) := by
  classical
  unfold select
  have h := BooleanProductApproximation.product_approximation hn w k t hw hwk hkn
    (fun i : Fin ps.length => ps[i]) (fun i => hps _ (List.getElem_mem i.2))
  have he : (∏ i : Fin ps.length, ps[i]) = ps.prod := by
    rw [← List.prod_ofFn]
    exact congrArg List.prod (List.ofFn_getElem (xs := ps))
  rw [he] at h
  exact Classical.epsilon_spec h

theorem list_sum_degree {n : ℕ} (ps : List (MvPolynomial (Fin n) (ZMod 2))) (D : ℕ)
    (hps : ∀ p ∈ ps, p.totalDegree ≤ D) : ps.sum.totalDegree ≤ D := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (hps p (by simp)) (ih (fun q hq => hps q (by simp [hq]))))

end SemAC02.CircuitApproximationChoice
end

section
-- Solutions.CircuitApproximants

open Module MvPolynomial AC02Frege
open SemAC02.CircuitApproximationChoice

namespace SemAC02.CircuitApproximants

def weight {n : ℕ} (r : ℕ) (A : Circ (Fin n)) : ℕ := r ^ (A.depth-1)

def repetitions {n : ℕ} (d r R : ℕ) (A : Circ (Fin n)) : ℕ := if A.depth = d then R else r

noncomputable def approx {n : ℕ} (d r R k : ℕ) : Circ (Fin n) → MvPolynomial (Fin n) (ZMod 2)
  | .const b => arithRaw (.const b)
  | .lit v b => arithRaw (.lit v b)
  | .and cs => 1 + select (weight r (.and cs)) k (repetitions d r R (.and cs))
      (cs.map (fun c => 1 + approx d r R k c))
  | .or cs => select (weight r (.or cs)) k (repetitions d r R (.or cs))
      (cs.map (fun c => approx d r R k c))
  | .xor cs => 1 + (cs.map (fun c => 1 + approx d r R k c)).sum

noncomputable def nodeRaw {n : ℕ} (d r R k : ℕ) : Circ (Fin n) → MvPolynomial (Fin n) (ZMod 2)
  | .const b => arithRaw (.const b)
  | .lit v b => arithRaw (.lit v b)
  | .and cs => 1 + (cs.map (fun c => 1 + approx d r R k c)).prod
  | .or cs => (cs.map (fun c => approx d r R k c)).prod
  | .xor cs => 1 + (cs.map (fun c => 1 + approx d r R k c)).sum

noncomputable def err {n : ℕ} (d r R k : ℕ) (A : Circ (Fin n)) : MvPolynomial (Fin n) (ZMod 2) :=
  approx d r R k A + nodeRaw d r R k A

theorem depth_mem_le {n : ℕ} (cs : List (Circ (Fin n))) (c : Circ (Fin n)) (hc : c ∈ cs) :
    c.depth ≤ (cs.map Circ.depth).foldr max 0 := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact le_max_left _ _
    · exact (ih hc).trans (le_max_right _ _)

theorem weight_pos {n : ℕ} (r : ℕ) (hr : 1 ≤ r) (A : Circ (Fin n)) : 1 ≤ weight r A :=
  one_le_pow₀ hr

theorem selected_bound {n : ℕ} (d r R : ℕ) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (A : Circ (Fin n)) (hA : 1 ≤ A.depth) :
    repetitions d r R A * weight r A = if A.depth = d then R*r^(d-1) else r^A.depth := by
  unfold repetitions weight
  split_ifs with he
  · rw [he]
  · calc
      r * r^(A.depth-1) = r^((A.depth-1)+1) := by rw [pow_succ, Nat.mul_comm]
      _ = r^A.depth := congrArg (fun j => r^j) (by omega)

set_option maxHeartbeats 800000 in
theorem approx_degree {n : ℕ} (d r R k : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (hrk : r^(d-1) ≤ k) (hkn : k ≤ n) (A : Circ (Fin n)) (hA : A.depth ≤ d) :
    (approx d r R k A).totalDegree ≤ if A.depth = d then R*r^(d-1) else r^A.depth := by
  have hn : 1 ≤ n := (one_le_pow₀ hr).trans (hrk.trans hkn)
  have hall : ∀ A : Circ (Fin n), A.depth ≤ d →
      (approx d r R k A).totalDegree ≤ if A.depth = d then R*r^(d-1) else r^A.depth := by
    intro A
    induction A using (measure (fun A : Circ (Fin n) => A.depth)).wf.induction with
    | h A ih =>
      intro hA
      cases A with
      | const b =>
        cases b <;> simp [approx,arithRaw,Circ.depth,show ¬ (0 = d) by omega]
      | lit v b =>
        cases b
        · simp [approx,arithRaw,Circ.depth,show ¬ (0 = d) by omega]
        · simp only [approx,arithRaw,Circ.depth,if_neg (show ¬ (0=d) by omega),pow_zero,↓reduceIte]
          exact (totalDegree_add _ _).trans (by simp)
      | and cs =>
        have hchildren : ∀ c ∈ cs, (approx d r R k c).totalDegree ≤ weight r (Circ.and cs) := by
          intro c hc
          have hcd : c.depth < (Circ.and cs).depth := by
            simp only [Circ.depth]
            exact Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
          have hcD : c.depth < d := lt_of_lt_of_le hcd hA
          have hdeg := ih c hcd (by omega)
          rw [if_neg (ne_of_lt hcD)] at hdeg
          exact hdeg.trans (Nat.pow_le_pow_right hr (by omega))
        have hwk : weight r (Circ.and cs) ≤ k :=
          (Nat.pow_le_pow_right hr (by omega)).trans hrk
        have hs := select_spec hn (weight r (Circ.and cs)) k (repetitions d r R (Circ.and cs)) (weight_pos r hr _) hwk hkn
          (cs.map (fun c => 1+approx d r R k c)) (by
            intro p hp
            obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
            exact (totalDegree_add _ _).trans (by simpa using hchildren c hc))
        have hnode : 1 ≤ (Circ.and cs).depth := by simp [Circ.depth]
        rw [approx]
        change (1+select _ k _ _).totalDegree ≤ _
        apply (totalDegree_add _ _).trans
        simpa only [totalDegree_one,zero_le,max_eq_right,selected_bound d r R hr hR _ hnode] using hs.1
      | or cs =>
        have hchildren : ∀ c ∈ cs, (approx d r R k c).totalDegree ≤ weight r (Circ.or cs) := by
          intro c hc
          have hcd : c.depth < (Circ.or cs).depth := by
            simp only [Circ.depth]
            exact Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
          have hcD : c.depth < d := lt_of_lt_of_le hcd hA
          have hdeg := ih c hcd (by omega)
          rw [if_neg (ne_of_lt hcD)] at hdeg
          exact hdeg.trans (Nat.pow_le_pow_right hr (by omega))
        have hwk : weight r (Circ.or cs) ≤ k :=
          (Nat.pow_le_pow_right hr (by omega)).trans hrk
        have hs := select_spec hn (weight r (Circ.or cs)) k (repetitions d r R (Circ.or cs)) (weight_pos r hr _) hwk hkn
          (cs.map (fun c => approx d r R k c)) (by
            intro p hp
            obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
            exact hchildren c hc)
        have hnode : 1 ≤ (Circ.or cs).depth := by simp [Circ.depth]
        simpa only [approx,selected_bound d r R hr hR _ hnode] using hs.1
      | xor cs =>
        have hchildren : ∀ c ∈ cs, (approx d r R k c).totalDegree ≤ weight r (Circ.xor cs) := by
          intro c hc
          have hcd : c.depth < (Circ.xor cs).depth := by
            simp only [Circ.depth]
            exact Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
          have hcD : c.depth < d := lt_of_lt_of_le hcd hA
          have hdeg := ih c hcd (by omega)
          rw [if_neg (ne_of_lt hcD)] at hdeg
          exact hdeg.trans (Nat.pow_le_pow_right hr (by omega))
        have hsum : ((cs.map (fun c => 1+approx d r R k c)).sum).totalDegree ≤ weight r (Circ.xor cs) :=
          list_sum_degree _ _ (by
            intro p hp
            obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
            exact (totalDegree_add _ _).trans (by simpa using hchildren c hc))
        have hb : weight r (Circ.xor cs) ≤ if (Circ.xor cs).depth = d then R*r^(d-1) else r^(Circ.xor cs).depth := by
          unfold weight
          split_ifs with he
          · rw [he]; nlinarith [one_le_pow₀ (n := d-1) hr]
          · exact Nat.pow_le_pow_right hr (Nat.sub_le _ _)
        rw [approx]
        change (1+(cs.map (fun c => 1+approx d r R k c)).sum).totalDegree ≤ _
        apply (totalDegree_add _ _).trans
        simpa only [totalDegree_one] using (max_le (Nat.zero_le _) hsum).trans hb
  exact hall A hA

end SemAC02.CircuitApproximants
end

section
-- Solutions.CircuitApproximationErrorBounds

open Module MvPolynomial AC02Frege
open SemAC02.CircuitApproximationChoice SemAC02.BooleanProductApproximation

namespace SemAC02.CircuitApproximants

noncomputable def theta (n d r R k : ℕ) : ℝ :=
  min ((r : ℝ)*((Hn n (k-r^(d-2)) : ℝ)/(2*(Hn n k : ℝ))))
    ((R : ℝ)*((Hn n (k-r^(d-1)) : ℝ)/(2*(Hn n k : ℝ))))

theorem approx_degree_below {n : ℕ} (d r R k : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (hrk : r^(d-1) ≤ k) (hkn : k ≤ n) (j : ℕ) (hj : j ≤ d)
    (A : Circ (Fin n)) (hA : A.depth < j) : (approx d r R k A).totalDegree ≤ r^(j-1) := by
  have hdeg := approx_degree d r R k hd hr hR hrk hkn A (by omega)
  rw [if_neg (by omega : A.depth ≠ d)] at hdeg
  exact hdeg.trans (Nat.pow_le_pow_right hr (by omega))

theorem rate_le {n : ℕ} (d r R k : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (A : Circ (Fin n)) (hA0 : 1 ≤ A.depth) (hAd : A.depth ≤ d) :
    theta n d r R k ≤ (repetitions d r R A : ℝ) *
      ((Hn n (k-weight r A) : ℝ)/(2*(Hn n k : ℝ))) := by
  unfold repetitions weight theta
  split_ifs with he
  · simpa only [he] using min_le_right
      ((r : ℝ)*((Hn n (k-r^(d-2)) : ℝ)/(2*(Hn n k : ℝ))))
      ((R : ℝ)*((Hn n (k-r^(d-1)) : ℝ)/(2*(Hn n k : ℝ))))
  · have hpow : r^(A.depth-1) ≤ r^(d-2) := Nat.pow_le_pow_right hr (by omega)
    have hcount := Hn_mono n (Nat.sub_le_sub_left hpow k)
    have hcountR : (Hn n (k-r^(d-2)) : ℝ) ≤ (Hn n (k-r^(A.depth-1)) : ℝ) := by exact_mod_cast hcount
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hcountR (by positivity)) (Nat.cast_nonneg r))

theorem multSpace_zero (n k : ℕ) : multSpace (0 : MvPolynomial (Fin n) (ZMod 2)) k = ⊥ := by
  apply le_antisymm
  · rintro p ⟨q,hq,rfl⟩
    change mulML 0 q = 0
    simp only [mulML,LinearMap.comp_apply,LinearMap.mulLeft_apply,zero_mul,map_zero]
  · exact bot_le

theorem err_rank {n : ℕ} (d r R k : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (hrk : r^(d-1) ≤ k) (hkn : k ≤ n) (A : Circ (Fin n)) (hA : A.depth ≤ d) :
    (finrank (ZMod 2) (multSpace (err d r R k A) k) : ℝ) ≤
      (Hn n k : ℝ)*Real.exp (-theta n d r R k) := by
  classical
  have hn : 1 ≤ n := (one_le_pow₀ hr).trans (hrk.trans hkn)
  have hnonneg : (0 : ℝ) ≤ (Hn n k : ℝ)*Real.exp (-theta n d r R k) := by positivity
  cases A with
  | const b =>
    have he : err (n := n) d r R k (Circ.const b) = 0 := by unfold err; rw [approx,nodeRaw,CharTwo.add_self_eq_zero]
    rw [he,multSpace_zero,finrank_bot]
    simpa only [Nat.cast_zero] using hnonneg
  | lit v b =>
    have he : err d r R k (Circ.lit v b) = 0 := by unfold err; rw [approx,nodeRaw,CharTwo.add_self_eq_zero]
    rw [he,multSpace_zero,finrank_bot]
    simpa only [Nat.cast_zero] using hnonneg
  | xor cs =>
    have he : err d r R k (Circ.xor cs) = 0 := by unfold err; rw [approx,nodeRaw,CharTwo.add_self_eq_zero]
    rw [he,multSpace_zero,finrank_bot]
    simpa only [Nat.cast_zero] using hnonneg
  | and cs =>
    have hnode : 1 ≤ (Circ.and cs).depth := by simp [Circ.depth]
    have hwk : weight r (Circ.and cs) ≤ k := (Nat.pow_le_pow_right hr (by omega)).trans hrk
    have hchildren : ∀ p ∈ cs.map (fun c => 1+approx d r R k c), p.totalDegree ≤ weight r (Circ.and cs) := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      have hcd : c.depth < (Circ.and cs).depth := by
        simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
      exact (totalDegree_add _ _).trans (by
        simpa only [weight,totalDegree_one,zero_le,max_eq_right] using (approx_degree_below d r R k hd hr hR hrk hkn _ hA c hcd))
    have hs := (select_spec hn (weight r (Circ.and cs)) k (repetitions d r R (Circ.and cs)) (weight_pos r hr _) hwk hkn _ hchildren).2
    have he : err d r R k (Circ.and cs) =
        (cs.map (fun c => 1+approx d r R k c)).prod+
          select (weight r (Circ.and cs)) k (repetitions d r R (Circ.and cs)) (cs.map (fun c => 1+approx d r R k c)) := by
      unfold err
      rw [approx,nodeRaw]
      generalize select (weight r (Circ.and cs)) k (repetitions d r R (Circ.and cs)) (cs.map (fun c => 1+approx d r R k c)) = a
      generalize (cs.map (fun c => 1+approx d r R k c)).prod = b
      calc
        (1+a)+(1+b) = (1+1)+(b+a) := by ring
        _ = b+a := by rw [CharTwo.add_self_eq_zero,zero_add]
    rw [he]
    exact hs.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (rate_le d r R k hd hr _ hnode hA))) (Nat.cast_nonneg _))
  | or cs =>
    have hnode : 1 ≤ (Circ.or cs).depth := by simp [Circ.depth]
    have hwk : weight r (Circ.or cs) ≤ k := (Nat.pow_le_pow_right hr (by omega)).trans hrk
    have hchildren : ∀ p ∈ cs.map (fun c => approx d r R k c), p.totalDegree ≤ weight r (Circ.or cs) := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      exact approx_degree_below d r R k hd hr hR hrk hkn _ hA c
        (by simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc))
    have hs := (select_spec hn (weight r (Circ.or cs)) k (repetitions d r R (Circ.or cs)) (weight_pos r hr _) hwk hkn _ hchildren).2
    have he : err d r R k (Circ.or cs) = (cs.map (fun c => approx d r R k c)).prod+
        select (weight r (Circ.or cs)) k (repetitions d r R (Circ.or cs)) (cs.map (fun c => approx d r R k c)) := by
      unfold err
      rw [approx,nodeRaw,add_comm]
    rw [he]
    exact hs.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (rate_le d r R k hd hr _ hnode hA))) (Nat.cast_nonneg _))

end SemAC02.CircuitApproximants
end

section
-- Solutions.CircuitSubcircuits

namespace SemAC02.CircuitSubcircuits

open CircuitApproximants Classical

theorem mem_children_union {n : ℕ} (cs : List (Circ (Fin n))) (B : Circ (Fin n)) :
    B ∈ (cs.map Circ.subcircuits).foldr (· ∪ ·) ∅ ↔ ∃ c ∈ cs, B ∈ c.subcircuits := by
  classical
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.foldr_cons,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨c',hc',hB⟩)
      · exact ⟨c,Or.inl rfl,h⟩
      · exact ⟨c',Or.inr hc',hB⟩
    · rintro ⟨c',(rfl | hc'),hB⟩
      · exact Or.inl hB
      · exact Or.inr ⟨c',hc',hB⟩

theorem node_properties {n : ℕ} (A : Circ (Fin n)) (cs : List (Circ (Fin n)))
    (hroot : A.subcircuits = insert A ((cs.map Circ.subcircuits).foldr (· ∪ ·) ∅))
    (hdepth : ∀ c ∈ cs, c.depth < A.depth)
    (ih : ∀ c ∈ cs, ∀ B ∈ c.subcircuits, B.depth ≤ c.depth ∧ B.subcircuits ⊆ c.subcircuits) :
    ∀ B ∈ A.subcircuits, B.depth ≤ A.depth ∧ B.subcircuits ⊆ A.subcircuits := by
  classical
  intro B hB
  rw [hroot,Finset.mem_insert] at hB
  rcases hB with rfl | hB
  · exact ⟨le_rfl,Finset.Subset.refl _⟩
  obtain ⟨c,hc,hBc⟩ := (mem_children_union cs B).mp hB
  obtain ⟨hBd,hBs⟩ := ih c hc B hBc
  refine ⟨hBd.trans (hdepth c hc).le,hBs.trans ?_⟩
  intro C hC
  rw [hroot]
  exact Finset.mem_insert_of_mem ((mem_children_union cs C).mpr ⟨c,hc,hC⟩)

theorem properties {n : ℕ} (A : Circ (Fin n)) :
    ∀ B ∈ A.subcircuits, B.depth ≤ A.depth ∧ B.subcircuits ⊆ A.subcircuits := by
  classical
  induction A using (measure (fun A : Circ (Fin n) => A.depth)).wf.induction with
  | h A ih =>
    cases A with
    | const b =>
      intro B hB
      have he : B = Circ.const b := by simpa only [Circ.subcircuits,Finset.mem_singleton] using hB
      subst B
      exact ⟨le_rfl,Finset.Subset.refl _⟩
    | lit v b =>
      intro B hB
      have he : B = Circ.lit v b := by simpa only [Circ.subcircuits,Finset.mem_singleton] using hB
      subst B
      exact ⟨le_rfl,Finset.Subset.refl _⟩
    | and cs =>
      apply node_properties (Circ.and cs) cs (by rw [Circ.subcircuits])
      · exact fun c hc => (by simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc))
      · intro c hc
        have hcd : c.depth < (Circ.and cs).depth := by
          simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
        exact ih c hcd
    | or cs =>
      apply node_properties (Circ.or cs) cs (by rw [Circ.subcircuits])
      · exact fun c hc => (by simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc))
      · intro c hc
        have hcd : c.depth < (Circ.or cs).depth := by
          simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
        exact ih c hcd
    | xor cs =>
      apply node_properties (Circ.xor cs) cs (by rw [Circ.subcircuits])
      · exact fun c hc => (by simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc))
      · intro c hc
        have hcd : c.depth < (Circ.xor cs).depth := by
          simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
        exact ih c hcd

theorem self_mem {n : ℕ} (A : Circ (Fin n)) : A ∈ A.subcircuits := by
  classical
  cases A <;> simp only [Circ.subcircuits,Finset.mem_insert,Finset.mem_singleton,true_or]

theorem child_subset {n : ℕ} (A : Circ (Fin n)) (cs : List (Circ (Fin n)))
    (hroot : A.subcircuits = insert A ((cs.map Circ.subcircuits).foldr (· ∪ ·) ∅))
    (c : Circ (Fin n)) (hc : c ∈ cs) : c.subcircuits ⊆ A.subcircuits := by
  intro B hB
  rw [hroot]
  exact Finset.mem_insert_of_mem ((mem_children_union cs B).mpr ⟨c,hc,hB⟩)

end SemAC02.CircuitSubcircuits
end

section
-- Solutions.CircuitSemantics

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra

namespace SemAC02.CircuitSemantics

theorem arithmetic_and (bs : List Bool) :
    1 + (bs.map (fun b => 1 + (if b then 0 else 1 : ZMod 2))).prod =
      if bs.all id then 0 else 1 := by
  induction bs with
  | nil => simp [CharTwo.add_self_eq_zero]
  | cons b bs ih =>
    cases b <;> simp only [List.map_cons, List.prod_cons, List.all_cons, id_eq,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      CharTwo.add_self_eq_zero, zero_mul, add_zero, one_mul] at *
    exact ih

theorem arithmetic_or (bs : List Bool) :
    (bs.map (fun b : Bool => (if b then 0 else 1 : ZMod 2))).prod =
      if bs.any id then 0 else 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp [ih]

theorem arithmetic_xor (bs : List Bool) :
    1 + (bs.map (fun b => 1 + (if b then 0 else 1 : ZMod 2))).sum =
      if bs.foldr Bool.xor false then 0 else 1 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases h : bs.foldr Bool.xor false <;> cases b <;>
      simp [h, List.map_cons, List.sum_cons, CharTwo.add_self_eq_zero] at ih ⊢ <;> simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using ih

theorem arithRaw_eval {V : Type} (A : Circ V) (X : V → Bool) :
    eval (toF2 X) (arithRaw A) = if A.eval X then 0 else 1 := by
  cases A with
  | const b => cases b <;> simp [arithRaw, Circ.eval]
  | lit v b => cases b <;> cases h : X v <;> simp [arithRaw, Circ.eval, toF2, h, CharTwo.add_self_eq_zero]
  | and cs =>
    simp only [arithRaw, map_add, map_one, map_list_prod, List.map_map, Function.comp_def]
    have he : cs.map (fun c => 1 + eval (toF2 X) (arithRaw c)) =
        (cs.map (fun c => c.eval X)).map (fun b => 1 + (if b then 0 else 1 : ZMod 2)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro c hc
      rw [arithRaw_eval c X]
      rfl
    rw [he, arithmetic_and]
    simp only [Circ.eval]
  | or cs =>
    simp only [arithRaw, map_list_prod, List.map_map, Function.comp_def]
    have he : cs.map (fun c => eval (toF2 X) (arithRaw c)) =
        (cs.map (fun c => c.eval X)).map (fun b : Bool => (if b then 0 else 1 : ZMod 2)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro c hc
      rw [arithRaw_eval c X]
      rfl
    rw [he, arithmetic_or]
    simp only [Circ.eval]
  | xor cs =>
    simp only [arithRaw, map_add, map_one, map_list_sum, List.map_map, Function.comp_def]
    have he : cs.map (fun c => 1 + eval (toF2 X) (arithRaw c)) =
        (cs.map (fun c => c.eval X)).map (fun b => 1 + (if b then 0 else 1 : ZMod 2)) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro c hc
      rw [arithRaw_eval c X]
      rfl
    rw [he, arithmetic_xor]
    simp only [Circ.eval]
termination_by A
decreasing_by all_goals simp_wf; have := List.sizeOf_lt_of_mem hc; omega

@[simp] theorem arith_eval {V : Type} (A : Circ V) (X : V → Bool) :
    eval (toF2 X) (arith A) = if A.eval X then 0 else 1 := by
  rw [arith, eval_ml, arithRaw_eval]

theorem eval_rename {V W : Type} (A : Circ V) (f : V → W) (X : W → Bool) :
    (A.rename f).eval X = A.eval (fun v => X (f v)) := by
  cases A with
  | const b => simp [Circ.rename, Circ.flip, Circ.eval]
  | lit v b => simp [Circ.rename, Circ.eval]
  | and cs =>
    simp only [Circ.rename, Circ.eval, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    exact eval_rename c f X
  | or cs =>
    simp only [Circ.rename, Circ.eval, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    exact eval_rename c f X
  | xor cs =>
    simp only [Circ.rename, Circ.eval, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    exact eval_rename c f X

termination_by A
decreasing_by all_goals simp_wf; have := List.sizeOf_lt_of_mem hc; omega

theorem eval_flip {V : Type} (A : Circ V) (X : V → Bool) :
    A.flip.eval X = A.eval (fun v => !X v) := by
  cases A with
  | const b => simp [Circ.rename, Circ.flip, Circ.eval]
  | lit v b => cases b <;> simp [Circ.flip, Circ.eval]
  | and cs =>
    simp only [Circ.flip, Circ.eval, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    exact eval_flip c X
  | or cs =>
    simp only [Circ.flip, Circ.eval, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    exact eval_flip c X
  | xor cs =>
    simp only [Circ.flip, Circ.eval, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    exact eval_flip c X

termination_by A
decreasing_by all_goals simp_wf; have := List.sizeOf_lt_of_mem hc; omega

theorem eval_orChildren {V : Type} (A : Circ V) (X : V → Bool) :
    (A.orChildren.map (fun c => c.eval X)).any id = A.eval X := by
  cases A <;> simp [Circ.orChildren, Circ.eval]

theorem eval_andChildren {V : Type} (A : Circ V) (X : V → Bool) :
    (A.andChildren.map (fun c => c.eval X)).all id = A.eval X := by
  cases A <;> simp [Circ.andChildren, Circ.eval]

theorem eval_liftAxiom {n m : ℕ} (g : Circ (Fin m))
    (C : LiftSAParity.Clause (Fin n))
    (α : Fin n × Bool → Fin g.andChildren.length) (X : Fin n × Fin m → Bool) :
    (liftAxiom g C α).eval X = true ↔
      ∃ l ∈ C, (gadgetH g l.2 (α l)).eval (fun j => X (l.1, j)) = true := by
  classical
  simp only [liftAxiom, Circ.eval, List.map_flatMap, List.any_flatMap]
  simp only [List.map_map, Function.comp_def, eval_rename]
  simp only [eval_orChildren, List.any_eq_true, Finset.mem_toList]


end SemAC02.CircuitSemantics
end

section
-- Solutions.CircuitApproximationAgreement

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra
open SemAC02.BooleanFunctionPolynomials SemAC02.CircuitSubcircuits

namespace SemAC02.CircuitApproximants

theorem eval_agreement {n : ℕ} (d r R k : ℕ) (x : Fin n → Bool) (A : Circ (Fin n))
    (herr : ∀ B ∈ A.subcircuits, eval (toF2 x) (err d r R k B) = 0) :
    eval (toF2 x) (approx d r R k A) = eval (toF2 x) (arithRaw A) := by
  have hall : ∀ A : Circ (Fin n),
      (∀ B ∈ A.subcircuits, eval (toF2 x) (err d r R k B) = 0) →
      eval (toF2 x) (approx d r R k A) = eval (toF2 x) (arithRaw A) := by
    intro A
    induction A using (measure (fun A : Circ (Fin n) => A.depth)).wf.induction with
    | h A ih =>
      intro herr
      have hlocal := herr A (self_mem A)
      unfold err at hlocal
      rw [map_add] at hlocal
      have he : eval (toF2 x) (approx d r R k A) = eval (toF2 x) (nodeRaw d r R k A) := by
        apply add_right_cancel (b := eval (toF2 x) (nodeRaw d r R k A))
        rw [CharTwo.add_self_eq_zero]
        exact hlocal
      cases A with
      | const b => exact he
      | lit v b => exact he
      | and cs =>
        have hc : ∀ c ∈ cs, eval (toF2 x) (approx d r R k c) = eval (toF2 x) (arithRaw c) := by
          intro c hc
          have hcd : c.depth < (Circ.and cs).depth := by
            simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
          exact ih c hcd (fun B hB => herr B (child_subset (Circ.and cs) cs (by rw [Circ.subcircuits]) c hc hB))
        rw [he]
        simp only [nodeRaw,arithRaw,map_add,map_one,map_list_prod,List.map_map,Function.comp_def]
        congr 2
        apply List.map_congr_left
        intro c hcs
        rw [hc c hcs]
      | or cs =>
        have hc : ∀ c ∈ cs, eval (toF2 x) (approx d r R k c) = eval (toF2 x) (arithRaw c) := by
          intro c hc
          have hcd : c.depth < (Circ.or cs).depth := by
            simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
          exact ih c hcd (fun B hB => herr B (child_subset (Circ.or cs) cs (by rw [Circ.subcircuits]) c hc hB))
        rw [he]
        simp only [nodeRaw,arithRaw,map_list_prod,List.map_map,Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro c hcs
        exact hc c hcs
      | xor cs =>
        have hc : ∀ c ∈ cs, eval (toF2 x) (approx d r R k c) = eval (toF2 x) (arithRaw c) := by
          intro c hc
          have hcd : c.depth < (Circ.xor cs).depth := by
            simpa only [Circ.depth] using Nat.lt_one_add_iff.mpr (depth_mem_le cs c hc)
          exact ih c hcd (fun B hB => herr B (child_subset (Circ.xor cs) cs (by rw [Circ.subcircuits]) c hc hB))
        rw [he]
        simp only [nodeRaw,arithRaw,map_add,map_one,map_list_sum,List.map_map,Function.comp_def]
        congr 2
        apply List.map_congr_left
        intro c hcs
        rw [hc c hcs]
  exact hall A herr

theorem multiplied_agreement {n : ℕ} (d r R k : ℕ) (A : Circ (Fin n))
    (f : MvPolynomial (Fin n) (ZMod 2))
    (herr : ∀ B ∈ A.subcircuits, mulML f (err d r R k B) = 0) :
    mulML f (approx d r R k A) = mulML f (arith A) := by
  apply multilinear_ext_bool (ml_multilinear _) (ml_multilinear _)
  intro x
  simp only [mulML,LinearMap.comp_apply,LinearMap.mulLeft_apply,eval_ml,map_mul,arith]
  by_cases hf : eval (toF2 x) f = 0
  · simp [hf]
  have he : eval (toF2 x) (approx d r R k A) = eval (toF2 x) (arithRaw A) := by
    apply eval_agreement d r R k x A
    intro B hB
    have hb := congrArg (eval (toF2 x)) (herr B hB)
    simp only [mulML,LinearMap.comp_apply,LinearMap.mulLeft_apply,eval_ml,map_mul,map_zero] at hb
    exact (mul_eq_zero.mp hb).resolve_left hf
  rw [he]

end SemAC02.CircuitApproximants
end

section
-- Solutions.FiniteKernelIntersection

open Module

namespace ProofComplexity.FiniteKernelIntersection

theorem dimension_bound {K M N ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (B : Submodule K M) [Module.Finite K B]
    (E : Finset ι) (f : ι → M →ₗ[K] N) :
    finrank K B ≤ finrank K (B ⊓ ⨅ e ∈ E, (f e).ker : Submodule K M) + ∑ e ∈ E, finrank K (B.map (f e)) := by
  classical
  let L := LinearMap.pi (fun e : E => ((f e.1).domRestrict B).rangeRestrict)
  have hker : L.ker.map B.subtype = B ⊓ ⨅ e ∈ E, (f e).ker := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      refine ⟨b.2,?_⟩
      apply (Submodule.mem_iInf (fun e => ⨅ _ : e ∈ E, (f e).ker)).mpr
      intro e
      apply (Submodule.mem_iInf (fun _ : e ∈ E => (f e).ker)).mpr
      intro he
      have hzero : L b = 0 := hb
      have hezero := congrFun hzero (⟨e,he⟩ : E)
      exact congrArg Subtype.val hezero
    · rintro ⟨hxB,hxE⟩
      refine ⟨⟨x,hxB⟩,?_,rfl⟩
      change L ⟨x,hxB⟩ = 0
      funext e
      apply Subtype.ext
      change f e.1 x = 0
      have hx1 := (Submodule.mem_iInf (fun e => ⨅ _ : e ∈ E, (f e).ker)).mp hxE e.1
      exact (Submodule.mem_iInf (fun _ : e.1 ∈ E => (f e.1).ker)).mp hx1 e.2
  have hdimker : finrank K L.ker = finrank K (B ⊓ ⨅ e ∈ E, (f e).ker : Submodule K M) := by
    rw [← hker, Submodule.finrank_map_subtype_eq]
  have hdimtarget : finrank K ((e : E) → LinearMap.range ((f e.1).domRestrict B)) =
      ∑ e ∈ E, finrank K (B.map (f e)) := by
    rw [Module.finrank_pi_fintype]
    calc
      (∑ e : E, finrank K ((f e.1).domRestrict B).range) = ∑ e : E, finrank K (B.map (f e.1)) := by
        apply Finset.sum_congr rfl
        intro e _
        exact congrArg (fun S : Submodule K N => finrank K S) (LinearMap.range_domRestrict B (f e.1))
      _ = ∑ e ∈ E, finrank K (B.map (f e)) := Finset.sum_coe_sort E (fun e => finrank K (B.map (f e)))
  have hnull := L.finrank_range_add_finrank_ker
  have hrange : finrank K L.range ≤ finrank K ((e : E) → LinearMap.range ((f e.1).domRestrict B)) :=
    Submodule.finrank_le _
  rw [hdimtarget] at hrange
  rw [hdimker] at hnull
  omega

end ProofComplexity.FiniteKernelIntersection
end

section
-- Solutions.CommonAnnihilator
namespace SemAC02.CommonAnnihilator

open Classical in
/-- **Lemma 4.13 (AC0[2]-Frege approximation with a common annihilator)** (Alekseev–Gryaznov–Itsykson–Pitassi–Robere–Tzameret, *Hard Instances for Strong Semantic Proof
Systems*, manuscript (STOC 2027 submission),
Lemma 4.13, p.34): let `d ≥ 2`, and let `F` be a family of AC0[2] circuits of depth at most `d`.
Let `Γ` be the set of distinct rooted subcircuits of circuits in `F`. Choose integers
`r, R ≥ 1`, and set `q = R r^{d−1}` and `α_j = H_n(k − r^{j−1})/(2H_n(k))` for each `j ∈ [d]`.
Assume `r^{d−1} ≤ k ≤ n`. There exist polynomial approximations `p_A` for each `A ∈ Γ` and a
family `Err` of at most `|Γ|` approximation error polynomials with the following properties.

* The degree of `p_A` is at most `r^j` when `A` has depth `j < d`, and it is at most `q` when
  the depth of `A` is exactly `d`.
* Let `𝒜 = {f ∈ B_n^{≤k} : f err = 0 for every err ∈ Err}`. Then
  `λ := dim(𝒜) ≥ (1 − δ) H_n(k)` (7), where `δ = |Γ| exp(−min{r α_{d−1}, R α_d})`.
* Every `f ∈ 𝒜` satisfies `f p_A = f⟦A⟧` for every `A ∈ Γ`.

**Formalization Note** `Γ = F.biUnion subcircuits` (distinct subterms). Products are in `B_n`
(`mulML`); degree of `p_A` is the total degree of a representative. `α_{d−1}` uses
`r^{(d−1)−1} = r^{d−2}`. All subtractions `k − r^{j−1}` are exact since `r^{j−1} ≤ r^{d−1} ≤ k`. -/
theorem common_annihilator {n : ℕ} (d : ℕ) (hd : 2 ≤ d) (F : Finset (Circ (Fin n)))
    (hF : ∀ A ∈ F, A.depth ≤ d) (r R k : ℕ) (hr : 1 ≤ r) (hR : 1 ≤ R) (hrk : r ^ (d - 1) ≤ k)
    (hkn : k ≤ n) :
    ∃ (p : Circ (Fin n) → MvPolynomial (Fin n) (ZMod 2))
      (Err : Finset (MvPolynomial (Fin n) (ZMod 2))),
      Err.card ≤ (F.biUnion Circ.subcircuits).card ∧
      (∀ A ∈ F.biUnion Circ.subcircuits, A.depth < d → (p A).totalDegree ≤ r ^ A.depth) ∧
      (∀ A ∈ F.biUnion Circ.subcircuits, A.depth = d → (p A).totalDegree ≤ R * r ^ (d - 1)) ∧
      (1 - ((F.biUnion Circ.subcircuits).card : ℝ) *
          Real.exp (-(min ((r : ℝ) * ((Hn n (k - r ^ (d - 2)) : ℝ) / (2 * (Hn n k : ℝ))))
            ((R : ℝ) * ((Hn n (k - r ^ (d - 1)) : ℝ) / (2 * (Hn n k : ℝ))))))) * (Hn n k : ℝ) ≤
        (Module.finrank (ZMod 2)
          (Ble (Fin n) k ⊓ ⨅ e ∈ Err, LinearMap.ker (mulML e) :
            Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) : ℝ) ∧
      ∀ f ∈ (Ble (Fin n) k ⊓ ⨅ e ∈ Err, LinearMap.ker (mulML e) :
          Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))),
        ∀ A ∈ F.biUnion Circ.subcircuits, mulML f (p A) = mulML f (arith A)  := by
  classical
  let Γ := F.biUnion Circ.subcircuits
  let p := CircuitApproximants.approx (n := n) d r R k
  let Err := Γ.image (CircuitApproximants.err d r R k)
  have hΓdepth : ∀ A ∈ Γ, A.depth ≤ d := by
    intro A hA
    obtain ⟨B,hB,hAB⟩ := Finset.mem_biUnion.mp hA
    exact (CircuitSubcircuits.properties B A hAB).1.trans (hF B hB)
  have hΓclosed : ∀ A ∈ Γ, A.subcircuits ⊆ Γ := by
    intro A hA B hBA
    obtain ⟨C,hC,hAC⟩ := Finset.mem_biUnion.mp hA
    exact Finset.mem_biUnion.mpr ⟨C,hC,(CircuitSubcircuits.properties C A hAC).2 hBA⟩
  have hErr : Err.card ≤ Γ.card := Finset.card_image_le
  refine ⟨p,Err,hErr,?_,?_,?_,?_⟩
  · intro A hA hdepth
    have hp := CircuitApproximants.approx_degree d r R k hd hr hR hrk hkn A (hΓdepth A hA)
    simpa only [if_neg (ne_of_lt hdepth)] using hp
  · intro A hA hdepth
    have hp := CircuitApproximants.approx_degree d r R k hd hr hR hrk hkn A (hΓdepth A hA)
    simpa only [if_pos hdepth] using hp
  · let θ := CircuitApproximants.theta n d r R k
    let A : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) :=
      Ble (Fin n) k ⊓ ⨅ e ∈ Err, LinearMap.ker (mulML e)
    let C : ℝ := (Hn n k : ℝ)*Real.exp (-θ)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hdim := ProofComplexity.FiniteKernelIntersection.dimension_bound (Ble (Fin n) k) Err (fun e => mulML e)
    rw [BooleanDimension.finrank_Ble] at hdim
    have hdimR : (Hn n k : ℝ) ≤ (Module.finrank (ZMod 2) A : ℝ)+
        ∑ e ∈ Err, (Module.finrank (ZMod 2) (multSpace e k) : ℝ) := by
      exact_mod_cast hdim
    have hsum : (∑ e ∈ Err, (Module.finrank (ZMod 2) (multSpace e k) : ℝ)) ≤ (Γ.card : ℝ)*C := by
      calc
        _ ≤ ∑ _e ∈ Err, C := by
          apply Finset.sum_le_sum
          intro e he
          obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp he
          exact CircuitApproximants.err_rank d r R k hd hr hR hrk hkn B (hΓdepth B hB)
        _ = (Err.card : ℝ)*C := by simp
        _ ≤ (Γ.card : ℝ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hErr) hC
    change (1-(Γ.card : ℝ)*Real.exp (-θ))*(Hn n k : ℝ) ≤ (Module.finrank (ZMod 2) A : ℝ)
    dsimp [C] at hsum
    nlinarith
  · intro f hf A hA
    apply CircuitApproximants.multiplied_agreement d r R k A f
    intro B hB
    have hBΓ := hΓclosed A hA hB
    have he : CircuitApproximants.err d r R k B ∈ Err := Finset.mem_image.mpr ⟨B,hBΓ,rfl⟩
    have hz := (Submodule.mem_iInf (fun e => ⨅ _ : e ∈ Err, LinearMap.ker (mulML e))).mp hf.2
      (CircuitApproximants.err d r R k B)
    have hz' := (Submodule.mem_iInf (fun _ : CircuitApproximants.err d r R k B ∈ Err =>
      LinearMap.ker (mulML (CircuitApproximants.err d r R k B)))).mp hz he
    change mulML f (CircuitApproximants.err d r R k B) = 0
    change mulML (CircuitApproximants.err d r R k B) f = 0 at hz'
    simpa only [mulML,LinearMap.comp_apply,LinearMap.mulLeft_apply,mul_comm] using hz'


end SemAC02.CommonAnnihilator
end

section
-- Solutions.CommonAnnihilatorSolution
open SemAC02

open Classical in
/-- **Lemma 4.13 (AC0[2]-Frege approximation with a common annihilator)** (Alekseev–Gryaznov–Itsykson–Pitassi–Robere–Tzameret, *Hard Instances for Strong Semantic Proof
Systems*, manuscript (STOC 2027 submission),
Lemma 4.13, p.34): let `d ≥ 2`, and let `F` be a family of AC0[2] circuits of depth at most `d`.
Let `Γ` be the set of distinct rooted subcircuits of circuits in `F`. Choose integers
`r, R ≥ 1`, and set `q = R r^{d−1}` and `α_j = H_n(k − r^{j−1})/(2H_n(k))` for each `j ∈ [d]`.
Assume `r^{d−1} ≤ k ≤ n`. There exist polynomial approximations `p_A` for each `A ∈ Γ` and a
family `Err` of at most `|Γ|` approximation error polynomials with the following properties.

* The degree of `p_A` is at most `r^j` when `A` has depth `j < d`, and it is at most `q` when
  the depth of `A` is exactly `d`.
* Let `𝒜 = {f ∈ B_n^{≤k} : f err = 0 for every err ∈ Err}`. Then
  `λ := dim(𝒜) ≥ (1 − δ) H_n(k)` (7), where `δ = |Γ| exp(−min{r α_{d−1}, R α_d})`.
* Every `f ∈ 𝒜` satisfies `f p_A = f⟦A⟧` for every `A ∈ Γ`.

**Formalization Note** `Γ = F.biUnion subcircuits` (distinct subterms). Products are in `B_n`
(`mulML`); degree of `p_A` is the total degree of a representative. `α_{d−1}` uses
`r^{(d−1)−1} = r^{d−2}`. All subtractions `k − r^{j−1}` are exact since `r^{j−1} ≤ r^{d−1} ≤ k`. -/
theorem solution {n : ℕ} (d : ℕ) (hd : 2 ≤ d) (F : Finset (Circ (Fin n)))
    (hF : ∀ A ∈ F, A.depth ≤ d) (r R k : ℕ) (hr : 1 ≤ r) (hR : 1 ≤ R) (hrk : r ^ (d - 1) ≤ k)
    (hkn : k ≤ n) :
    ∃ (p : Circ (Fin n) → MvPolynomial (Fin n) (ZMod 2))
      (Err : Finset (MvPolynomial (Fin n) (ZMod 2))),
      Err.card ≤ (F.biUnion Circ.subcircuits).card ∧
      (∀ A ∈ F.biUnion Circ.subcircuits, A.depth < d → (p A).totalDegree ≤ r ^ A.depth) ∧
      (∀ A ∈ F.biUnion Circ.subcircuits, A.depth = d → (p A).totalDegree ≤ R * r ^ (d - 1)) ∧
      (1 - ((F.biUnion Circ.subcircuits).card : ℝ) *
          Real.exp (-(min ((r : ℝ) * ((Hn n (k - r ^ (d - 2)) : ℝ) / (2 * (Hn n k : ℝ))))
            ((R : ℝ) * ((Hn n (k - r ^ (d - 1)) : ℝ) / (2 * (Hn n k : ℝ))))))) * (Hn n k : ℝ) ≤
        (Module.finrank (ZMod 2)
          (Ble (Fin n) k ⊓ ⨅ e ∈ Err, LinearMap.ker (mulML e) :
            Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) : ℝ) ∧
      ∀ f ∈ (Ble (Fin n) k ⊓ ⨅ e ∈ Err, LinearMap.ker (mulML e) :
          Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))),
        ∀ A ∈ F.biUnion Circ.subcircuits, mulML f (p A) = mulML f (arith A) := by
  exact CommonAnnihilator.common_annihilator d hd F hF r R k hr hR hrk hkn


end
