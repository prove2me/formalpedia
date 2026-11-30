-- Prove2me | solution 1 for AC02Frege.Supplement.theorem_3_14
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-11-18T06:26:46.448182+00:00
-- url     : https://prove2.me/submissions/beaeaf99-c201-4692-9a57-e6886c20bf1e

import Definitions.hex_41.hex_70.Def_AC02Frege_Supplement_admissible
import Definitions.hex_e3.hex_e2.Def_AC02Frege_ML
import Definitions.hex_fa.hex_59.Def_AC02Frege_lift
import Definitions.hex_df.hex_98.Def_SemAC02_multiplierSpace
import Definitions.hex_2b.hex_82.Def_AC02Frege_PC
import Definitions.hex_52.hex_6a.Def_SemAC02_Ble
import Mathlib
import Definitions.hex_16.hex_5c.Def_AC02Frege_rankCounts
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Theorems.hex_fb.hex_4e.Thm_AC02Frege_theorem_A_5_pang_matrix_lemma
import Definitions.hex_fb.hex_bc.Def_AC02Frege_approximants
import Definitions.hex_ad.hex_1b.Def_AC02Frege_Supplement_ResPC
import Definitions.hex_81.hex_d6.Def_AC02Frege_majorityExpansion

section
-- Inlined Solutions.BooleanAlgebra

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
-- Inlined Solutions.MajorityFoundation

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
-- Inlined Solutions.BooleanBasis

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
-- Inlined Solutions.BooleanFlip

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
-- Inlined Solutions.BooleanRestrictions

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
-- Inlined Solutions.BooleanCoordinates

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanBasis AC02Frege.BooleanRestrictions

namespace ProofComplexity.BooleanCoordinates

theorem all_monomials_span (V : Type) :
    Submodule.span (ZMod 2) (Set.range (fun S : Finset V => xMon S)) =
      restrictDegree V (ZMod 2) 1 := by
  have heq : monomialSpan (fun _S : Finset V => True) = restrictDegree V (ZMod 2) 1 := by
    ext p
    simp only [mem_monomialSpan_iff, mem_restrictDegree]
    simp only [and_true, implies_true]
    rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro p ⟨S, rfl⟩
    exact (mem_restrictDegree V _ 1).mpr (xMon_multilinear S)
  · rw [← heq]
    apply Submodule.span_le.mpr
    rintro p ⟨S, _, rfl⟩
    exact Submodule.subset_span ⟨S, rfl⟩

noncomputable def booleanBasis (V : Type) :
    Basis (Finset V) (ZMod 2) (restrictDegree V (ZMod 2) 1) :=
  (Basis.span xMon_linearIndependent).map (LinearEquiv.ofEq _ _ (all_monomials_span V))

@[simp] theorem booleanBasis_coe (V : Type) (S : Finset V) :
    ((booleanBasis V S : restrictDegree V (ZMod 2) 1) : MvPolynomial V (ZMod 2)) = xMon S := by
  simp only [booleanBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  exact Basis.coe_span_apply _ _

noncomputable def monoPoly {V : Type} [Fintype V] (c : Finset V → ZMod 2) :
    MvPolynomial V (ZMod 2) :=
  ((booleanBasis V).equivFun.symm c).1

noncomputable def monoCoeffs {V : Type} [Fintype V] (p : MvPolynomial V (ZMod 2)) :
    Finset V → ZMod 2 :=
  (booleanBasis V).equivFun ⟨ML p, (mem_restrictDegree V _ 1).mpr (ml_multilinear p)⟩

theorem monoPoly_multilinear {V : Type} [Fintype V] (c : Finset V → ZMod 2) :
    IsMultilinear (monoPoly c) :=
  (mem_restrictDegree V _ 1).mp ((booleanBasis V).equivFun.symm c).2

theorem monoPoly_coeffs {V : Type} [Fintype V] (p : MvPolynomial V (ZMod 2)) :
    monoPoly (monoCoeffs p) = ML p := by
  exact congrArg Subtype.val ((booleanBasis V).equivFun.symm_apply_apply _)

theorem monoCoeffs_poly {V : Type} [Fintype V] (c : Finset V → ZMod 2) :
    monoCoeffs (monoPoly c) = c := by
  have hsub : (⟨ML (monoPoly c), (mem_restrictDegree V _ 1).mpr
      (ml_multilinear (monoPoly c))⟩ : restrictDegree V (ZMod 2) 1) =
      (booleanBasis V).equivFun.symm c := by
    apply Subtype.ext
    exact ml_of_multilinear _ (monoPoly_multilinear c)
  exact (congrArg (booleanBasis V).equivFun hsub).trans
    ((booleanBasis V).equivFun.apply_symm_apply c)

theorem monoPoly_sum {V : Type} [Fintype V] (c : Finset V → ZMod 2) :
    monoPoly c = ∑ S : Finset V, c S • xMon S := by
  classical
  have h := (booleanBasis V).equivFun_symm_apply c
  have hv := congrArg (fun p : restrictDegree V (ZMod 2) 1 => (p : MvPolynomial V (ZMod 2))) h
  simpa only [monoPoly, Submodule.coe_sum, Submodule.coe_smul, booleanBasis_coe] using hv

theorem monoCoeffs_sum {V : Type} [Fintype V] (p : MvPolynomial V (ZMod 2))
    (hp : IsMultilinear p) : p = ∑ S : Finset V, monoCoeffs p S • xMon S := by
  rw [← monoPoly_sum, monoPoly_coeffs, ml_of_multilinear p hp]

end ProofComplexity.BooleanCoordinates
end

section
-- Inlined Solutions.PCOperations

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
-- Inlined Solutions.BooleanPC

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
-- Inlined Solutions.RelativePC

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
-- Inlined Solutions.RelativePCPolynomialMultiplication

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
-- Inlined Solutions.BooleanLocality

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
-- Inlined Solutions.CommonBasis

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
-- Inlined Theorems.Thm_SemAC02_lemma_8_5_common_basis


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
-- Inlined Solutions.ProductFunctionBasis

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
-- Inlined Solutions.SemanticFibreBasis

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
-- Inlined Solutions.SemanticFibreCoordinates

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
-- Inlined Solutions.SemanticProductCoordinates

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
-- Inlined Solutions.SemanticCoordinateSpaces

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
-- Inlined Solutions.BooleanFunctionPolynomials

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
-- Inlined Solutions.SemanticMonomialLocality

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
-- Inlined Solutions.SemanticCoefficientControl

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
-- Inlined Solutions.SemanticCoefficientPolynomials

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
-- Inlined Solutions.RelativeSpaceAlgebra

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
-- Inlined Solutions.BooleanDimension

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
-- Inlined Solutions.MultiplierSupportCount

set_option maxHeartbeats 1000000

open Module MvPolynomial AC02Frege AC02Frege.BooleanAlgebra

namespace SemAC02.MultiplierSupportCount

abbrev MultiplierIndex {m : ℕ} (g : (Fin m → Bool) → Bool) (n k : ℕ) :=
  {S : Finset (Fin n × Fin m) // S.card ≤ k ∧ IsLnSupport g S}

theorem multiplier_span {m : ℕ} (g : (Fin m → Bool) → Bool) (n k : ℕ) :
    Submodule.span (ZMod 2) (Set.range (fun S : MultiplierIndex g n k => xMon S.1)) =
      multiplierSpace g n k := by
  unfold multiplierSpace
  congr 1
  ext p
  constructor
  · rintro ⟨S,rfl⟩
    exact ⟨S.1,S.2,rfl⟩
  · rintro ⟨S,hS,rfl⟩
    exact ⟨⟨S,hS⟩,rfl⟩

noncomputable def multiplierBasis {m : ℕ} (g : (Fin m → Bool) → Bool) (n k : ℕ) :
    Basis (MultiplierIndex g n k) (ZMod 2) (multiplierSpace g n k) :=
  (Basis.span (xMon_linearIndependent.comp (fun S : MultiplierIndex g n k => S.1) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (multiplier_span g n k))

instance finite_multiplierSpace {m : ℕ} (g : (Fin m → Bool) → Bool) (n k : ℕ) :
    Module.Finite (ZMod 2) (multiplierSpace g n k) := Module.Finite.of_basis (multiplierBasis g n k)

theorem finrank_multiplier {m : ℕ} (g : (Fin m → Bool) → Bool) (n k : ℕ) :
    finrank (ZMod 2) (multiplierSpace g n k) =
      (Finset.univ.filter (fun S : Finset (Fin n × Fin m) => S.card ≤ k ∧ IsLnSupport g S)).card := by
  rw [Module.finrank_eq_card_basis (multiplierBasis g n k)]
  exact Fintype.card_subtype _

abbrev LowIndex (V : Type) (k : ℕ) := {S : Finset V // S.card ≤ k}

def lowIndexEquiv (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :
    LowIndex V k ≃ (j : Fin (min k (Fintype.card V)+1)) × {S : Finset V // S.card = j.1} where
  toFun S := ⟨⟨S.1.card,by have := Finset.card_le_univ S.1; omega⟩,S.1,rfl⟩
  invFun T := ⟨T.2.1,by have := T.1.2; have := T.2.2; omega⟩
  left_inv S := by apply Subtype.ext; rfl
  right_inv T := by rcases T with ⟨⟨j,hj⟩,S,hS⟩; cases hS; rfl

theorem low_support_card (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :
    (Finset.univ.filter (fun S : Finset V => S.card ≤ k)).card = Hn (Fintype.card V) k := by
  rw [← Fintype.card_subtype,Fintype.card_congr (lowIndexEquiv V k),Fintype.card_sigma]
  simp only [Fintype.card_finset_len]
  exact Fin.sum_univ_eq_sum_range _ _

end SemAC02.MultiplierSupportCount
end

section
-- Inlined Solutions.BooleanDegreeBasis

open Module MvPolynomial AC02Frege AC02Frege.BooleanAlgebra

namespace SemAC02.BooleanDegreeBasis

abbrev DegreeIndex (V : Type) (K : ℕ) := {T : Finset V // T.card ≤ K}

theorem degree_span (V : Type) (K : ℕ) :
    Submodule.span (ZMod 2) (Set.range (fun T : DegreeIndex V K => xMon T.1)) = Ble V K := by
  unfold Ble
  congr 1
  ext p
  constructor
  · rintro ⟨T,rfl⟩; exact ⟨T.1,T.2,rfl⟩
  · rintro ⟨T,hT,rfl⟩; exact ⟨⟨T,hT⟩,rfl⟩

noncomputable def degreeBasis (V : Type) (K : ℕ) : Basis (DegreeIndex V K) (ZMod 2) (Ble V K) :=
  (Basis.span (xMon_linearIndependent.comp (fun T : DegreeIndex V K => T.1) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (degree_span V K))

instance finite_Ble (V : Type) [Fintype V] [DecidableEq V] (K : ℕ) : Module.Finite (ZMod 2) (Ble V K) :=
  Module.Finite.of_basis (degreeBasis V K)

theorem finrank_Ble (V : Type) [Fintype V] [DecidableEq V] (K : ℕ) :
    finrank (ZMod 2) (Ble V K) = Hn (Fintype.card V) K := by
  rw [Module.finrank_eq_card_basis (degreeBasis V K)]
  have he : Fintype.card (DegreeIndex V K) =
      (Finset.univ.filter (fun T : Finset V => T.card ≤ K)).card := Fintype.card_subtype _
  rw [he]
  exact MultiplierSupportCount.low_support_card V K

end SemAC02.BooleanDegreeBasis
end

section
-- Inlined Solutions.BooleanDegreeCounts

namespace AC02Frege.BooleanDegreeCounts

open Module

lemma monoCount_eq_Hn (N K : ℕ) : monoCount N K = SemAC02.Hn N K := by
  unfold monoCount SemAC02.Hn
  apply (Finset.sum_subset (show Finset.range (min K N+1) ⊆ Finset.range (K+1) by
    apply Finset.range_mono; omega) ?_).symm
  intro i hi hnot
  have hiK : i ≤ K := by have := Finset.mem_range.mp hi; omega
  have hiN : N < i := by
    simp only [Finset.mem_range] at hnot
    omega
  exact Nat.choose_eq_zero_of_lt hiN

lemma finrank_Ble {V : Type} [Fintype V] [DecidableEq V] (K : ℕ) :
    finrank (ZMod 2) (SemAC02.Ble V K) = monoCount (Fintype.card V) K := by
  rw [SemAC02.BooleanDegreeBasis.finrank_Ble,monoCount_eq_Hn]

lemma monoCount_mono (N : ℕ) {a b : ℕ} (hab : a ≤ b) : monoCount N a ≤ monoCount N b := by
  unfold monoCount
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)

end AC02Frege.BooleanDegreeCounts
end

section
-- Inlined Solutions.BooleanDegreeSpaces

open MvPolynomial AC02Frege AC02Frege.BooleanBasis

namespace SemAC02.BooleanDegreeSpaces

theorem mem_Ble_iff {V : Type} (D : ℕ) (p : MvPolynomial V (ZMod 2)) :
    p ∈ Ble V D ↔ IsMultilinear p ∧ p.totalDegree ≤ D := by
  have he : Ble V D = monomialSpan (fun A : Finset V => A.card ≤ D) := by
    unfold Ble monomialSpan
    congr 1
    ext q
    constructor
    · rintro ⟨A,hA,rfl⟩; exact ⟨A,hA,rfl⟩
    · rintro ⟨A,hA,rfl⟩; exact ⟨A,hA,rfl⟩
  rw [he,mem_light_iff]

end SemAC02.BooleanDegreeSpaces
end

section
-- Inlined Solutions.LinearMapFactorThrough

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace ProofComplexity.LinearMapFactorThrough

/-- A map that kills every relation killed by f extends to a linear map on f's codomain. -/
theorem exists_factor {K A W Z : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (f : A →ₗ[K] W) (g : A →ₗ[K] Z) (h : f.ker ≤ g.ker) :
    ∃ H : W →ₗ[K] Z, H.comp f = g := by
  let L := (f.ker.liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨H,hH⟩ := LinearMap.exists_extend L
  refine ⟨H,?_⟩
  ext x
  calc
    H (f x) = L (f.rangeRestrict x) := by
      have he : f.range.subtype (f.rangeRestrict x) = f x := rfl
      have hh := LinearMap.congr_fun hH (f.rangeRestrict x)
      rw [LinearMap.comp_apply,he] at hh
      exact hh
    _ = g x := by
      change (f.ker.liftQ g h) (f.quotKerEquivRange.symm ⟨f x,?_⟩) = g x
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl

end ProofComplexity.LinearMapFactorThrough
end

section
-- Inlined Solutions.AdmissibleQuotient

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.AdmissibleQuotient

open Module MvPolynomial AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip

noncomputable abbrev BoolSpace (n : ℕ) := restrictDegree (Fin n) (ZMod 2) 1

instance finite_BoolSpace (n : ℕ) : Module.Finite (ZMod 2) (BoolSpace n) :=
  Module.Finite.of_basis (ProofComplexity.BooleanCoordinates.booleanBasis (Fin n))

noncomputable def reduce (n : ℕ) : MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] BoolSpace n :=
  ML.codRestrict (BoolSpace n) (fun p => (mem_restrictDegree _ _ _).mpr (ml_multilinear p))

abbrev Quot {n : ℕ} (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) :=
  BoolSpace n ⧸ C.comap (BoolSpace n).subtype

noncomputable def remainder {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) :
    MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] Quot C :=
  (C.comap (BoolSpace n).subtype).mkQ.comp (reduce n)

lemma remainder_zero_iff {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (p : MvPolynomial (Fin n) (ZMod 2)) : remainder C p = 0 ↔ ML p ∈ C := by
  change (C.comap (BoolSpace n).subtype).mkQ (reduce n p) = 0 ↔ _
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  rfl

lemma remainder_congr {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (p q : MvPolynomial (Fin n) (ZMod 2)) (h : ML p = ML q) :
    remainder C p = remainder C q := by
  apply congrArg (C.comap (BoolSpace n).subtype).mkQ
  exact Subtype.ext h

@[simp] lemma remainder_ml {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (p : MvPolynomial (Fin n) (ZMod 2)) : remainder C (ML p) = remainder C p :=
  remainder_congr C _ _ (ml_idempotent p)

lemma remainder_mul_ml_left {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (p q : MvPolynomial (Fin n) (ZMod 2)) :
    remainder C (ML p * q) = remainder C (p * q) :=
  remainder_congr C _ _ (ml_mul_left p q)

lemma remainder_mul_ml_right {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (p q : MvPolynomial (Fin n) (ZMod 2)) :
    remainder C (p * ML q) = remainder C (p * q) :=
  remainder_congr C _ _ (ml_mul_right p q)

lemma ml_square {V : Type} [Finite V] (p : MvPolynomial V (ZMod 2)) : ML (p*p) = ML p := by
  apply multilinear_ext (ml_multilinear _) (ml_multilinear _)
  intro x
  rw [eval_ml, eval_ml, map_mul]
  simpa only [ZMod.card, pow_two] using FiniteField.pow_card (eval x p)

lemma remainder_square_mul {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (p u : MvPolynomial (Fin n) (ZMod 2)) :
    remainder C (p*u*u) = remainder C (p*u) := by
  calc
    _ = remainder C (p*(u*u)) := by congr 1; ring
    _ = remainder C (p*ML (u*u)) := (remainder_mul_ml_right C p (u*u)).symm
    _ = _ := by rw [ml_square, remainder_mul_ml_right]

lemma cast_budget {L r : ℕ} {D : ℕ∞} (h : ((L+r : ℕ) : ℕ∞) ≤ D)
    {a b : ℕ} (ha : a ≤ L) (hb : b ≤ r) : ((a+b : ℕ) : ℕ∞) ≤ D := by
  have hh : ((a+b : ℕ) : ℕ∞) ≤ ((L+r : ℕ) : ℕ∞) := by
    exact_mod_cast (Nat.add_le_add ha hb)
  exact hh.trans h

/-- Admissibility makes multiplication well-defined on the quotient image of low-degree inputs. -/
theorem exists_multiplier {n L r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (u : MvPolynomial (Fin n) (ZMod 2)) (hu : IsMultilinear u) (hdu : u.totalDegree ≤ r)
    (hD : ((L+r : ℕ) : ℕ∞) ≤ D) :
    ∃ H : Quot C →ₗ[ZMod 2] Quot C,
      ∀ p ∈ SemAC02.Ble (Fin n) L, H (remainder C p) = remainder C (p*u) := by
  classical
  let A := SemAC02.Ble (Fin n) L
  let f := (remainder C).domRestrict A
  let g := ((remainder C).comp (LinearMap.mulRight (ZMod 2) u)).domRestrict A
  have hker : f.ker ≤ g.ker := by
    intro p hp
    have hpC := (remainder_zero_iff C p.1).mp hp
    have hpm := (SemAC02.BooleanDegreeSpaces.mem_Ble_iff L p.1).mp p.2
    rw [ml_of_multilinear p.1 hpm.1] at hpC
    exact (remainder_zero_iff C _).mpr (hC.2 _ hpC u hu (cast_budget hD hpm.2 hdu))
  obtain ⟨H,hH⟩ := ProofComplexity.LinearMapFactorThrough.exists_factor f g hker
  exact ⟨H, fun p hp => LinearMap.congr_fun hH ⟨p,hp⟩⟩

noncomputable def errorMap {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P u : MvPolynomial (Fin n) (ZMod 2))
    (X : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) :
    X →ₗ[ZMod 2] Quot C :=
  ((remainder C).comp (LinearMap.mulRight (ZMod 2) (P*u))).domRestrict X

theorem exists_certificate {n s K r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, IsMultilinear (u i) ∧ (u i).totalDegree ≤ r)
    (hD : ((P.totalDegree+K+2*r : ℕ) : ℕ∞) ≤ D) :
    ∃ H : Fin s → Quot C →ₗ[ZMod 2] Quot C,
      (∀ i, (H i).comp (errorMap C P (u i) (SemAC02.Ble (Fin n) (K-r))) =
        errorMap C P (u i) (SemAC02.Ble (Fin n) (K-r))) ∧
      ∀ i j, (H i).comp (errorMap C P (u j) (SemAC02.Ble (Fin n) (K-r))) =
        (H j).comp (errorMap C P (u i) (SemAC02.Ble (Fin n) (K-r))) := by
  classical
  let L := K-r+P.totalDegree+r
  have hbudget' : ((L+r : ℕ) : ℕ∞) ≤ ((P.totalDegree+K+2*r : ℕ) : ℕ∞) := by
    exact_mod_cast (show L+r ≤ P.totalDegree+K+2*r by dsimp [L]; omega)
  have hbudget : ((L+r : ℕ) : ℕ∞) ≤ D := hbudget'.trans hD
  choose H hH using (fun i => exists_multiplier C hC (u i) (hu i).1 (hu i).2 hbudget)
  have hlow (j : Fin s) (x : SemAC02.Ble (Fin n) (K-r)) :
      ML (x.1*(P*u j)) ∈ SemAC02.Ble (Fin n) L := by
    apply (SemAC02.BooleanDegreeSpaces.mem_Ble_iff L _).mpr
    refine ⟨ml_multilinear _, ?_⟩
    have hx := ((SemAC02.BooleanDegreeSpaces.mem_Ble_iff (K-r) x.1).mp x.2).2
    exact (ml_totalDegree_le _).trans ((totalDegree_mul _ _).trans
      ((Nat.add_le_add hx ((totalDegree_mul _ _).trans (Nat.add_le_add_left (hu j).2 _))).trans
        (by dsimp [L]; omega)))
  have haction (i j : Fin s) (x : SemAC02.Ble (Fin n) (K-r)) :
      H i (errorMap C P (u j) (SemAC02.Ble (Fin n) (K-r)) x) =
        remainder C (x.1*(P*u j)*u i) := by
    change H i (remainder C (x.1*(P*u j))) = _
    calc
      _ = H i (remainder C (ML (x.1*(P*u j)))) := by rw [remainder_ml]
      _ = remainder C (ML (x.1*(P*u j))*u i) := hH i _ (hlow j x)
      _ = _ := remainder_mul_ml_left C _ _
  refine ⟨H, ?_, ?_⟩
  · intro i
    ext x
    rw [LinearMap.comp_apply, haction]
    calc
      _ = remainder C ((x.1*P)*u i*u i) := by congr 1; ring
      _ = remainder C ((x.1*P)*u i) := remainder_square_mul C _ _
      _ = _ := by change _ = remainder C (x.1*(P*u i)); congr 1; ring
  · intro i j
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, haction, haction]
    congr 1
    ring

end AC02Frege.Supplement.AdmissibleQuotient
end

section
-- Inlined Solutions.AdmissibleErrorSpaces

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.AdmissibleErrorSpaces

open Module MvPolynomial BooleanAlgebra AdmissibleQuotient

noncomputable def lineSpace {n s : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) :=
  BoolSpace n ⊓ ⨅ i, ((remainder C).comp (LinearMap.mulRight (ZMod 2) (P*u i))).ker

lemma mem_lineSpace {n s : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (f : MvPolynomial (Fin n) (ZMod 2)) :
    f ∈ lineSpace C P u ↔ IsMultilinear f ∧ ∀ i, ML (f*P*u i) ∈ C := by
  simp only [lineSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply, LinearMap.mulRight_apply, remainder_zero_iff, mul_assoc]
  rw [show f ∈ BoolSpace n ↔ IsMultilinear f from mem_restrictDegree _ _ _]

lemma zsol_eq {n s j : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    ZsolC C u P j = (↑(SemAC02.Ble (Fin n) j ⊓ lineSpace C P u) :
      Set (MvPolynomial (Fin n) (ZMod 2))) := by
  ext f
  change f ∈ ZsolC C u P j ↔ f ∈ SemAC02.Ble (Fin n) j ∧ f ∈ lineSpace C P u
  simp only [ZsolC, Vdeg, Set.mem_setOf_eq, SemAC02.BooleanDegreeSpaces.mem_Ble_iff,
    mem_lineSpace]
  tauto

lemma solution_dim {n s j : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    dimSpan (ZsolC C u P j) = finrank (ZMod 2) ↥(SemAC02.Ble (Fin n) j ⊓ lineSpace C P u) := by
  unfold dimSpan
  rw [zsol_eq, Submodule.span_eq]

lemma error_rank_nullity {n s j : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    cErrC C u P j + finrank (ZMod 2) ↥(SemAC02.Ble (Fin n) j ⊓ lineSpace C P u) =
      finrank (ZMod 2) (SemAC02.Ble (Fin n) j) := by
  have hB : finrank (ZMod 2) (SemAC02.Ble (Fin n) j) = monoCount n j := by
    simpa only [Fintype.card_fin] using BooleanDegreeCounts.finrank_Ble (V := Fin n) j
  have hle : finrank (ZMod 2) ↥(SemAC02.Ble (Fin n) j ⊓ lineSpace C P u) ≤
      finrank (ZMod 2) (SemAC02.Ble (Fin n) j) := Submodule.finrank_mono inf_le_left
  unfold cErrC
  rw [solution_dim, ← hB]
  omega

lemma common_kernel_map {n s j : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    (⨅ i, (errorMap C P (u i) (SemAC02.Ble (Fin n) j)).ker).map
      (SemAC02.Ble (Fin n) j).subtype = SemAC02.Ble (Fin n) j ⊓ lineSpace C P u := by
  ext f
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.2, (mem_lineSpace C P u x.1).mpr
      ⟨((SemAC02.BooleanDegreeSpaces.mem_Ble_iff j x.1).mp x.2).1, ?_⟩⟩
    intro i
    have hh := (Submodule.mem_iInf _).mp hx i
    have hz : remainder C (x.1*(P*u i)) = 0 := hh
    simpa only [mul_assoc] using (remainder_zero_iff C _).mp hz
  · intro hf
    refine ⟨⟨f,hf.1⟩, ?_, rfl⟩
    apply (Submodule.mem_iInf _).mpr
    intro i
    have hh := ((mem_lineSpace C P u f).mp hf.2).2 i
    change remainder C (f*(P*u i)) = 0
    exact (remainder_zero_iff C _).mpr (by simpa only [mul_assoc] using hh)

lemma common_rank {n s j : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    cErrC C u P j = finrank (ZMod 2) (SemAC02.Ble (Fin n) j) -
      finrank (ZMod 2) ↥(⨅ i, (errorMap C P (u i) (SemAC02.Ble (Fin n) j)).ker) := by
  have hd : finrank (ZMod 2) ↥(⨅ i, (errorMap C P (u i) (SemAC02.Ble (Fin n) j)).ker) =
      finrank (ZMod 2) ↥(SemAC02.Ble (Fin n) j ⊓ lineSpace C P u) := by
    rw [← common_kernel_map C P u, Submodule.finrank_map_subtype_eq]
  rw [hd]
  have h := error_rank_nullity C P u (j := j)
  omega

lemma lineSpace_congr {n s : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P Q : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (h : ML P = ML Q) : lineSpace C P u = lineSpace C Q u := by
  ext f
  rw [mem_lineSpace, mem_lineSpace]
  have hprod (i : Fin s) : ML (f*P*u i) = ML (f*Q*u i) := by
    apply multilinear_ext (ml_multilinear _) (ml_multilinear _)
    intro x
    have hx := congrArg (eval x) h
    simp only [eval_ml] at hx
    simp only [eval_ml, map_mul, hx]
  simp only [hprod]

@[simp] lemma cErr_ml {n s j : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    cErrC C u (ML P) j = cErrC C u P j := by
  unfold cErrC
  rw [solution_dim, solution_dim, lineSpace_congr C (ML P) P u (ml_idempotent P)]

@[simp] lemma solution_dim_ml {n s j : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    dimSpan (ZsolC C u (ML P) j) = dimSpan (ZsolC C u P j) := by
  rw [solution_dim, solution_dim, lineSpace_congr C (ML P) P u (ml_idempotent P)]

end AC02Frege.Supplement.AdmissibleErrorSpaces
end

section
-- Inlined Solutions.LinearSubspaceDimension

namespace ProofComplexity.LinearSubspaceDimension

open Module

theorem map_add_inter_ker {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (B : Submodule K M) [Module.Finite K B]
    (T : M →ₗ[K] N) :
    finrank K (B.map T)+finrank K ↥(B ⊓ T.ker) = finrank K B := by
  let f := T.domRestrict B
  have hker : f.ker.map B.subtype = B ⊓ T.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  have hkdim : finrank K f.ker = finrank K ↥(B ⊓ T.ker) := by
    rw [← hker,Submodule.finrank_map_subtype_eq]
  have hrange : f.range = B.map T := LinearMap.range_domRestrict B T
  have h := f.finrank_range_add_finrank_ker
  rw [hrange,hkdim] at h
  exact h

/-- Restricting a subspace loses at most the ambient codimension of the restriction. -/
theorem intersection_loss {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (B : Submodule K M) [Module.Finite K B] (A G : Submodule K M) (hAB : A ≤ B) :
    finrank K A ≤ finrank K ↥(A ⊓ G)+(finrank K B-finrank K ↥(B ⊓ G)) := by
  let C := B ⊓ G
  letI : Module.Finite K A := Module.Finite.of_injective (Submodule.inclusion hAB)
    (Submodule.inclusion_injective hAB)
  letI : Module.Finite K C := Module.Finite.of_injective
    (Submodule.inclusion (show C ≤ B from inf_le_left))
    (Submodule.inclusion_injective (show C ≤ B from inf_le_left))
  have hi : A ⊓ C = A ⊓ G := by
    ext x
    constructor
    · intro hx; exact ⟨hx.1,hx.2.2⟩
    · intro hx; exact ⟨hx.1,hAB hx.1,hx.2⟩
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A C
  rw [hi] at hd
  have hs : finrank K ↥(A ⊔ C) ≤ finrank K B :=
    Submodule.finrank_mono (sup_le hAB inf_le_left)
  have hc : finrank K C ≤ finrank K B := Submodule.finrank_mono inf_le_left
  change finrank K A ≤ finrank K ↥(A ⊓ G)+(finrank K B-finrank K C)
  omega

end ProofComplexity.LinearSubspaceDimension
end

section
-- Inlined Solutions.LinearStandardMonomials

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.LinearStandardMonomials

open MvPolynomial
open scoped MonomialOrder

variable {σ : Type}

def Standard (m : MonomialOrder σ) (S : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (d : σ →₀ ℕ) : Prop := ∀ p ∈ S, p ≠ 0 → m.degree p ≠ d

lemma leadingCoeff_one (m : MonomialOrder σ) {p : MvPolynomial σ (ZMod 2)} (hp : p ≠ 0) :
    m.leadingCoeff p = 1 := by
  have hn := m.leadingCoeff_ne_zero_iff.mpr hp
  generalize m.leadingCoeff p = a at *
  fin_cases a <;> simp_all

lemma cancel_lt (m : MonomialOrder σ) {p q : MvPolynomial σ (ZMod 2)} (hp : p ≠ 0)
    (hq : q ≠ 0) (hd : m.degree q = m.degree p) :
    m.toWithBotSyn (m.withBotDegree (p-q)) < m.toWithBotSyn (m.withBotDegree p) := by
  classical
  rw [m.withBotDegree_lt_withBotDegree_iff]
  by_cases hz : p-q = 0
  · exact Or.inr ⟨hz,hp⟩
  · apply Or.inl
    have hle : m.toSyn (m.degree (p-q)) ≤ m.toSyn (m.degree p) := by
      exact m.degree_sub_le.trans (by rw [hd,max_self])
    apply lt_of_le_of_ne hle
    intro he
    have he' : m.degree (p-q) = m.degree p := m.toSyn.injective he
    have hc : coeff (m.degree p) (p-q) ≠ 0 := by
      rw [← he']
      exact m.coeff_degree_ne_zero_iff.mpr hz
    apply hc
    rw [coeff_sub]
    have hp1 : coeff (m.degree p) p = 1 := leadingCoeff_one m hp
    have hq1 : coeff (m.degree p) q = 1 := by rw [← hd]; exact leadingCoeff_one m hq
    rw [hp1,hq1,sub_self]

/-- Linear elimination modulo an arbitrary subspace, preserving the leading-degree bound.
Unlike polynomial ideal division, this only subtracts scalar multiples of subspace vectors. -/
theorem remainder (m : MonomialOrder σ) (S : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)))
    (p : MvPolynomial σ (ZMod 2)) :
    ∃ r : MvPolynomial σ (ZMod 2), p-r ∈ S ∧
      m.toWithBotSyn (m.withBotDegree r) ≤ m.toWithBotSyn (m.withBotDegree p) ∧
      ∀ d ∈ r.support, Standard m S d := by
  classical
  have hwf : WellFounded (fun p q : MvPolynomial σ (ZMod 2) =>
      m.toWithBotSyn (m.withBotDegree p) < m.toWithBotSyn (m.withBotDegree q)) :=
    InvImage.wf _ wellFounded_lt
  induction p using hwf.induction with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact ⟨0,by simp,le_rfl,by simp⟩
    by_cases hstd : Standard m S (m.degree p)
    · let t := m.leadingTerm p
      have ht : t ≠ 0 := (m.leadingTerm_eq_zero_iff p).not.mpr hp
      have htd : m.degree t = m.degree p := m.degree_leadingTerm p
      have hlt := cancel_lt m hp ht htd
      obtain ⟨r,hrS,hrle,hrstd⟩ := ih (p-t) hlt
      refine ⟨t+r,?_,?_,?_⟩
      · convert hrS using 1 <;> ring
      · exact (m.withBotDegree_add_le t r).trans (max_le
          (by rw [m.withBotDegree_leadingTerm]) (hrle.trans hlt.le))
      · intro d hd
        have hmem := (Finset.mem_union.mp (MvPolynomial.support_add hd))
        rcases hmem with hdt | hdr
        · have he : d = m.degree p := by simpa only [t,m.support_leadingTerm' hp,Finset.mem_singleton] using hdt
          simpa only [he] using hstd
        · exact hrstd d hdr
    · simp only [Standard,not_forall,_root_.not_imp,not_not] at hstd
      obtain ⟨q,hqS,hq,hqd⟩ := hstd
      have hlt := cancel_lt m hp hq hqd
      obtain ⟨r,hrS,hrle,hrstd⟩ := ih (p-q) hlt
      refine ⟨r,?_,hrle.trans hlt.le,hrstd⟩
      convert S.add_mem hqS hrS using 1 <;> ring

noncomputable def supported (m : MonomialOrder σ)
    (S : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) :
    Submodule (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  restrictSupport (ZMod 2) {d | Standard m S d}

theorem supported_disjoint (m : MonomialOrder σ)
    (S : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) : Disjoint (supported m S) S := by
  rw [Submodule.disjoint_def]
  intro p hp hpS
  by_contra hn
  exact (hp (m.degree_mem_support hn)) p hpS hn rfl

/-- The graded version used to count leading monomials in a bounded-degree solution space. -/
theorem remainder_totalDegree [LinearOrder σ] [WellFoundedGT σ]
    (S : Submodule (ZMod 2) (MvPolynomial σ (ZMod 2))) (p : MvPolynomial σ (ZMod 2)) :
    ∃ r : MvPolynomial σ (ZMod 2), p-r ∈ S ∧ r.totalDegree ≤ p.totalDegree ∧
      ∀ d ∈ r.support, Standard MonomialOrder.degLex S d := by
  classical
  obtain ⟨r,hrS,hrle,hrstd⟩ := remainder MonomialOrder.degLex S p
  refine ⟨r,hrS,?_,hrstd⟩
  exact MvPolynomial.degLex_totalDegree_monotone
    ((MonomialOrder.withBotDegree_le_withBotDegree_iff _ _).mp hrle).1

end AC02Frege.LinearStandardMonomials
end

section
-- Inlined Solutions.LinearStandardBooleanBasis

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.LinearStandardMonomials

open Module MvPolynomial BooleanBasis BooleanAlgebra

variable {V : Type} [LinearOrder V] [WellFoundedGT V]

abbrev StandardIndex (S : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))) (k : ℕ) :=
  {T : Finset V // T.card ≤ k ∧ Standard MonomialOrder.degLex S
    (Finsupp.indicator T (fun _ _ => 1))}

theorem standard_images_independent {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (S : Submodule (ZMod 2) (MvPolynomial V (ZMod 2)))
    (T : MvPolynomial V (ZMod 2) →ₗ[ZMod 2] W) (hker : ∀ p, p ∈ S ↔ T p = 0) (k : ℕ) :
    LinearIndependent (ZMod 2) (fun A : StandardIndex S k => T (xMon A.1)) := by
  classical
  let v : StandardIndex S k → MvPolynomial V (ZMod 2) := fun A => xMon A.1
  have hv : LinearIndependent (ZMod 2) v := xMon_linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span (ZMod 2) (Set.range v) ≤ supported MonomialOrder.degLex S := by
    apply Submodule.span_le.mpr
    rintro p ⟨A,rfl⟩
    change xMon A.1 ∈ supported MonomialOrder.degLex S
    rw [xMon_eq_monomial]
    exact (monomial_mem_restrictSupport (ZMod 2)).mpr (Or.inl A.2.2)
  apply hv.map_injOn T
  intro p hp q hq he
  apply sub_eq_zero.mp
  exact (Submodule.disjoint_def.mp (supported_disjoint MonomialOrder.degLex S))
    (p-q) ((supported MonomialOrder.degLex S).sub_mem (hspan hp) (hspan hq))
    ((hker _).mpr (by rw [map_sub,he,sub_self]))

theorem boolean_degree_image_span {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (S : Submodule (ZMod 2) (MvPolynomial V (ZMod 2)))
    (hS : ∀ p ∈ S, IsMultilinear p)
    (T : MvPolynomial V (ZMod 2) →ₗ[ZMod 2] W) (hker : ∀ p, p ∈ S ↔ T p = 0) (k : ℕ) :
    (SemAC02.Ble V k).map T = Submodule.span (ZMod 2)
      (Set.range (fun A : StandardIndex S k => T (xMon A.1))) := by
  classical
  apply le_antisymm
  · rintro v ⟨p,hp,rfl⟩
    obtain ⟨r,hrS,hrdeg,hrstd⟩ := remainder_totalDegree S p
    have hp' := (SemAC02.BooleanDegreeSpaces.mem_Ble_iff k p).mp hp
    have hmlr : IsMultilinear r := by
      have hpM : p ∈ restrictDegree V (ZMod 2) 1 := (mem_restrictDegree _ _ _).mpr hp'.1
      have hqM : p-r ∈ restrictDegree V (ZMod 2) 1 := (mem_restrictDegree _ _ _).mpr (hS _ hrS)
      apply (mem_restrictDegree _ _ _).mp
      convert (restrictDegree V (ZMod 2) 1).sub_mem hpM hqM using 1 <;> ring
    have he : T p = T r := sub_eq_zero.mp (by rw [← map_sub]; exact (hker _).mp hrS)
    rw [he,r.as_sum,map_sum]
    apply Submodule.sum_mem
    intro d hd
    have hfree := hmlr d hd
    have hk : d.support.card ≤ k := by
      rw [← squarefree_sum d hfree]
      exact (le_totalDegree hd).trans (hrdeg.trans hp'.2)
    have hstd : Standard MonomialOrder.degLex S (Finsupp.indicator d.support (fun _ _ => 1)) := by
      rw [← squarefree_eq_indicator d hfree]
      exact hrstd d hd
    rw [squarefree_monomial d _ hfree,map_smul]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨d.support,hk,hstd⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨A,rfl⟩
    exact ⟨xMon A.1,Submodule.subset_span ⟨A.1,A.2.1,rfl⟩,rfl⟩

theorem image_rank_eq_card [Fintype V] {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (S : Submodule (ZMod 2) (MvPolynomial V (ZMod 2)))
    (hS : ∀ p ∈ S, IsMultilinear p)
    (T : MvPolynomial V (ZMod 2) →ₗ[ZMod 2] W) (hker : ∀ p, p ∈ S ↔ T p = 0) (k : ℕ) :
    finrank (ZMod 2) ((SemAC02.Ble V k).map T) = Nat.card (StandardIndex S k) := by
  classical
  rw [boolean_degree_image_span S hS T hker k,Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (standard_images_independent S T hker k)

/-- The codimension of the solution space is exactly the number of counted monomials. -/
theorem codimension_eq_card [Fintype V]
    (S : Submodule (ZMod 2) (MvPolynomial V (ZMod 2)))
    (hS : ∀ p ∈ S, IsMultilinear p) (k : ℕ) :
    finrank (ZMod 2) (SemAC02.Ble V k)-finrank (ZMod 2) ↥(SemAC02.Ble V k ⊓ S) =
      Nat.card (StandardIndex S k) := by
  classical
  have h := ProofComplexity.LinearSubspaceDimension.map_add_inter_ker (SemAC02.Ble V k) S.mkQ
  rw [S.ker_mkQ] at h
  have hker (p : MvPolynomial V (ZMod 2)) : p ∈ S ↔ S.mkQ p = 0 := by
    rw [← LinearMap.mem_ker,S.ker_mkQ]
  rw [image_rank_eq_card S hS S.mkQ hker k] at h
  omega

end AC02Frege.LinearStandardMonomials
end

section
-- Inlined Solutions.StandardMonomialFamilies

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.StandardMonomialFamilies

open Module MvPolynomial LinearStandardMonomials

variable {V : Type} [Fintype V] [LinearOrder V] [WellFoundedGT V]

noncomputable def family (S : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun T => Standard MonomialOrder.degLex S (Finsupp.indicator T (fun _ _ => 1)))

lemma family_mono {S S' : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))} (h : S' ≤ S) :
    family S ⊆ family S' := by
  classical
  intro T hT
  have ht : Standard MonomialOrder.degLex S (Finsupp.indicator T (fun _ _ => 1)) :=
    (Finset.mem_filter.mp hT).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro p hp hn
  exact ht p (h hp) hn

lemma cumulative_card (S : Submodule (ZMod 2) (MvPolynomial V (ZMod 2))) (j : ℕ) :
    ((family S).filter (fun T => T.card ≤ j)).card = Nat.card (StandardIndex S j) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [family,Finset.filter_filter,and_comm]

/-- A cumulative difference between nested families bounds the difference in each layer. -/
lemma layer_bound_of_cumulative (A B : Finset (Finset V)) (hAB : A ⊆ B) (j E : ℕ)
    (hcard : (B.filter (fun T => T.card ≤ j)).card ≤ (A.filter (fun T => T.card ≤ j)).card+E) :
    (B.filter (fun T => T.card = j)).card ≤ (A.filter (fun T => T.card = j)).card+E := by
  classical
  let X := B.filter (fun T => T.card ≤ j)
  let Y := A.filter (fun T => T.card ≤ j)
  have hYX : Y ⊆ X := Finset.filter_subset_filter _ hAB
  have hdiff : (X \ Y).card ≤ E := by
    rw [Finset.card_sdiff_of_subset hYX]
    change X.card ≤ Y.card+E at hcard
    omega
  have hs : B.filter (fun T => T.card = j) ⊆ A.filter (fun T => T.card = j) ∪ (X \ Y) := by
    intro T hT
    have ht := Finset.mem_filter.mp hT
    by_cases ha : T ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,ht.2⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_filter.mpr ⟨ht.1,ht.2.le⟩,?_⟩
      intro hy
      exact ha (Finset.mem_filter.mp hy).1
  calc
    _ ≤ (A.filter (fun T => T.card = j) ∪ (X \ Y)).card := Finset.card_le_card hs
    _ ≤ (A.filter (fun T => T.card = j)).card+(X \ Y).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left hdiff _

/-- Loss of E solution-space dimensions adds at most E counted monomials in a layer. -/
theorem layer_card_loss (S S' : Submodule (ZMod 2) (MvPolynomial V (ZMod 2)))
    (hSS : S' ≤ S) (hS : ∀ p ∈ S, IsMultilinear p) (j E : ℕ)
    (hloss : finrank (ZMod 2) ↥(SemAC02.Ble V j ⊓ S) ≤
      finrank (ZMod 2) ↥(SemAC02.Ble V j ⊓ S')+E) :
    ((family S').filter (fun T => T.card = j)).card ≤
      ((family S).filter (fun T => T.card = j)).card+E := by
  classical
  apply layer_bound_of_cumulative (family S) (family S') (family_mono hSS) j E
  rw [cumulative_card,cumulative_card]
  have hS' (p) (hp : p ∈ S') : IsMultilinear p := hS p (hSS hp)
  have h1 := codimension_eq_card S hS j
  have h2 := codimension_eq_card S' hS' j
  have hle1 : finrank (ZMod 2) ↥(SemAC02.Ble V j ⊓ S) ≤ finrank (ZMod 2) (SemAC02.Ble V j) :=
    Submodule.finrank_mono inf_le_left
  have hle2 : finrank (ZMod 2) ↥(SemAC02.Ble V j ⊓ S') ≤ finrank (ZMod 2) (SemAC02.Ble V j) :=
    Submodule.finrank_mono inf_le_left
  omega

end AC02Frege.StandardMonomialFamilies
end

section
-- Inlined Solutions.BooleanLeadingMonomials

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.BooleanLeadingMonomials

open MvPolynomial BooleanAlgebra BooleanBasis
open scoped MonomialOrder

variable {V : Type}

lemma ml_expansion (p : MvPolynomial V (ZMod 2)) :
    ML p = ∑ d ∈ p.support, monomial (sqfree d) (p.coeff d) := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,ml_monomial]

lemma sqfree_le (d : V →₀ ℕ) : sqfree d ≤ d := by
  intro i
  exact min_le_left _ _

lemma degree_ml_le (m : MonomialOrder V) (p : MvPolynomial V (ZMod 2)) :
    m.toSyn (m.degree (ML p)) ≤ m.toSyn (m.degree p) := by
  classical
  apply m.degree_le_iff.mpr
  intro d hd
  rw [ml_expansion] at hd
  obtain ⟨s,hs,hds⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  have he : d = sqfree s := Finset.mem_singleton.mp (support_monomial_subset hds)
  rw [he]
  exact (m.toSyn_monotone (sqfree_le s)).trans (m.le_degree hs)

lemma coeff_leading_ml (m : MonomialOrder V) (p : MvPolynomial V (ZMod 2)) (hp : p ≠ 0)
    (hfree : ∀ i, m.degree p i ≤ 1) : coeff (m.degree p) (ML p) = m.leadingCoeff p := by
  classical
  rw [ml_expansion,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (m.degree p)]
  · rw [sqfree_eq_self _ hfree,MvPolynomial.coeff_monomial,if_pos rfl]
    rfl
  · intro d hd hne
    have hs : sqfree d ≠ m.degree p := by
      intro he
      have hle : m.toSyn (m.degree p) ≤ m.toSyn d := by
        rw [← he]
        exact m.toSyn_monotone (sqfree_le d)
      have hd' : d = m.degree p := m.toSyn.injective (le_antisymm (m.le_degree hd) hle)
      exact hne hd'
    simp only [MvPolynomial.coeff_monomial,if_neg hs]
  · intro hnot
    exact False.elim (hnot (m.degree_mem_support hp))

lemma leading_ml {m : MonomialOrder V} {p : MvPolynomial V (ZMod 2)} (hp : p ≠ 0)
    (hfree : ∀ i, m.degree p i ≤ 1) : ML p ≠ 0 ∧ m.degree (ML p) = m.degree p := by
  have hc : coeff (m.degree p) (ML p) ≠ 0 := by
    rw [coeff_leading_ml m p hp hfree]
    exact m.leadingCoeff_ne_zero_iff.mpr hp
  have hn : ML p ≠ 0 := by intro hz; simp [hz] at hc
  refine ⟨hn,m.toSyn.injective (le_antisymm (degree_ml_le m p) (m.le_degree (mem_support_iff.mpr hc)))⟩

lemma indicator_insert [DecidableEq V] {S : Finset V} {v : V} (hv : v ∉ S) :
    Finsupp.indicator S (fun _ _ => (1 : ℕ))+Finsupp.single v 1 =
      Finsupp.indicator (insert v S) (fun _ _ => 1) := by
  classical
  ext i
  by_cases hi : i = v
  · subst i; simp [Finsupp.indicator_apply,hv]
  · by_cases hS : i ∈ S <;> simp [Finsupp.indicator_apply,hi,hS]

/-- Multiplication by a variable absent from the leading monomial preserves that extension
as the leading monomial after Boolean multilinearization. -/
theorem leading_extension [DecidableEq V] (m : MonomialOrder V) {p : MvPolynomial V (ZMod 2)} (hp : p ≠ 0)
    (S : Finset V) (hS : m.degree p = Finsupp.indicator S (fun _ _ => 1))
    (v : V) (hv : v ∉ S) :
    ML (p*X v) ≠ 0 ∧ m.degree (ML (p*X v)) = Finsupp.indicator (insert v S) (fun _ _ => 1) := by
  classical
  have hX : (X v : MvPolynomial V (ZMod 2)) ≠ 0 := X_ne_zero v
  have hprod : p*X v ≠ 0 := mul_ne_zero hp hX
  have hd : m.degree (p*X v) = Finsupp.indicator (insert v S) (fun _ _ => 1) := by
    rw [m.degree_mul hp hX,m.degree_X,hS,indicator_insert hv]
  have hfree : ∀ i, m.degree (p*X v) i ≤ 1 := by
    intro i
    rw [hd]
    simp only [Finsupp.indicator_apply]
    split_ifs <;> omega
  obtain ⟨hn,he⟩ := leading_ml hprod hfree
  exact ⟨hn,he.trans hd⟩

end AC02Frege.BooleanLeadingMonomials
end

section
-- Inlined Solutions.BooleanFamilyIncidence

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.BooleanFamilyIncidence

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def layer (A : Finset (Finset V)) (j : ℕ) : Finset (Finset V) := A.filter (fun S => S.card = j)

lemma extension_bound (A : Finset (Finset V)) (S : Finset V) (j : ℕ) (hS : S.card = j) :
    ((layer A (j+1)).bipartiteAbove (· ⊆ ·) S).card ≤ Fintype.card V-j := by
  let U := (univ : Finset V) \ S
  have hU : U.card = Fintype.card V-j := by
    rw [card_sdiff_of_subset (subset_univ S),card_univ,hS]
  rw [← hU]
  refine le_trans (card_le_card (t := U.image (fun v => insert v S)) ?_) card_image_le
  intro T hT
  simp only [Finset.mem_bipartiteAbove] at hT
  obtain ⟨hT,hST⟩ := hT
  obtain ⟨hTA,hTc⟩ := mem_filter.mp hT
  obtain ⟨v,hv,rfl⟩ := exists_eq_insert_iff.mpr ⟨hST,by omega⟩
  exact mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩,rfl⟩

/-- An approximate downset incidence bound, allowing a larger family of divisors. -/
theorem incidence (A B : Finset (Finset V)) (j : ℕ)
    (hdiv : ∀ T ∈ layer A (j+1), ∀ S ⊆ T, S.card = j → S ∈ B) :
    (layer A (j+1)).card*(j+1) ≤ (layer B j).card*(Fintype.card V-j) := by
  apply card_mul_le_card_mul' (· ⊆ ·)
  · intro T hT
    obtain ⟨hTA,hTc⟩ := mem_filter.mp hT
    rw [← hTc,← card_image_of_injOn T.erase_injOn]
    apply card_le_card
    intro S hS
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hS
    simp only [Finset.mem_bipartiteBelow]
    refine ⟨mem_filter.mpr ⟨hdiv T hT (T.erase v) (erase_subset _ _) ?_,?_⟩,erase_subset _ _⟩
    · rw [card_erase_of_mem hv,hTc]; omega
    · rw [card_erase_of_mem hv,hTc]; omega
  · intro S hS
    exact extension_bound A S j (mem_filter.mp hS).2

lemma cumulative_card (A : Finset (Finset V)) (k : ℕ) :
    (A.filter (fun T => T.card ≤ k)).card = ∑ j ∈ range (k+1), (layer A j).card := by
  have h := sum_card_fiberwise_eq_card_filter A (range (k+1)) (fun T => T.card)
  simpa only [layer,mem_range,Nat.lt_succ_iff] using h.symm

end AC02Frege.BooleanFamilyIncidence
end

section
-- Inlined Solutions.ApproximateCumulativeRatios

set_option maxHeartbeats 2000000

namespace ProofComplexity.ApproximateCumulativeRatios

open Finset

/-- Pairwise approximate monotonicity of layer densities bounds their cumulative averages,
with the error paid once, rather than at every cumulative step. -/
theorem cumulative_comparison (a w : ℕ → ℝ) (k K : ℕ) (hkK : k ≤ K)
    (hw : ∀ i ≤ K, 0 < w i) (E : ℝ) (hE : 0 ≤ E)
    (hpair : ∀ i ≤ k, ∀ j, k < j → j ≤ K → a j/w j ≤ a i/w i+E) :
    (∑ j ∈ range (K+1), a j)/(∑ j ∈ range (K+1), w j) ≤
      (∑ j ∈ range (k+1), a j)/(∑ j ∈ range (k+1), w j)+E := by
  let B := ∑ i ∈ range (k+1), a i
  let W := ∑ i ∈ range (k+1), w i
  have hW : 0 < W := by
    apply Finset.sum_pos
    · intro i hi
      exact hw i (by have := mem_range.mp hi; omega)
    · exact ⟨0,by simp⟩
  have hWfull : 0 < ∑ i ∈ range (K+1), w i := by
    apply Finset.sum_pos
    · intro i hi
      exact hw i (by have := mem_range.mp hi; omega)
    · exact ⟨0,by simp⟩
  have hlate (j : ℕ) (hkj : k < j) (hjK : j ≤ K) : a j ≤ (B/W+E)*w j := by
    have hcross : (a j/w j-E)*W ≤ B := by
      dsimp only [B,W]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      apply (le_div_iff₀ (hw i (hik.trans hkK))).mp
      have hh := hpair i hik j hkj hjK
      linarith
    have hd : a j/w j-E ≤ B/W := (le_div_iff₀ hW).mpr hcross
    apply (div_le_iff₀ (hw j hjK)).mp
    linarith
  have hbase : B ≤ (B/W+E)*W := by
    have heq : B/W*W = B := div_mul_cancel₀ B hW.ne'
    have hn := mul_nonneg hE hW.le
    nlinarith
  have hsum : ∀ t, k ≤ t → t ≤ K →
      (∑ j ∈ range (t+1), a j) ≤ (B/W+E)*(∑ j ∈ range (t+1), w j) := by
    intro t hkt
    induction t,hkt using Nat.le_induction with
    | base => intro _; exact hbase
    | succ t hkt ih =>
      intro htK
      have hh := ih (by omega)
      have hl := hlate (t+1) (by omega) htK
      rw [Finset.sum_range_succ a (t+1),Finset.sum_range_succ w (t+1)]
      nlinarith
  exact (div_le_iff₀ hWfull).mpr (hsum K hkK le_rfl)

/-- A per-step error bounded by e*N accumulates to at most e*N^2 over at most N steps. -/
theorem density_drift (δ : ℕ → ℝ) (N K : ℕ) (hKN : K ≤ N) (e : ℝ) (he : 0 ≤ e)
    (hstep : ∀ j < K, δ (j+1) ≤ δ j+e*N) :
    ∀ i ≤ K, ∀ j, i ≤ j → j ≤ K → δ j ≤ δ i+e*(N : ℝ)^2 := by
  intro i hi j hij hjK
  have hchain : ∀ t, i ≤ t → t ≤ K → δ t ≤ δ i+e*N*((t-i : ℕ) : ℝ) := by
    intro t hit
    induction t,hit using Nat.le_induction with
    | base => intro _; simp
    | succ t hit ih =>
      intro htK
      have hh := ih (by omega)
      have hs := hstep t (by omega)
      have hsub : t+1-i = (t-i)+1 := by omega
      rw [hsub,Nat.cast_add,Nat.cast_one]
      nlinarith
  have h := hchain j hij hjK
  have hlen : ((j-i : ℕ) : ℝ) ≤ N := by exact_mod_cast (show j-i ≤ N by omega)
  have hn : 0 ≤ e*(N : ℝ) := mul_nonneg he (Nat.cast_nonneg _)
  have he' := mul_le_mul_of_nonneg_left hlen hn
  nlinarith

end ProofComplexity.ApproximateCumulativeRatios
end

section
-- Inlined Solutions.ExcludedCumulativeCounts

set_option maxHeartbeats 2000000

namespace AC02Frege.ExcludedCumulativeCounts

open Finset

def badLayer (n ℓ Q j : ℕ) : ℕ :=
  ((univ : Finset (Finset (Fin n × Fin ℓ))).filter
    (fun T => T.card = j ∧ Q < (heavyBlocks T).card)).card

lemma excluded_sum (n ℓ Q j : ℕ) : Eexcl n ℓ Q j = ∑ i ∈ range (j+1), badLayer n ℓ Q i := by
  let A := (univ : Finset (Finset (Fin n × Fin ℓ))).filter (fun T => Q < (heavyBlocks T).card)
  have h := sum_card_fiberwise_eq_card_filter A (range (j+1)) (fun T => T.card)
  simpa only [A,Eexcl,badLayer,filter_filter,mem_range,Nat.lt_succ_iff,and_comm] using h.symm

lemma layer_fraction_le (n ℓ Q K j : ℕ) (hj : j ≤ K) :
    (badLayer n ℓ Q j : ℝ)/((n*ℓ).choose j : ℝ) ≤ epsExcl n ℓ Q K := by
  exact Finset.le_sup' (fun i : ℕ => (badLayer n ℓ Q i : ℝ)/((n*ℓ).choose i : ℝ))
    (show j ∈ range (K+1) by simpa using hj)

lemma eps_nonneg (n ℓ Q K : ℕ) : 0 ≤ epsExcl n ℓ Q K := by
  exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (layer_fraction_le n ℓ Q K 0 (by omega))

lemma excluded_bound (n ℓ Q K j : ℕ) (hj : j ≤ K) (hKN : K ≤ n*ℓ) :
    (Eexcl n ℓ Q j : ℝ) ≤ epsExcl n ℓ Q K*(monoCount (n*ℓ) j : ℝ) := by
  rw [excluded_sum,Nat.cast_sum,monoCount,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hij : i ≤ j := by have := mem_range.mp hi; omega
  have hp : (0 : ℝ) < ((n*ℓ).choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (hij.trans (hj.trans hKN))
  exact (div_le_iff₀ hp).mp (layer_fraction_le n ℓ Q K i (hij.trans hj))

lemma cumulative_choose_le (N j : ℕ) (hj : j ≤ N/2) :
    monoCount N j ≤ (j+1)*N.choose j := by
  have hchoose : ∀ i ≤ j, N.choose i ≤ N.choose j := by
    intro i hij
    have hh : ∀ t, i ≤ t → t ≤ j → N.choose i ≤ N.choose t := by
      intro t hit
      induction t,hit using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ t hit ih =>
        intro htj
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact hh j hij le_rfl
  unfold monoCount
  calc
    _ ≤ ∑ _i ∈ range (j+1), N.choose j := by
      apply Finset.sum_le_sum
      intro i hi
      exact hchoose i (by have := mem_range.mp hi; omega)
    _ = _ := by simp

end AC02Frege.ExcludedCumulativeCounts
end

section
-- Inlined Solutions.ApproximateBinomialRatios

set_option maxHeartbeats 2000000

namespace AC02Frege.ApproximateBinomialRatios

open Finset ExcludedCumulativeCounts

lemma monoCount_pos (N j : ℕ) : 0 < monoCount N j := by
  have h : 1 ≤ monoCount N j := by
    unfold monoCount
    simpa only [Nat.choose_zero_right] using
      (Finset.single_le_sum (f := fun i => N.choose i) (s := range (j+1)) (by intros; omega) (show 0 ∈ range (j+1) by simp))
  omega

lemma density_step (N K : ℕ) (hKN : 2*K < N) (b E : ℕ → ℕ) (e : ℝ) (he : 0 ≤ e)
    (hinc : ∀ j < K, b (j+1)*(j+1) ≤ (b j+E j)*(N-j))
    (hE : ∀ j ≤ K, (E j : ℝ) ≤ e*(monoCount N j : ℝ)) (j : ℕ) (hj : j < K) :
    (b (j+1) : ℝ)/(N.choose (j+1) : ℝ) ≤ (b j : ℝ)/(N.choose j : ℝ)+e*(j+1) := by
  have hjN : j+1 ≤ N := by omega
  have hp : (0 : ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ N)
  have hp' : (0 : ℝ) < (N.choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos hjN
  have hi : (b (j+1) : ℝ)*(j+1) ≤ ((b j : ℝ)+(E j : ℝ))*((N-j : ℕ) : ℝ) := by exact_mod_cast hinc j hj
  have hc : (N.choose (j+1) : ℝ)*(j+1) = (N.choose j : ℝ)*((N-j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq N j
  have hcross : (b (j+1) : ℝ)*(N.choose j : ℝ) ≤ ((b j : ℝ)+(E j : ℝ))*(N.choose (j+1) : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right (by positivity : (0 : ℝ) < j+1)).mp
    calc
      _ = ((b (j+1) : ℝ)*(j+1))*(N.choose j : ℝ) := by ring
      _ ≤ (((b j : ℝ)+(E j : ℝ))*((N-j : ℕ) : ℝ))*(N.choose j : ℝ) :=
        mul_le_mul_of_nonneg_right hi hp.le
      _ = ((b j : ℝ)+(E j : ℝ))*((N.choose j : ℝ)*((N-j : ℕ) : ℝ)) := by ring
      _ = _ := by rw [← hc]; ring
  have hratio : (b (j+1) : ℝ)/(N.choose (j+1) : ℝ) ≤ ((b j : ℝ)+(E j : ℝ))/(N.choose j : ℝ) :=
    (div_le_div_iff₀ hp' hp).mpr hcross
  have hcount : (monoCount N j : ℝ) ≤ (j+1)*(N.choose j : ℝ) := by
    exact_mod_cast cumulative_choose_le N j (by omega)
  have hEb : (E j : ℝ) ≤ e*(j+1)*(N.choose j : ℝ) :=
    (hE j (by omega)).trans (by nlinarith [mul_le_mul_of_nonneg_left hcount he])
  have hEr : (E j : ℝ)/(N.choose j : ℝ) ≤ e*(j+1) := (div_le_iff₀ hp).mpr hEb
  rw [add_div] at hratio
  linarith

/-- The numerical conclusion of Appendix B.1 from its approximate incidence hypothesis. -/
theorem cumulative_bound (N K k : ℕ) (hKN : 2*K < N) (hk : k ≤ K)
    (b E : ℕ → ℕ) (e : ℝ) (he : 0 ≤ e)
    (hinc : ∀ j < K, b (j+1)*(j+1) ≤ (b j+E j)*(N-j))
    (hE : ∀ j ≤ K, (E j : ℝ) ≤ e*(monoCount N j : ℝ)) :
    (monoCount N k : ℝ)/(monoCount N K : ℝ)*(∑ j ∈ range (K+1), (b j : ℝ))
        -(N : ℝ)^2*e*(monoCount N k : ℝ) ≤ ∑ j ∈ range (k+1), (b j : ℝ) := by
  let δ := fun j => (b j : ℝ)/(N.choose j : ℝ)
  have hstep (j : ℕ) (hj : j < K) : δ (j+1) ≤ δ j+e*N := by
    have h := density_step N K hKN b E e he hinc hE j hj
    have hn : (j : ℝ)+1 ≤ N := by exact_mod_cast (show j+1 ≤ N by omega)
    dsimp only [δ]
    nlinarith [mul_le_mul_of_nonneg_left hn he]
  have hpair := ProofComplexity.ApproximateCumulativeRatios.density_drift δ N K (by omega) e he hstep
  have hw (i : ℕ) (hi : i ≤ K) : (0 : ℝ) < (N.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ N)
  have hcum := ProofComplexity.ApproximateCumulativeRatios.cumulative_comparison
    (fun j => (b j : ℝ)) (fun j => (N.choose j : ℝ)) k K hk hw
    (e*(N : ℝ)^2) (mul_nonneg he (sq_nonneg _))
    (fun i hi j hkj hj => hpair i (hi.trans hk) j (by omega) hj)
  have hkpos : (0 : ℝ) < (monoCount N k : ℝ) := by exact_mod_cast monoCount_pos N k
  have hM : ∀ j, (∑ i ∈ range (j+1), (N.choose i : ℝ)) = (monoCount N j : ℝ) := by
    intro j
    rw [monoCount,Nat.cast_sum]
  rw [hM,hM] at hcum
  have h := mul_le_mul_of_nonneg_right hcum hkpos.le
  rw [add_mul,div_mul_cancel₀ _ hkpos.ne'] at h
  have hl : ((∑ j ∈ range (K+1), (b j : ℝ))/(monoCount N K : ℝ))*(monoCount N k : ℝ) =
      (monoCount N k : ℝ)/(monoCount N K : ℝ)*(∑ j ∈ range (K+1), (b j : ℝ)) := by ring
  rw [hl] at h
  nlinarith

end AC02Frege.ApproximateBinomialRatios
end

section
-- Inlined Solutions.AdmissibleDegreeComparison

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.AdmissibleDegreeComparison

open Module MvPolynomial AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip
open AdmissibleErrorSpaces StandardMonomialFamilies LinearStandardMonomials BooleanFamilyIncidence

local instance variableWellFounded (n : ℕ) : WellFoundedGT (Fin n) :=
  ⟨Finite.wellFounded_of_trans_of_irrefl _⟩

lemma leading_degree {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) (S : Finset (Fin n))
    (h : MonomialOrder.degLex.degree p = Finsupp.indicator S (fun _ _ => 1)) :
    p.totalDegree = S.card := by
  rw [← MvPolynomial.degree_degLexDegree, h]
  have hs : (Finsupp.indicator S (fun _ _ => (1 : ℕ))).support = S := by
    ext i
    simp [Finsupp.mem_support_iff, Finsupp.indicator_apply]
  simp [Finsupp.degree, hs, Finsupp.indicator_apply]

lemma multiply_variable {n s K r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) (hu : ∀ i, (u i).totalDegree ≤ r)
    (hD : ((K+P.totalDegree+r : ℕ) : ℕ∞) ≤ D)
    (f : MvPolynomial (Fin n) (ZMod 2)) (hf : f ∈ lineSpace C P u)
    (hdeg : f.totalDegree < K) (v : Fin n) : ML (f*X v) ∈ lineSpace C P u := by
  have hs := (mem_lineSpace C P u f).mp hf
  apply (mem_lineSpace C P u _).mpr
  refine ⟨ml_multilinear _, ?_⟩
  intro i
  have hp : (ML (f*P*u i)).totalDegree ≤ f.totalDegree+P.totalDegree+r :=
    (ml_totalDegree_le _).trans ((totalDegree_mul _ _).trans
      (Nat.add_le_add_left (hu i) _)) |>.trans (by
        have h := totalDegree_mul f P
        omega)
  have hx : IsMultilinear (X v : MvPolynomial (Fin n) (ZMod 2)) := by
    simpa [xMon] using xMon_multilinear ({v} : Finset (Fin n))
  have hb' : (((ML (f*P*u i)).totalDegree + (X v : MvPolynomial (Fin n) (ZMod 2)).totalDegree : ℕ) : ℕ∞) ≤
      ((K+P.totalDegree+r : ℕ) : ℕ∞) := by
    rw [totalDegree_X]
    exact_mod_cast (show (ML (f*P*u i)).totalDegree+1 ≤ K+P.totalDegree+r by omega)
  have hc := hC.2 _ (hs.2 i) (X v) hx (hb'.trans hD)
  have he : ML (ML (f*X v)*P*u i) = ML (ML (f*P*u i)*X v) := by
    apply multilinear_ext (ml_multilinear _) (ml_multilinear _)
    intro x
    simp only [eval_ml, map_mul]
    ring
  rw [he]
  exact hc

lemma divisor_counted {n s K r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) (hu : ∀ i, (u i).totalDegree ≤ r)
    (hD : ((K+P.totalDegree+r : ℕ) : ℕ∞) ≤ D)
    (T S : Finset (Fin n)) (hT : T ∈ family (lineSpace C P u))
    (hST : S ⊆ T) (hcard : S.card+1=T.card) (hTK : T.card ≤ K) :
    S ∈ family (lineSpace C P u) := by
  classical
  have ht := (Finset.mem_filter.mp hT).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro p hp hn hd
  have hpd := leading_degree p S hd
  obtain ⟨v,hv,rfl⟩ := Finset.exists_eq_insert_iff.mpr ⟨hST,hcard⟩
  have hm := multiply_variable C hC P u hu hD p hp (by omega) v
  obtain ⟨hmn,hmd⟩ := BooleanLeadingMonomials.leading_extension MonomialOrder.degLex hn S hd v hv
  exact ht _ hm hmn hmd

lemma error_count_sum {n s j : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2)) (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) :
    cErrC C u P j = ∑ i ∈ Finset.range (j+1), (layer (family (lineSpace C P u)) i).card := by
  have h := codimension_eq_card (lineSpace C P u)
    (fun p hp => ((mem_lineSpace C P u p).mp hp).1) j
  have hn := error_rank_nullity C P u (j := j)
  have he : cErrC C u P j = Nat.card (StandardIndex (lineSpace C P u) j) := by omega
  rw [he, ← StandardMonomialFamilies.cumulative_card, BooleanFamilyIncidence.cumulative_card]

theorem comparison {n s K k r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) (hu : ∀ i, (u i).totalDegree ≤ r)
    (hD : ((K+P.totalDegree+r : ℕ) : ℕ∞) ≤ D) (hKn : 2*K<n) (hkK : k≤K) :
    (monoCount n k : ℝ)/(monoCount n K : ℝ)*(cErrC C u P K : ℝ) ≤ (cErrC C u P k : ℝ) := by
  classical
  let A := family (lineSpace C P u)
  let b := fun j => (layer A j).card
  have hinc (j : ℕ) (hj : j<K) : b (j+1)*(j+1) ≤ (b j+0)*(n-j) := by
    have h := incidence A A j (by
      intro T hT S hST hSj
      have ht := Finset.mem_filter.mp hT
      exact divisor_counted C hC P u hu hD T S ht.1 hST (by omega) (by omega))
    simpa only [Fintype.card_fin, Nat.add_zero] using h
  have h := ApproximateBinomialRatios.cumulative_bound n K k hKn hkK b (fun _ => 0) 0
    le_rfl hinc (by intro j hj; simp)
  have hs (j : ℕ) : (∑ i ∈ Finset.range (j+1), (b i : ℝ)) = (cErrC C u P j : ℝ) := by
    rw [error_count_sum, Nat.cast_sum]
  rw [hs, hs] at h
  simpa using h

end AC02Frege.Supplement.AdmissibleDegreeComparison
end

section
-- Inlined Solutions.AdmissibleOneFactorAlgebra

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.AdmissibleOneFactorAlgebra

open Module MvPolynomial AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip
open AdmissibleQuotient AdmissibleErrorSpaces

noncomputable def combination {n s : ℕ} (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (a : Fin s → ZMod 2) : MvPolynomial (Fin n) (ZMod 2) := ∑ i, a i • u i

lemma combination_degree {n s r : ℕ} (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, (u i).totalDegree ≤ r) (a : Fin s → ZMod 2) :
    (combination u a).totalDegree ≤ r := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (hu i)

lemma factor_degree {n s r : ℕ} (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, (u i).totalDegree ≤ r) (a : Fin s → ZMod 2) :
    (1+combination u a).totalDegree ≤ r :=
  (totalDegree_add _ _).trans (max_le (by simp) (combination_degree u hu a))

lemma complement_zero {n : ℕ} (t : MvPolynomial (Fin n) (ZMod 2)) : ML (t*(1+t)) = 0 := by
  rw [mul_add, mul_one, map_add, ml_square]
  exact CharTwo.add_self_eq_zero _

lemma remainder_combination {n s : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (f P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) (a : Fin s → ZMod 2) :
    remainder C (f*P*combination u a) = ∑ i, a i • remainder C (f*P*u i) := by
  rw [combination, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_smul_comm, map_smul]

noncomputable def candidate {n : ℕ}
    (X : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (t : MvPolynomial (Fin n) (ZMod 2)) :
    X →ₗ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) :=
  ML.comp ((LinearMap.mulRight (ZMod 2) t).domRestrict X)

lemma candidate_in_new {n s K r : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) (hu : ∀ i, (u i).totalDegree ≤ r)
    (a : Fin s → ZMod 2) (hrK : r ≤ K) (x : SemAC02.Ble (Fin n) (K-r)) :
    candidate (SemAC02.Ble (Fin n) (K-r)) (combination u a) x ∈
      SemAC02.Ble (Fin n) K ⊓ lineSpace C (P*(1+combination u a)) u := by
  classical
  let t := combination u a
  change ML (x.1*t) ∈ _
  have hx := (SemAC02.BooleanDegreeSpaces.mem_Ble_iff (K-r) x.1).mp x.2
  have hdeg : (ML (x.1*t)).totalDegree ≤ K :=
    (ml_totalDegree_le _).trans ((totalDegree_mul _ _).trans
      ((Nat.add_le_add hx.2 (combination_degree u hu a)).trans (by omega)))
  refine ⟨(SemAC02.BooleanDegreeSpaces.mem_Ble_iff K _).mpr ⟨ml_multilinear _,hdeg⟩, ?_⟩
  apply (mem_lineSpace C _ u _).mpr
  refine ⟨ml_multilinear _, ?_⟩
  intro i
  apply (remainder_zero_iff C _).mp
  calc
    _ = remainder C (ML (x.1*t)*(P*u i*(1+t))) := by congr 1; ring
    _ = remainder C ((x.1*t)*(P*u i*(1+t))) := remainder_mul_ml_left C _ _
    _ = remainder C ((x.1*P*u i)*(t*(1+t))) := by congr 1; ring
    _ = remainder C ((x.1*P*u i)*ML (t*(1+t))) := (remainder_mul_ml_right C _ _).symm
    _ = 0 := by rw [complement_zero, mul_zero, map_zero]

lemma old_solutions_persist {n s K r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) (hu : ∀ i, (u i).totalDegree ≤ r)
    (a : Fin s → ZMod 2) (hD : ((P.totalDegree+K+2*r : ℕ) : ℕ∞) ≤ D)
    (f : MvPolynomial (Fin n) (ZMod 2))
    (hf : f ∈ SemAC02.Ble (Fin n) K ⊓ lineSpace C P u) :
    f ∈ lineSpace C (P*(1+combination u a)) u := by
  have hs := (mem_lineSpace C P u f).mp hf.2
  have hd := ((SemAC02.BooleanDegreeSpaces.mem_Ble_iff K f).mp hf.1).2
  apply (mem_lineSpace C _ u f).mpr
  refine ⟨hs.1, ?_⟩
  intro i
  have hp : (ML (f*P*u i)).totalDegree ≤ K+P.totalDegree+r :=
    (ml_totalDegree_le _).trans ((totalDegree_mul _ _).trans
      ((Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add_right hd _)) (hu i))))
  have hq : (ML (1+combination u a)).totalDegree ≤ r :=
    (ml_totalDegree_le _).trans (factor_degree u hu a)
  have hbudget' : (((ML (f*P*u i)).totalDegree + (ML (1+combination u a)).totalDegree : ℕ) : ℕ∞) ≤
      ((P.totalDegree+K+2*r : ℕ) : ℕ∞) := by
    exact_mod_cast (show (ML (f*P*u i)).totalDegree + (ML (1+combination u a)).totalDegree ≤
      P.totalDegree+K+2*r by omega)
  have hc := hC.2 _ (hs.2 i) (ML (1+combination u a)) (ml_multilinear _) (hbudget'.trans hD)
  have he : ML (f*(P*(1+combination u a))*u i) =
      ML (ML (f*P*u i)*ML (1+combination u a)) := by
    rw [ml_mul_left, ml_mul_right]
    congr 1
    ring
  rw [he]
  exact hc

lemma combined_map {n s : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) (a : Fin s → ZMod 2)
    (X : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) :
    (∑ i, a i • errorMap C P (u i) X) = errorMap C P (combination u a) X := by
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change (∑ i, a i • remainder C (x.1*(P*u i))) = remainder C (x.1*(P*combination u a))
  simpa only [mul_assoc] using (remainder_combination C x.1 P u a).symm

lemma candidate_relation {n s : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2)) (a : Fin s → ZMod 2)
    (X : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (x : X)
    (hx : candidate X (combination u a) x ∈ lineSpace C P u) :
    errorMap C P (combination u a) X x = 0 := by
  classical
  let t := combination u a
  have hs := ((mem_lineSpace C P u _).mp hx).2
  change ∀ i, ML (ML (x.1*t)*P*u i) ∈ C at hs
  have hz : remainder C (ML (x.1*t)*P*t) = 0 := by
    rw [remainder_combination]
    apply Finset.sum_eq_zero
    intro i hi
    rw [(remainder_zero_iff C _).mpr (hs i), smul_zero]
  change remainder C (x.1*(P*t)) = 0
  calc
    _ = remainder C ((x.1*P)*t) := by congr 1; ring
    _ = remainder C ((x.1*P)*t*t) := (remainder_square_mul C _ _).symm
    _ = remainder C ((x.1*t)*(P*t)) := by congr 1; ring
    _ = remainder C (ML (x.1*t)*(P*t)) := (remainder_mul_ml_left C _ _).symm
    _ = _ := by simpa only [mul_assoc] using hz

end AC02Frege.Supplement.AdmissibleOneFactorAlgebra
end

section
-- Inlined Solutions.PangFactorization

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.PangFactorization

open Matrix MvPolynomial

/-- A binary certificate for Pang's Frobenius kernel condition. The auxiliary maps need only
satisfy their identities on the images of the given matrices. -/
theorem pencil_factorization {K ι p q : Type} [Field K] [CharP K 2] [Fintype p]
    (H : ι → Matrix p p K) (M : ι → Matrix p q K)
    (hdiag : ∀ i, H i*M i = M i) (hcross : ∀ i j, H i*M j = H j*M i)
    (θ : ι → K) (S : Finset ι) :
    (∑ i ∈ S, θ i • H i)*(∑ i ∈ S, θ i • M i) = ∑ i ∈ S, (θ i)^2 • M i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    have hdiag' : (θ i • H i)*(θ i • M i) = (θ i)^2 • M i := by
      rw [Matrix.smul_mul,Matrix.mul_smul,hdiag]
      simp only [smul_smul,pow_two]
    have hcross' : (θ i • H i)*(∑ j ∈ S, θ j • M j) =
        (∑ j ∈ S, θ j • H j)*(θ i • M i) := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,hcross i j]
      simp only [smul_smul,mul_comm]
    have hz : (θ i • H i)*(∑ j ∈ S, θ j • M j)+
        (∑ j ∈ S, θ j • H j)*(θ i • M i) = 0 := by
      rw [hcross']
      ext r j
      exact CharTwo.add_self_eq_zero _
    calc
      _ = (θ i • H i)*(θ i • M i)+
          ((θ i • H i)*(∑ j ∈ S, θ j • M j)+(∑ j ∈ S, θ j • H j)*(θ i • M i))+
          (∑ j ∈ S, θ j • H j)*(∑ j ∈ S, θ j • M j) := by
        simp only [Matrix.add_mul,Matrix.mul_add]
        abel
      _ = _ := by rw [hdiag',hz,ih,add_zero]

/-- The factorization directly verifies the kernel hypothesis over the formal coefficient field. -/
theorem binary_kernel_condition {s p q : ℕ}
    (H : Fin s → Matrix (Fin p) (Fin p) (ZMod 2))
    (M : Fin s → Matrix (Fin p) (Fin q) (ZMod 2))
    (hdiag : ∀ i, H i*M i = M i) (hcross : ∀ i j, H i*M j = H j*M i) :
    let P := MvPolynomial (Fin s) (ZMod 2)
    let E := FractionRing P
    let f := algebraMap (ZMod 2) E
    let θ := fun i => algebraMap P E (X i)
    ∀ v, (∑ i, θ i • (M i).map f) *ᵥ v = 0 →
      (∑ i, (θ i)^2 • (M i).map f) *ᵥ v = 0 := by
  intro P E f θ v hv
  have hd (i) : (H i).map f*(M i).map f = (M i).map f := by
    rw [← Matrix.map_mul,hdiag]
  have hc (i j) : (H i).map f*(M j).map f = (H j).map f*(M i).map f := by
    rw [← Matrix.map_mul,← Matrix.map_mul,hcross]
  have he := pencil_factorization (fun i => (H i).map f) (fun i => (M i).map f) hd hc θ Finset.univ
  rw [← he,← Matrix.mulVec_mulVec,hv]
  exact Matrix.mulVec_zero _

end AC02Frege.PangFactorization
end

section
-- Inlined Solutions.LinearPang

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.LinearPang

open Module Matrix

lemma matrix_rank {X W : Type} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) X] [Module.Finite (ZMod 2) W]
    (f : X →ₗ[ZMod 2] W) :
    ((LinearMap.toMatrix (finBasis (ZMod 2) X) (finBasis (ZMod 2) W)) f).rank =
      finrank (ZMod 2) f.range := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (finBasis (ZMod 2) W) (finBasis (ZMod 2) X),Matrix.toLin_toMatrix]

/-- The linear-map form of Pang's lemma when the common kernel is zero. -/
theorem half_rank_of_joint_injective {X W : Type} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) X] [Module.Finite (ZMod 2) W]
    (s : ℕ) (M : Fin s → X →ₗ[ZMod 2] W) (H : Fin s → W →ₗ[ZMod 2] W)
    (hdiag : ∀ i, (H i).comp (M i) = M i) (hcross : ∀ i j, (H i).comp (M j) = (H j).comp (M i))
    (hinj : ∀ x : X, (∀ i, M i x = 0) → x = 0) :
    ∃ a : Fin s → ZMod 2, (finrank (ZMod 2) X : ℝ)/2 ≤
      (finrank (ZMod 2) (∑ i, a i • M i).range : ℝ) := by
  classical
  let bX := finBasis (ZMod 2) X
  let bW := finBasis (ZMod 2) W
  let A := fun i => (LinearMap.toMatrix bX bW) (M i)
  let B := fun i => (LinearMap.toMatrix bW bW) (H i)
  have hdiag' (i) : B i*A i = A i := by
    rw [← LinearMap.toMatrix_comp bX bW bW,hdiag]
  have hcross' (i j) : B i*A j = B j*A i := by
    rw [← LinearMap.toMatrix_comp bX bW bW,← LinearMap.toMatrix_comp bX bW bW,hcross]
  let S := Matrix.of (fun (ik : Fin s × Fin (finrank (ZMod 2) W)) (j : Fin (finrank (ZMod 2) X)) => A ik.1 ik.2 j)
  have heval (i) (v : Fin (finrank (ZMod 2) X) → ZMod 2) :
      A i *ᵥ v = bW.equivFun (M i (bX.equivFun.symm v)) := by
    have h := LinearMap.toMatrix_mulVec_repr bX bW (M i) (bX.equivFun.symm v)
    simpa only [← Module.Basis.equivFun_apply,LinearEquiv.apply_symm_apply] using h
  have hSker : S.mulVecLin.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hx : bX.equivFun.symm v = 0 := by
      apply hinj
      intro i
      apply bW.equivFun.injective
      rw [map_zero,← heval]
      funext r
      exact congrFun hv (i,r)
    have hv0 := congrArg bX.equivFun hx
    simpa only [LinearEquiv.apply_symm_apply,map_zero] using hv0
  have hSrank : S.rank = finrank (ZMod 2) X := by
    rw [Matrix.rank,LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hSker),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨_,_,a,ha⟩ := AC02Frege.theorem_A_5_pang_matrix_lemma A
    (PangFactorization.binary_kernel_condition B A hdiag' hcross')
  refine ⟨a,?_⟩
  have hsum : (∑ i, a i • A i) = (LinearMap.toMatrix bX bW) (∑ i, a i • M i) := by
    rw [map_sum]
    simp only [map_smul]
    rfl
  change (S.rank : ℝ)/2 ≤ ((∑ i, a i • A i).rank : ℝ) at ha
  rw [hSrank,hsum,matrix_rank] at ha
  exact ha

/-- The general linear-map form, obtained by restricting the domain to a complement of the
common kernel. The rank of the chosen combination can only increase on the full domain. -/
theorem half_joint_rank {X W : Type} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) X] [Module.Finite (ZMod 2) W]
    (s : ℕ) (M : Fin s → X →ₗ[ZMod 2] W) (H : Fin s → W →ₗ[ZMod 2] W)
    (hdiag : ∀ i, (H i).comp (M i) = M i) (hcross : ∀ i j, (H i).comp (M j) = (H j).comp (M i)) :
    ∃ a : Fin s → ZMod 2,
      ((finrank (ZMod 2) X-finrank (ZMod 2) ↥(⨅ i, (M i).ker) : ℕ) : ℝ)/2 ≤
        (finrank (ZMod 2) (∑ i, a i • M i).range : ℝ) := by
  classical
  let K := ⨅ i, (M i).ker
  obtain ⟨U,hU⟩ := K.exists_isCompl
  let M' := fun i => (M i).comp U.subtype
  have hd (i) : (H i).comp (M' i) = M' i := by
    rw [← LinearMap.comp_assoc,hdiag]
  have hc (i j) : (H i).comp (M' j) = (H j).comp (M' i) := by
    rw [← LinearMap.comp_assoc,← LinearMap.comp_assoc,hcross]
  have hjoint (x : U) (hx : ∀ i, M' i x = 0) : x = 0 := by
    apply Subtype.ext
    apply (Submodule.disjoint_def.mp hU.disjoint)
    · exact (Submodule.mem_iInf _).mpr hx
    · exact x.2
  obtain ⟨a,ha⟩ := half_rank_of_joint_injective s M' H hd hc hjoint
  have hdim : finrank (ZMod 2) U = finrank (ZMod 2) X-finrank (ZMod 2) K := by
    have h := Submodule.finrank_add_eq_of_isCompl hU
    omega
  have hsum : (∑ i, a i • M' i) = (∑ i, a i • M i).comp U.subtype := by
    ext x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,M']
  have hr : finrank (ZMod 2) (∑ i, a i • M' i).range ≤
      finrank (ZMod 2) (∑ i, a i • M i).range := by
    rw [hsum]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  refine ⟨a,?_⟩
  rw [hdim] at ha
  exact ha.trans (by exact_mod_cast hr)

end AC02Frege.LinearPang
end

section
-- Inlined Solutions.LinearDimensionGain

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace ProofComplexity.LinearDimensionGain

open Module

/-- A map of candidates whose relations modulo U are killed by Phi contributes at least
rank(Phi) new dimensions beyond U in any containing finite-dimensional space. -/
theorem gain_bound {K X V W : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (U Z : Submodule K V) [Module.Finite K Z] (hUZ : U ≤ Z)
    (L : X →ₗ[K] V) (Φ : X →ₗ[K] W) (hL : ∀ x, L x ∈ Z)
    (hkill : ∀ x, L x ∈ U → Φ x = 0) :
    finrank K U+finrank K Φ.range ≤ finrank K Z := by
  let U' := U.comap Z.subtype
  let L' := L.codRestrict Z hL
  let f := U'.mkQ.comp L'
  have hker : f.ker ≤ Φ.ker := by
    intro x hx
    apply hkill x
    have hh : U'.mkQ (L' x) = 0 := hx
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hh
    exact hh
  obtain ⟨H,hH⟩ := LinearMapFactorThrough.exists_factor f Φ hker
  have hrange : Φ.range ≤ H.range := by
    rw [← hH]
    exact LinearMap.range_comp_le_range _ _
  have hr : finrank K Φ.range ≤ finrank K (Z ⧸ U') :=
    (Submodule.finrank_mono hrange).trans H.finrank_range_le
  have hmap : U'.map Z.subtype = U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hUZ hx⟩,hx,rfl⟩
  have hdimU : finrank K U' = finrank K U := by
    rw [← hmap,Submodule.finrank_map_subtype_eq]
  have hdim := Submodule.finrank_quotient_add_finrank U'
  rw [hdimU] at hdim
  omega

end ProofComplexity.LinearDimensionGain
end

section
-- Inlined Solutions.AdmissibleOneFactorGain

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.AdmissibleOneFactorGain

open Module MvPolynomial AdmissibleQuotient AdmissibleErrorSpaces AdmissibleOneFactorAlgebra

/-- The one-factor gain needs no special form of the current multilinear approximator. -/
theorem gain {n s K r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, IsMultilinear (u i) ∧ (u i).totalDegree ≤ r) (hrK : r ≤ K)
    (hD : ((P.totalDegree+K+2*r : ℕ) : ℕ∞) ≤ D) :
    ∃ a : Fin s → ZMod 2,
      (cErrC C u (ML (P*(1+∑ i, a i • u i))) K : ℝ) ≤
        (cErrC C u P K : ℝ) - (cErrC C u P (K-r) : ℝ)/2 ∧
      (dimSpan (ZsolC C u P K) : ℝ) + (cErrC C u P (K-r) : ℝ)/2 ≤
        (dimSpan (ZsolC C u (ML (P*(1+∑ i, a i • u i))) K) : ℝ) := by
  classical
  let B := SemAC02.Ble (Fin n) K
  let X := SemAC02.Ble (Fin n) (K-r)
  let U := B ⊓ lineSpace C P u
  let M := fun i => errorMap C P (u i) X
  obtain ⟨H,hd,hc⟩ := exists_certificate C hC P u hu hD
  obtain ⟨a,ha⟩ := AC02Frege.LinearPang.half_joint_rank s M H hd hc
  let t := combination u a
  let P' := P*(1+t)
  let Z := B ⊓ lineSpace C P' u
  let L := candidate X t
  let Φ := errorMap C P t X
  letI : Module.Finite (ZMod 2) Z := Module.Finite.of_injective
    (Submodule.inclusion (show Z ≤ B from inf_le_left))
    (Submodule.inclusion_injective (show Z ≤ B from inf_le_left))
  have hsum : (∑ i, a i • M i) = Φ := combined_map C P u a X
  rw [hsum] at ha
  have hcommon : cErrC C u P (K-r) =
      finrank (ZMod 2) X-finrank (ZMod 2) ↥(⨅ i, (M i).ker) := common_rank C P u
  rw [← hcommon] at ha
  have hUZ : U ≤ Z := by
    intro f hf
    exact ⟨hf.1, old_solutions_persist C hC P u (fun i => (hu i).2) a hD f hf⟩
  have hL : ∀ x : X, L x ∈ Z := by
    intro x
    exact candidate_in_new C P u (fun i => (hu i).2) a hrK x
  have hkill : ∀ x : X, L x ∈ U → Φ x = 0 := by
    intro x hx
    exact candidate_relation C P u a X x hx.2
  have hgain := ProofComplexity.LinearDimensionGain.gain_bound U Z hUZ L Φ hL hkill
  have hgainR : (finrank (ZMod 2) U : ℝ) + (finrank (ZMod 2) Φ.range : ℝ) ≤
      (finrank (ZMod 2) Z : ℝ) := by exact_mod_cast hgain
  have hdim : (finrank (ZMod 2) U : ℝ) + (cErrC C u P (K-r) : ℝ)/2 ≤
      (finrank (ZMod 2) Z : ℝ) := by linarith
  have hnold := error_rank_nullity C P u (j := K)
  have hnnew := error_rank_nullity C P' u (j := K)
  have hnoldR : (cErrC C u P K : ℝ) + (finrank (ZMod 2) U : ℝ) =
      (finrank (ZMod 2) B : ℝ) := by exact_mod_cast hnold
  have hnnewR : (cErrC C u P' K : ℝ) + (finrank (ZMod 2) Z : ℝ) =
      (finrank (ZMod 2) B : ℝ) := by exact_mod_cast hnnew
  refine ⟨a, ?_, ?_⟩
  · rw [cErr_ml]
    change (cErrC C u P' K : ℝ) ≤ _
    linarith
  · rw [solution_dim_ml, solution_dim, solution_dim]
    exact hdim

theorem theorem_A_2 {n s t : ℕ} (D : ℕ∞)
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (hC : IsAdmissible D C) (r K : ℕ) (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, IsMultilinear (u i) ∧ (u i).totalDegree ≤ r)
    (a : Fin t → Fin s → ZMod 2) (hKr : r ≤ K)
    (hdeg : (((approxProd u a).totalDegree+K+2*r : ℕ) : ℕ∞) ≤ D) :
    ∃ ε : Fin s → ZMod 2,
      (cErrC C u (ML (approxProd u a*(1+∑ i, ε i • u i))) K : ℝ) ≤
        (cErrC C u (approxProd u a) K : ℝ) - (cErrC C u (approxProd u a) (K-r) : ℝ)/2 ∧
      (dimSpan (ZsolC C u (approxProd u a) K) : ℝ) +
        (cErrC C u (approxProd u a) (K-r) : ℝ)/2 ≤
        (dimSpan (ZsolC C u (ML (approxProd u a*(1+∑ i, ε i • u i))) K) : ℝ) :=
  gain C hC (approxProd u a) u hu hKr hdeg

end AC02Frege.Supplement.AdmissibleOneFactorGain
end

section
-- Inlined Solutions.MajorityApproximationNumerics

namespace AC02Frege.MajorityApproximationNumerics

lemma eta_pos (N K r : ℕ) : 0 < etaFrac N K r := by
  have hm : (0 : ℝ) < (monoCount N (K-r) : ℝ) := by exact_mod_cast ApproximateBinomialRatios.monoCount_pos N (K-r)
  have hM : (0 : ℝ) < (monoCount N K : ℝ) := by exact_mod_cast ApproximateBinomialRatios.monoCount_pos N K
  unfold etaFrac
  positivity

lemma eta_le_half (N K r : ℕ) : etaFrac N K r ≤ (1/2 : ℝ) := by
  have hM : (0 : ℝ) < (monoCount N K : ℝ) := by exact_mod_cast ApproximateBinomialRatios.monoCount_pos N K
  have hm : (monoCount N (K-r) : ℝ) ≤ (monoCount N K : ℝ) := by
    exact_mod_cast BooleanDegreeCounts.monoCount_mono N (Nat.sub_le K r)
  unfold etaFrac
  apply (div_le_iff₀ hM).mpr
  nlinarith

lemma contraction_numerics (N M m e x z y EK Es : ℝ) (hN : 1 ≤ N) (hm : m ≤ M)
    (hM : 0 ≤ M) (he : 0 ≤ e) (α : ℝ)
    (hcomp : α*x-N^2*e*m ≤ z) (hgain : y ≤ x-(1/2)*z+EK+(1/2)*Es)
    (hEK : EK ≤ e*M) (hEs : Es ≤ e*m) : y ≤ (1-(1/2)*α)*x+2*N^2*e*M := by
  have hsq : 1 ≤ N^2 := by nlinarith
  have hsmall : e*m ≤ e*M := mul_le_mul_of_nonneg_left hm he
  have hbig : N^2*e*m ≤ N^2*e*M := mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg _) he)
  have hscale : e*M ≤ N^2*e*M := by
    have hh := mul_le_mul_of_nonneg_right hsq (mul_nonneg he hM)
    nlinarith
  nlinarith

end AC02Frege.MajorityApproximationNumerics
end

section
-- Inlined Solutions.AdmissibleApproximation

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.AdmissibleApproximation

open Module MvPolynomial AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip
open AdmissibleQuotient AdmissibleErrorSpaces AdmissibleOneFactorAlgebra

noncomputable def threshold {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (K : ℕ) : ℕ :=
  monoCount n K - finrank (ZMod 2) ↥(SemAC02.Ble (Fin n) K ⊓ C)

lemma threshold_rank_nullity {n K : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) :
    threshold C K + finrank (ZMod 2) ↥(SemAC02.Ble (Fin n) K ⊓ C) =
      finrank (ZMod 2) (SemAC02.Ble (Fin n) K) := by
  have hb : finrank (ZMod 2) (SemAC02.Ble (Fin n) K) = monoCount n K := by
    simpa only [Fintype.card_fin] using BooleanDegreeCounts.finrank_Ble (V := Fin n) K
  have hle : finrank (ZMod 2) ↥(SemAC02.Ble (Fin n) K ⊓ C) ≤
      finrank (ZMod 2) (SemAC02.Ble (Fin n) K) := Submodule.finrank_mono inf_le_left
  unfold threshold
  omega

lemma initial_count {n s K r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, IsMultilinear (u i) ∧ (u i).totalDegree ≤ r)
    (hD : ((K+r : ℕ) : ℕ∞) ≤ D) : cErrC C u 1 K ≤ threshold C K := by
  have hsub : SemAC02.Ble (Fin n) K ⊓ C ≤ SemAC02.Ble (Fin n) K ⊓ lineSpace C 1 u := by
    intro f hf
    have hm := (SemAC02.BooleanDegreeSpaces.mem_Ble_iff K f).mp hf.1
    refine ⟨hf.1, (mem_lineSpace C 1 u f).mpr ⟨hm.1, ?_⟩⟩
    intro i
    simpa only [mul_one] using hC.2 f hf.2 (u i) (hu i).1
      (cast_budget hD hm.2 (hu i).2)
  have hd := Submodule.finrank_mono hsub
  have hc := error_rank_nullity C 1 u (j := K)
  have ht := threshold_rank_nullity C (K := K)
  omega

lemma approxProd_degree {n s t r : ℕ} (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, (u i).totalDegree ≤ r) (a : Fin t → Fin s → ZMod 2) :
    (approxProd u a).totalDegree ≤ t*r := by
  apply (ml_totalDegree_le _).trans
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i : Fin t, r := Finset.sum_le_sum (fun i hi => factor_degree u hu (a i))
    _ = _ := by simp

lemma approxProd_succ {n s t : ℕ} (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (a : Fin t → Fin s → ZMod 2) (b : Fin s → ZMod 2) :
    approxProd u (Fin.cons b a) = ML (approxProd u a*(1+∑ i, b i • u i)) := by
  have hp : (∏ ν : Fin (t+1), (1+∑ i, (Fin.cons b a : Fin (t+1) → Fin s → ZMod 2) ν i • u i)) =
      (1+∑ i, b i • u i)*(∏ ν : Fin t, (1+∑ i, a ν i • u i)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  unfold approxProd
  rw [hp, ml_mul_left]
  congr 1
  ring

lemma one_step {n s K r : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (P : MvPolynomial (Fin n) (ZMod 2))
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, IsMultilinear (u i) ∧ (u i).totalDegree ≤ r)
    (hrK : r ≤ K) (hKn : 2*K<n) (hD : ((P.totalDegree+K+2*r : ℕ) : ℕ∞) ≤ D) :
    ∃ a : Fin s → ZMod 2,
      (cErrC C u (ML (P*(1+∑ i, a i • u i))) K : ℝ) ≤
        (1-etaFrac n K r)*(cErrC C u P K : ℝ) := by
  obtain ⟨a,ha,_⟩ := AdmissibleOneFactorGain.gain C hC P u hu hrK hD
  have hd' : ((K+P.totalDegree+r : ℕ) : ℕ∞) ≤ ((P.totalDegree+K+2*r : ℕ) : ℕ∞) := by
    exact_mod_cast (show K+P.totalDegree+r ≤ P.totalDegree+K+2*r by omega)
  have hc := AdmissibleDegreeComparison.comparison C hC P u (fun i => (hu i).2)
    (hd'.trans hD) hKn (Nat.sub_le K r)
  refine ⟨a, ?_⟩
  calc
    _ ≤ (cErrC C u P K : ℝ)-(cErrC C u P (K-r) : ℝ)/2 := ha
    _ ≤ (cErrC C u P K : ℝ)-
        ((monoCount n (K-r) : ℝ)/(monoCount n K : ℝ)*(cErrC C u P K : ℝ))/2 := by linarith
    _ = _ := by unfold etaFrac; ring

theorem approximation {n s K r t : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (u : Fin s → MvPolynomial (Fin n) (ZMod 2))
    (hu : ∀ i, IsMultilinear (u i) ∧ (u i).totalDegree ≤ r)
    (hrK : r ≤ K) (hKn : 2*K<n) (hD : ((K+(t+2)*r : ℕ) : ℕ∞) ≤ D) :
    ∃ a : Fin t → Fin s → ZMod 2,
      (cErrC C u (approxProd u a) K : ℝ) ≤ Real.exp (-(etaFrac n K r*t))*(threshold C K : ℝ) := by
  classical
  let η := etaFrac n K r
  let q := 1-η
  have hq : 0 ≤ q := by
    have hh := MajorityApproximationNumerics.eta_le_half n K r
    dsimp only [q, η]
    linarith
  have hDinit : ((K+r : ℕ) : ℕ∞) ≤ D := by
    have hh : ((K+r : ℕ) : ℕ∞) ≤ ((K+(t+2)*r : ℕ) : ℕ∞) := by
      exact_mod_cast (show K+r ≤ K+(t+2)*r by nlinarith)
    exact hh.trans hD
  have hi := initial_count C hC u hu hDinit
  have hbuild : ∀ m, m ≤ t → ∃ a : Fin m → Fin s → ZMod 2,
      (cErrC C u (approxProd u a) K : ℝ) ≤ q^m*(threshold C K : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨Fin.elim0, ?_⟩
      have hiR : (cErrC C u 1 K : ℝ) ≤ (threshold C K : ℝ) := by exact_mod_cast hi
      simpa only [approxProd, Finset.univ_eq_empty, Finset.prod_empty, cErr_ml, pow_zero, one_mul] using hiR
    | succ m ih =>
      intro hm
      obtain ⟨a,ha⟩ := ih (by omega)
      have hp := approxProd_degree u (fun i => (hu i).2) a
      have hd' : (((approxProd u a).totalDegree+K+2*r : ℕ) : ℕ∞) ≤
          ((K+(t+2)*r : ℕ) : ℕ∞) := by
        exact_mod_cast (show (approxProd u a).totalDegree+K+2*r ≤ K+(t+2)*r by nlinarith)
      obtain ⟨b,hb⟩ := one_step C hC (approxProd u a) u hu hrK hKn (hd'.trans hD)
      refine ⟨Fin.cons b a, ?_⟩
      rw [approxProd_succ]
      calc
        _ ≤ q*(cErrC C u (approxProd u a) K : ℝ) := hb
        _ ≤ q*(q^m*(threshold C K : ℝ)) := mul_le_mul_of_nonneg_left ha hq
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨a,ha⟩ := hbuild t le_rfl
  refine ⟨a, ha.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ Real.exp (-η)^t := pow_le_pow_left₀ hq (Real.one_sub_le_exp_neg η) t
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end AC02Frege.Supplement.AdmissibleApproximation
end

section
-- Inlined Solutions.ApproximantProducts

set_option maxHeartbeats 2000000

namespace AC02Frege.ApproximantProducts

open MvPolynomial BooleanFlip

noncomputable def product {V I : Type} (S : Finset I) (x : I → MvPolynomial V (ZMod 2))
    {m : ℕ} (a : Fin m → I → ZMod 2) : MvPolynomial V (ZMod 2) :=
  ∏ ν, (1 + ∑ i ∈ S, a ν i • x i)

lemma product_degree {V I : Type} (S : Finset I) (x : I → MvPolynomial V (ZMod 2))
    {m r : ℕ} (hx : ∀ i ∈ S, (x i).totalDegree ≤ r) (a : Fin m → I → ZMod 2) :
    (product S x a).totalDegree ≤ m*r := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ν : Fin m, r := by
      apply Finset.sum_le_sum
      intro ν hν
      apply (totalDegree_add _ _).trans
      apply max_le (by simp)
      apply totalDegree_finsetSum_le
      intro i hi
      exact (totalDegree_smul_le _ _).trans (hx i hi)
    _ = _ := by simp

/-- Telescoping the product gives bounded-degree coefficients of its complement. -/
lemma complement_certificate {V I : Type} (S : Finset I)
    (x : I → MvPolynomial V (ZMod 2)) {m r : ℕ}
    (hx : ∀ i ∈ S, (x i).totalDegree ≤ r) (a : Fin m → I → ZMod 2) :
    ∃ v : I → MvPolynomial V (ZMod 2),
      1 + product S x a = ∑ i ∈ S, v i * x i ∧
      ∀ i, (v i).totalDegree ≤ (m-1)*r := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ => 0, ?_, fun _ => by simp⟩
    simp [product, CharTwo.add_self_eq_zero]
  | succ m ih =>
    obtain ⟨v,hv,hd⟩ := ih (fun ν => a ν.succ)
    let p := product S x (fun ν : Fin m => a ν.succ)
    have hp : p.totalDegree ≤ m*r := product_degree S x hx _
    have he : product S x a = (1 + ∑ i ∈ S, a 0 i • x i)*p := by
      unfold product
      rw [Fin.prod_univ_succ]
      rfl
    refine ⟨fun i => v i + a 0 i • p, ?_, ?_⟩
    · calc
        _ = (1+p) + p*(∑ i ∈ S, a 0 i • x i) := by rw [he]; ring
        _ = _ := by
          rw [hv]
          simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, add_mul, smul_mul_assoc,
            mul_smul_comm, mul_comm p]
    · intro i
      apply (totalDegree_add _ _).trans
      apply max_le
      · exact (hd i).trans (Nat.mul_le_mul_right r (by omega))
      · simpa only [Nat.add_sub_cancel] using (totalDegree_smul_le (a 0 i) p).trans hp

end AC02Frege.ApproximantProducts
end

section
-- Inlined Solutions.FiniteCodimensionLoss

set_option maxHeartbeats 2000000

namespace ProofComplexity.FiniteCodimensionLoss

open Module

noncomputable def codim {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (B G : Submodule K M) : ℕ := finrank K B-finrank K ↥(B ⊓ G : Submodule K M)

lemma mem_finset_inf {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    (S : Finset I) (G : I → Submodule K M) (x : M) :
    x ∈ S.inf G ↔ ∀ i ∈ S, x ∈ G i := by
  rw [Finset.inf_eq_iInf]
  simp only [Submodule.mem_iInf]

/-- Intersecting finitely many constraints costs at most the sum of their ambient codimensions. -/
theorem finset_loss {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    (B : Submodule K M) [Module.Finite K B] (S : Finset I) (G : I → Submodule K M)
    (A : Submodule K M) (hAB : A ≤ B) :
    finrank K A ≤ finrank K ↥(A ⊓ S.inf G : Submodule K M)+
      ∑ i ∈ S, (finrank K B-finrank K ↥(B ⊓ G i : Submodule K M)) := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have he : (A ⊓ (∅ : Finset I).inf G : Submodule K M) = A := by
      rw [Finset.inf_empty,inf_top_eq]
    rw [he,Finset.sum_empty,add_zero]
  | @insert i S hi ih =>
    have hfirst := LinearSubspaceDimension.intersection_loss B A (G i) hAB
    have hrest := ih (A ⊓ G i) (inf_le_left.trans hAB)
    rw [Finset.inf_insert,Finset.sum_insert hi,← inf_assoc]
    omega

theorem codim_finset {K M I : Type} [Field K] [AddCommGroup M] [Module K M]
    (B : Submodule K M) [Module.Finite K B] (S : Finset I) (G : I → Submodule K M) :
    codim B (S.inf G) ≤ ∑ i ∈ S, codim B (G i) := by
  have hh := finset_loss B S G B le_rfl
  unfold codim
  omega

theorem codim_inf {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (B : Submodule K M) [Module.Finite K B] (A G : Submodule K M) :
    codim B (A ⊓ G) ≤ codim B A+codim B G := by
  have hh := LinearSubspaceDimension.intersection_loss B (B ⊓ A) G inf_le_left
  have hA : finrank K ↥(B ⊓ A : Submodule K M) ≤ finrank K B := Submodule.finrank_mono inf_le_left
  have hG : finrank K ↥(B ⊓ G : Submodule K M) ≤ finrank K B := Submodule.finrank_mono inf_le_left
  have he : ((B ⊓ A) ⊓ G : Submodule K M) = B ⊓ (A ⊓ G) := inf_assoc _ _ _
  rw [he] at hh
  unfold codim
  omega

end ProofComplexity.FiniteCodimensionLoss
end

section
-- Inlined Solutions.ResLineApproximation

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.ResLineApproximation

open Module MvPolynomial AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip
open AdmissibleQuotient AdmissibleErrorSpaces AdmissibleApproximation

noncomputable def enumerate {I : Type} (S : Finset I) : Fin (Fintype.card S) → I :=
  fun j => ((Fintype.equivFin S).symm j).1

lemma enumerate_mem {I : Type} (S : Finset I) (j : Fin (Fintype.card S)) : enumerate S j ∈ S :=
  ((Fintype.equivFin S).symm j).2

noncomputable def lineProduct {n t : ℕ} (L : RLine (Fin n))
    (a : Fin t → MvPolynomial (Fin n) (ZMod 2) → ZMod 2) : MvPolynomial (Fin n) (ZMod 2) :=
  ML (ApproximantProducts.product L id a)

noncomputable def space {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (L : RLine (Fin n)) (P : MvPolynomial (Fin n) (ZMod 2)) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) :=
  lineSpace C P (fun j => ML (enumerate L j))

lemma mem_space {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (L : RLine (Fin n)) (P f : MvPolynomial (Fin n) (ZMod 2)) :
    f ∈ space C L P ↔ IsMultilinear f ∧ ∀ u ∈ L, ML (f*P*u) ∈ C := by
  rw [space, mem_lineSpace]
  have he (u : MvPolynomial (Fin n) (ZMod 2)) : ML (f*P*ML u) = ML (f*P*u) := ml_mul_right _ _
  simp only [he]
  constructor
  · rintro ⟨hf,h⟩
    refine ⟨hf, ?_⟩
    intro u hu
    have hh := h ((Fintype.equivFin L) ⟨u,hu⟩)
    simpa only [enumerate, Equiv.symm_apply_apply] using hh
  · rintro ⟨hf,h⟩
    exact ⟨hf, fun j => h _ (enumerate_mem L j)⟩

noncomputable def rank {n : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (K : ℕ) (L : RLine (Fin n)) (P : MvPolynomial (Fin n) (ZMod 2)) : ℕ :=
  ProofComplexity.FiniteCodimensionLoss.codim (SemAC02.Ble (Fin n) K) (space C L P)

lemma rank_eq_cErr {n K : ℕ}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (L : RLine (Fin n)) (P : MvPolynomial (Fin n) (ZMod 2)) :
    rank C K L P = cErrC C (fun j => ML (enumerate L j)) P K := by
  have h := common_rank C P (fun j => ML (enumerate L j)) (j := K)
  have hn := error_rank_nullity C P (fun j => ML (enumerate L j)) (j := K)
  unfold rank ProofComplexity.FiniteCodimensionLoss.codim space
  omega

lemma lineProduct_degree {n t r : ℕ} (L : RLine (Fin n))
    (a : Fin t → MvPolynomial (Fin n) (ZMod 2) → ZMod 2)
    (hL : ∀ u ∈ L, u.totalDegree ≤ r) : (lineProduct L a).totalDegree ≤ t*r :=
  (ml_totalDegree_le _).trans (ApproximantProducts.product_degree L id hL a)

lemma lineProduct_certificate {n t r : ℕ} (L : RLine (Fin n))
    (a : Fin t → MvPolynomial (Fin n) (ZMod 2) → ZMod 2)
    (hL : ∀ u ∈ L, u.totalDegree ≤ r) :
    ∃ v : MvPolynomial (Fin n) (ZMod 2) → MvPolynomial (Fin n) (ZMod 2),
      ML (1+lineProduct L a) = ML (∑ u ∈ L, v u*u) ∧ ∀ u, (v u).totalDegree ≤ (t-1)*r := by
  obtain ⟨v,hv,hd⟩ := ApproximantProducts.complement_certificate L id hL a
  refine ⟨v, ?_, hd⟩
  change ML (1+ML (ApproximantProducts.product L id a)) = _
  rw [map_add, ml_idempotent, ← map_add, hv]
  rfl

theorem finite_set {n K r t : ℕ} {D : ℕ∞}
    (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible D C)
    (L : RLine (Fin n)) (hL : ∀ u ∈ L, u.totalDegree ≤ r)
    (hrK : r ≤ K) (hKn : 2*K<n) (hD : ((K+(t+2)*r : ℕ) : ℕ∞) ≤ D) :
    ∃ b : Fin t → MvPolynomial (Fin n) (ZMod 2) → ZMod 2,
      (rank C K L (lineProduct L b) : ℝ) ≤
        Real.exp (-(etaFrac n K r*t))*(threshold C K : ℝ) := by
  classical
  let e := Fintype.equivFin L
  let u := fun j => ML (enumerate L j)
  have hu (j) : IsMultilinear (u j) ∧ (u j).totalDegree ≤ r :=
    ⟨ml_multilinear _, (ml_totalDegree_le _).trans (hL _ (enumerate_mem L j))⟩
  obtain ⟨a,ha⟩ := approximation C hC u hu hrK hKn hD
  let b : Fin t → MvPolynomial (Fin n) (ZMod 2) → ZMod 2 :=
    fun ν p => if hp : p ∈ L then a ν (e ⟨p,hp⟩) else 0
  have hsum (ν : Fin t) : (∑ p ∈ L, b ν p • p) = ∑ j, a ν j • enumerate L j := by
    rw [← Finset.sum_coe_sort L]
    apply Fintype.sum_equiv e
    intro p
    dsimp only [b]
    rw [dif_pos p.2]
    simp only [enumerate, e, Equiv.symm_apply_apply]
  have he : lineProduct L b = approxProd u a := by
    apply multilinear_ext (ml_multilinear _) (ml_multilinear _)
    intro x
    simp only [lineProduct, ApproximantProducts.product, approxProd, id_eq, eval_ml,
      map_prod, map_add, map_one]
    apply Finset.prod_congr rfl
    intro ν hν
    rw [hsum]
    simp only [u, smul_eq_C_mul, map_sum, map_mul, eval_C, eval_ml]
  refine ⟨b, ?_⟩
  rw [rank_eq_cErr, he]
  exact ha

end AC02Frege.Supplement.ResLineApproximation
end

section
-- Inlined Solutions.AdmissibleWeightedConsequence

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.AdmissibleWeightedConsequence

open Module MvPolynomial AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip AdmissibleQuotient

def Valid {n : ℕ} (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (f p : MvPolynomial (Fin n) (ZMod 2)) : Prop := ML (f*p) ∈ C

variable {n : ℕ} (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (f : MvPolynomial (Fin n) (ZMod 2))

lemma valid_congr (p q : MvPolynomial (Fin n) (ZMod 2)) (h : ML p=ML q) :
    Valid C f p ↔ Valid C f q := by
  unfold Valid
  rw [← ml_mul_right f p, ← ml_mul_right f q, h]

lemma valid_eval (p q : MvPolynomial (Fin n) (ZMod 2))
    (h : ∀ x : Fin n → ZMod 2, eval x p=eval x q) : Valid C f p ↔ Valid C f q := by
  apply valid_congr C f
  apply multilinear_ext (ml_multilinear _) (ml_multilinear _)
  intro x
  simpa only [eval_ml] using h x

@[simp] lemma valid_zero : Valid C f 0 := by simp [Valid]

lemma valid_complement (p q : MvPolynomial (Fin n) (ZMod 2)) :
    Valid C f ((1+p)*q*p) := by
  have hc : ML (p*(1+p))=0 := by
    rw [mul_add, mul_one, map_add, ml_square, CharTwo.add_self_eq_zero]
  apply (valid_congr C f _ 0 ?_).mpr (valid_zero C f)
  calc
    _ = ML (q*(p*(1+p))) := by congr 1; ring
    _ = ML (q*ML (p*(1+p))) := (ml_mul_right _ _).symm
    _ = _ := by rw [hc, mul_zero]

lemma valid_add {p q : MvPolynomial (Fin n) (ZMod 2)}
    (hp : Valid C f p) (hq : Valid C f q) : Valid C f (p+q) := by
  change ML (f*(p+q)) ∈ C
  rw [mul_add, map_add]
  exact C.add_mem hp hq

lemma valid_sum {I : Type} (S : Finset I) (p : I → MvPolynomial (Fin n) (ZMod 2))
    (hp : ∀ i ∈ S, Valid C f (p i)) : Valid C f (∑ i ∈ S, p i) := by
  change ML (f*(∑ i ∈ S, p i)) ∈ C
  rw [Finset.mul_sum, map_sum]
  exact C.sum_mem hp

lemma valid_add_cancel {p q : MvPolynomial (Fin n) (ZMod 2)}
    (hpq : Valid C f (p+q)) (hq : Valid C f q) : Valid C f p := by
  have h := valid_add C f hpq hq
  simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero] using h

lemma valid_mul {D : ℕ∞} (hC : IsAdmissible D C) {K a b : ℕ} (hf : f.totalDegree ≤ K)
    {p q : MvPolynomial (Fin n) (ZMod 2)} (hp : Valid C f p)
    (hdp : p.totalDegree ≤ a) (hdq : q.totalDegree ≤ b)
    (hD : ((K+a+b : ℕ) : ℕ∞) ≤ D) : Valid C f (p*q) := by
  have hfp : (ML (f*p)).totalDegree ≤ K+a :=
    (ml_totalDegree_le _).trans ((totalDegree_mul _ _).trans (Nat.add_le_add hf hdp))
  have hq : (ML q).totalDegree ≤ b := (ml_totalDegree_le _).trans hdq
  have hc := hC.2 _ hp (ML q) (ml_multilinear _) (cast_budget hD hfp hq)
  change ML (f*(p*q)) ∈ C
  have he : ML (f*(p*q)) = ML (ML (f*p)*ML q) := by
    rw [ml_mul_left, ml_mul_right, mul_assoc]
  rw [he]
  exact hc

lemma valid_certificate {I : Type} (S : Finset I) {D : ℕ∞} (hC : IsAdmissible D C)
    {K a b : ℕ} (hf : f.totalDegree ≤ K) (p : MvPolynomial (Fin n) (ZMod 2))
    (x v : I → MvPolynomial (Fin n) (ZMod 2))
    (he : ML p=ML (∑ i ∈ S, v i*x i))
    (hx : ∀ i ∈ S, Valid C f (x i)) (hdx : ∀ i ∈ S, (x i).totalDegree ≤ a)
    (hdv : ∀ i ∈ S, (v i).totalDegree ≤ b) (hD : ((K+a+b : ℕ) : ℕ∞) ≤ D) :
    Valid C f p := by
  apply (valid_congr C f _ _ he).mpr
  apply valid_sum C f
  intro i hi
  rw [mul_comm]
  exact valid_mul C f hC hf (hx i hi) (hdx i hi) (hdv i hi) hD

lemma multiply_certificate {I : Type} (S : Finset I) (m p : MvPolynomial (Fin n) (ZMod 2))
    (x v : I → MvPolynomial (Fin n) (ZMod 2))
    (he : ML p=ML (∑ i ∈ S, v i*x i)) :
    ML (m*p)=ML (∑ i ∈ S, v i*(m*x i)) := by
  rw [← ml_mul_right m p, he, ml_mul_right, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

end AC02Frege.Supplement.AdmissibleWeightedConsequence
end

section
-- Inlined Solutions.ResLineTransport

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.ResLineTransport

open Module MvPolynomial AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip
open AdmissibleWeightedConsequence ResLineApproximation

variable {n K R r D : ℕ}
  (C : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) (hC : IsAdmissible (D : ℕ∞) C)
  (f : MvPolynomial (Fin n) (ZMod 2)) (hf : f.totalDegree ≤ K)

include hC hf

lemma line_absorb (L₀ : RLine (Fin n)) (P₀ P m : MvPolynomial (Fin n) (ZMod 2))
    (hL₀ : ∀ u ∈ L₀, u.totalDegree ≤ r) (hP₀ : P₀.totalDegree ≤ R) (hP : P.totalDegree ≤ R)
    (hm : m.totalDegree ≤ r)
    (hcert : ∃ v : MvPolynomial (Fin n) (ZMod 2) → MvPolynomial (Fin n) (ZMod 2),
      ML (1+P₀) = ML (∑ u ∈ L₀, v u*u) ∧ ∀ u, (v u).totalDegree ≤ R)
    (hprem : Valid C f P₀) (hx : ∀ u ∈ L₀, Valid C f ((m*P)*u))
    (hD : K+2*R+2*r ≤ D) : Valid C f (m*P) := by
  have hmP : (m*P).totalDegree ≤ r+R := (totalDegree_mul _ _).trans (Nat.add_le_add hm hP)
  have hfirst := valid_mul C f hC hf hprem hP₀ hmP
    (by exact_mod_cast (show K+R+(r+R) ≤ D by omega))
  have hsecond : Valid C f ((m*P)*(1+P₀)) := by
    obtain ⟨v,hv,hdv⟩ := hcert
    apply valid_certificate C f L₀ hC hf _ (fun u => (m*P)*u) v
      (multiply_certificate L₀ (m*P) _ _ _ hv) hx
    · intro u hu
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hmP (hL₀ u hu))
    · intro u hu
      exact hdv u
    · exact_mod_cast (show K+(r+R+r)+R ≤ D by omega)
  have hsum := valid_add C f hfirst hsecond
  have he : m*P = P₀*(m*P)+(m*P)*(1+P₀) := by
    ring_nf
    simp only [CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]
  rw [he]
  exact hsum

lemma remove_polynomial (L₀ L : RLine (Fin n)) (u : MvPolynomial (Fin n) (ZMod 2))
    (P₀ P : MvPolynomial (Fin n) (ZMod 2))
    (hL₀ : ∀ v ∈ L₀, v.totalDegree ≤ r) (hP₀ : P₀.totalDegree ≤ R) (hP : P.totalDegree ≤ R)
    (hu : u.totalDegree ≤ r) (hkeep : ∀ v ∈ L₀, v ∈ L ∨ v=u)
    (hcert : ∃ v : MvPolynomial (Fin n) (ZMod 2) → MvPolynomial (Fin n) (ZMod 2),
      ML (1+P₀) = ML (∑ v' ∈ L₀, v v'*v') ∧ ∀ v', (v v').totalDegree ≤ R)
    (hprem : Valid C f P₀) (herr : ∀ v ∈ L, Valid C f (P*v))
    (hD : K+2*R+2*r ≤ D) : Valid C f ((1+u)*P) := by
  have hm : (1+u).totalDegree ≤ r := (totalDegree_add _ _).trans (max_le (by simp) hu)
  apply line_absorb C hC f hf L₀ P₀ P (1+u) hL₀ hP₀ hP hm hcert hprem _ hD
  intro v hv
  rcases hkeep v hv with hvL | rfl
  · have hpv : (P*v).totalDegree ≤ R+r :=
      (totalDegree_mul _ _).trans (Nat.add_le_add hP (hL₀ v hv))
    have hh := valid_mul C f hC hf (herr v hvL) hpv hm
      (by exact_mod_cast (show K+(R+r)+r ≤ D by omega))
    have he : ((1+u)*P)*v = (P*v)*(1+u) := by ring
    rw [he]
    exact hh
  · exact valid_complement C f v P

omit hC hf in
lemma close_single (P u : MvPolynomial (Fin n) (ZMod 2))
    (hcomp : Valid C f ((1+u)*P)) (herr : Valid C f (P*u)) : Valid C f P := by
  have h := valid_add C f hcomp herr
  have he : (1+u)*P+P*u=P := by
    ring_nf
    simp only [CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]
  rwa [he] at h

end AC02Frege.Supplement.ResLineTransport
end

section
-- Inlined Solutions.PCMultiplication

open MvPolynomial
open AC02Frege AC02Frege.Support

theorem pc_polynomial_mul {n : ℕ} (F : LiftSAParity.CNF (Fin n)) (D : ℕ)
    (u v : MvPolynomial (Fin n) (ZMod 2)) (hu : PCDerivable F D u)
    (hdeg : u.totalDegree + v.totalDegree ≤ D) : PCDerivable F D (u * v) := by
  classical
  induction v using MvPolynomial.induction_on'' with
  | C c =>
    simpa only [mul_comm u (C c), ← smul_eq_C_mul] using pc_smul F D hu c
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
    rw [mul_add]
    exact pc_add F D (ihm (by omega)) (ihp (by omega))
  | mul_X p i ih =>
    by_cases hp : p = 0
    · simp only [hp, zero_mul, mul_zero]; exact pc_zero F D
    have hdp : (p * X i).totalDegree = p.totalDegree + 1 := by
      rw [totalDegree_mul_of_isDomain hp (X_ne_zero i), totalDegree_X]
    have hbound : u.totalDegree + p.totalDegree + 1 ≤ D := by omega
    have hmul : (u * p).totalDegree + 1 ≤ D := by
      have := totalDegree_mul u p
      omega
    simpa only [mul_assoc] using pc_mul_X F D (ih (by omega)) i hmul
end

section
-- Inlined Solutions.PCMultilinearization

open MvPolynomial AC02Frege AC02Frege.Support

private theorem ml_monomial_formula {V : Type*} (s : V →₀ ℕ) (c : ZMod 2) :
    ML (monomial s c) = monomial (sqfree s) c := by
  have h := (basisMonomials V (ZMod 2)).constr_basis (ZMod 2)
    (fun t => monomial (sqfree t) (1 : ZMod 2)) s
  have hc : monomial s c = c • monomial s (1 : ZMod 2) := by
    simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul]
  change c • ((basisMonomials V (ZMod 2)).constr (ZMod 2)
    (fun t => monomial (sqfree t) (1 : ZMod 2)) (monomial s 1)) = _
  rw [show monomial s (1 : ZMod 2) = basisMonomials V (ZMod 2) s by rfl, h]
  simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private theorem monomial_reduction {n : ℕ} (F : LiftSAParity.CNF (Fin n)) (D : ℕ)
    (s : Fin n →₀ ℕ) (c : ZMod 2) (hdeg : s.sum (fun _ e => e) ≤ D) :
    PCDerivable F D (monomial s c + monomial (sqfree s) c) := by
  classical
  induction hs : s.sum (fun _ e => e) using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hsq : ∀ i, s i ≤ 1
    · have heq : sqfree s = s := by
        ext i
        simp only [sqfree, Finsupp.mapRange_apply, min_eq_left (hsq i)]
      rw [heq, CharTwo.add_self_eq_zero]
      exact pc_zero F D
    obtain ⟨i, hi⟩ := not_forall.mp hsq
    have hi2 : 2 ≤ s i := by omega
    let r : Fin n →₀ ℕ := s - Finsupp.single i 2
    have hle : Finsupp.single i 2 ≤ s := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hi2
      · simp [Finsupp.single_apply, hj]
    have heq : r + Finsupp.single i 2 = s := tsub_add_cancel_of_le hle
    let t : Fin n →₀ ℕ := r + Finsupp.single i 1
    have hsum : r.sum (fun _ e => e) + 2 = s.sum (fun _ e => e) := by
      have h := congrArg (fun z : Fin n →₀ ℕ => z.sum (fun _ e => e)) heq
      simpa [Finsupp.sum_add_index'] using h
    have htsum : t.sum (fun _ e => e) = r.sum (fun _ e => e) + 1 := by
      simp [t, Finsupp.sum_add_index']
    have hsqeq : sqfree t = sqfree s := by
      rw [← heq]
      ext j
      by_cases hj : j = i
      · subst j
        simp only [sqfree, Finsupp.mapRange_apply, t, Finsupp.add_apply,
          Finsupp.single_eq_same]
        omega
      · simp [sqfree, Finsupp.mapRange_apply, t, Finsupp.single_apply, hj]
    have hBdeg : (X i ^ 2 + X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 2 := by
      have h := totalDegree_add (X i ^ 2 : MvPolynomial (Fin n) (ZMod 2)) (X i)
      simpa only [totalDegree_X_pow, totalDegree_X, max_eq_left (by omega : 1 ≤ 2)] using h
    have hB : PCDerivable F D (X i ^ 2 + X i) :=
      pc_axiom F D _ (Or.inr ⟨i, rfl⟩) (by omega)
    have hstep : PCDerivable F D (monomial s c + monomial t c) := by
      have hprod := pc_polynomial_mul F D (X i ^ 2 + X i) (monomial r c) hB
        (by
          have hrdeg : (monomial r c : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤
              r.sum (fun _ e => e) := totalDegree_monomial_le r c
          omega)
      have hfactor : monomial s c + monomial t c =
          monomial r c * (X i ^ 2 + X i) := by
        calc
          monomial s c + monomial t c =
            monomial (r + Finsupp.single i 2) c +
              monomial (r + Finsupp.single i 1) c := by rw [heq]
          _ = monomial r c * (X i ^ 2 + X i) := by
            simp only [monomial_add_single, pow_one, mul_add]
      rw [hfactor]
      simpa only [mul_comm] using hprod
    have htdeg : t.sum (fun _ e => e) ≤ D := by omega
    have htlt : t.sum (fun _ e => e) < k := by omega
    have hrec := ih _ htlt t htdeg rfl
    have hresult := pc_add F D hstep hrec
    simpa only [hsqeq, add_assoc, CharTwo.add_cancel_left] using hresult

theorem pc_multilinearization {n : ℕ} (F : LiftSAParity.CNF (Fin n)) (D : ℕ)
    (p : MvPolynomial (Fin n) (ZMod 2)) (hp : PCDerivable F D p) :
    PCDerivable F D (ML p) := by
  classical
  have hdiff : PCDerivable F D (p + ML p) := by
    have hmono : ∀ s ∈ p.support,
        PCDerivable F D (monomial s (coeff s p) + monomial (sqfree s) (coeff s p)) := by
      intro s hs
      exact monomial_reduction F D s (coeff s p) ((le_totalDegree hs).trans (pc_degree hp))
    have hsum : ∀ (S : Finset (Fin n →₀ ℕ)), S ⊆ p.support →
        PCDerivable F D (∑ s ∈ S,
          (monomial s (coeff s p) + monomial (sqfree s) (coeff s p))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simpa using pc_zero F D
      | @insert s S hs ih =>
        intro hsub
        rw [Finset.sum_insert hs]
        exact pc_add F D (hmono s (hsub (by simp)))
          (ih (fun a ha => hsub (by simp [ha])))
    have h := hsum p.support (fun _ h => h)
    have heq : p + ML p = ∑ s ∈ p.support,
        (monomial s (coeff s p) + monomial (sqfree s) (coeff s p)) := by
      rw [Finset.sum_add_distrib, support_sum_monomial_coeff]
      congr 1
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, ml_monomial_formula]
    rw [heq]
    exact h
  have h := pc_add F D hp hdiff
  simpa only [CharTwo.add_cancel_left] using h
end

section
-- Inlined Solutions.AdmissiblePCConsequence

set_option maxHeartbeats 2000000

namespace AC02Frege.Supplement.AdmissiblePCConsequence

open Module MvPolynomial LiftSAParity AC02Frege.BooleanAlgebra AC02Frege.Support

noncomputable def pcSpace {n : ℕ} (F : CNF (Fin n)) (D : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) where
  carrier := {p | PCDerivable F D p}
  zero_mem' := pc_zero F D
  add_mem' := pc_add F D
  smul_mem' := fun a _ hp => pc_smul F D hp a

noncomputable def consequence {n : ℕ} (F : CNF (Fin n)) (D : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) :=
  AdmissibleQuotient.BoolSpace n ⊓ pcSpace F D

lemma mem_consequence {n D : ℕ} (F : CNF (Fin n)) (p : MvPolynomial (Fin n) (ZMod 2)) :
    p ∈ consequence F D ↔ IsMultilinear p ∧ PCDerivable F D p := by
  change (p ∈ AdmissibleQuotient.BoolSpace n ∧ PCDerivable F D p) ↔ _
  rw [show p ∈ AdmissibleQuotient.BoolSpace n ↔ IsMultilinear p from mem_restrictDegree _ _ _]

theorem admissible {n D : ℕ} (F : CNF (Fin n)) : IsAdmissible (D : ℕ∞) (consequence F D) := by
  refine ⟨fun p hp => ((mem_consequence F p).mp hp).1, ?_⟩
  intro u hu v hv hd
  have hp := ((mem_consequence F u).mp hu).2
  have hd' : u.totalDegree+v.totalDegree ≤ D := by exact_mod_cast hd
  exact (mem_consequence F _).mpr
    ⟨ml_multilinear _, pc_multilinearization F D _ (pc_polynomial_mul F D u v hp hd')⟩

lemma one_not_mem {n D : ℕ} (F : CNF (Fin n)) (h : ¬ PCDerivable F D 1) :
    (1 : MvPolynomial (Fin n) (ZMod 2)) ∉ consequence F D :=
  fun hm => h ((mem_consequence F 1).mp hm).2

end AC02Frege.Supplement.AdmissiblePCConsequence
end

section
-- Inlined Solutions.MajorityIdeal

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation
open AC02Frege.BooleanBasis AC02Frege.BooleanFlip

namespace AC02Frege.MajorityIdeal

noncomputable def majorityMul (ℓ : ℕ) :
    MvPolynomial (Fin ℓ) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin ℓ) (ZMod 2) where
  toFun p := ML (majOne ℓ * p)
  map_add' p q := by rw [mul_add, map_add]
  map_smul' c p := by simp only [mul_smul_comm, map_smul, RingHom.id_apply]

theorem ideal_eq_vanishing (ℓ : ℕ) (p : MvPolynomial (Fin ℓ) (ZMod 2)) :
    p ∈ (majorityMul ℓ).range ↔ IsMultilinear p ∧
      ∀ x : Fin ℓ → ZMod 2, (Finset.univ.filter (fun i => x i = 1)).card ≤ ℓ / 2 →
        eval x p = 0 := by
  classical
  constructor
  · rintro ⟨q, rfl⟩
    change IsMultilinear (ML (majOne ℓ * q)) ∧ _
    refine ⟨ml_multilinear _, ?_⟩
    intro x hx
    change eval x (ML (majOne ℓ * q)) = 0
    rw [eval_ml, map_mul, majOne_eval, if_neg (by omega), zero_mul]
  · rintro ⟨hp, hv⟩
    refine ⟨p, ?_⟩
    change ML (majOne ℓ * p) = p
    apply multilinear_ext (ml_multilinear _) hp
    intro x
    change eval x (ML (majOne ℓ * p)) = eval x p
    rw [eval_ml, map_mul, majOne_eval]
    split_ifs with hx
    · rw [one_mul]
    · rw [zero_mul, hv x (by omega)]

theorem pointPoly_mem_heavy (ℓ : ℕ) (S : Finset (Fin ℓ)) (hS : ℓ / 2 < S.card) :
    pointPoly S ∈ monomialSpan (fun T : Finset (Fin ℓ) => ℓ / 2 < T.card) := by
  apply (mem_monomialSpan_iff _ _).mpr
  refine ⟨pointPoly_multilinear S, ?_⟩
  intro s hs
  have hml := pointPoly_multilinear S s hs
  rw [pointPoly_factor] at hs
  have hd := support_mul_xMon_degree S _ s hs
  rw [squarefree_sum s hml] at hd
  omega

theorem vanishing_mem_heavy (ℓ : ℕ) (p : MvPolynomial (Fin ℓ) (ZMod 2))
    (hp : IsMultilinear p)
    (hv : ∀ x : Fin ℓ → ZMod 2,
      (Finset.univ.filter (fun i => x i = 1)).card ≤ ℓ / 2 → eval x p = 0) :
    p ∈ monomialSpan (fun T : Finset (Fin ℓ) => ℓ / 2 < T.card) := by
  classical
  rw [point_interpolation p hp]
  apply Submodule.sum_mem
  intro S _
  by_cases hS : ℓ / 2 < S.card
  · exact Submodule.smul_mem _ _ (pointPoly_mem_heavy ℓ S hS)
  · have hz := hv (fun i => if i ∈ S then (1 : ZMod 2) else 0)
      (by simpa only [ones_of_point] using Nat.le_of_not_gt hS)
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

theorem ideal_eq_heavy (ℓ : ℕ) :
    (majorityMul ℓ).range = monomialSpan (fun T : Finset (Fin ℓ) => ℓ / 2 < T.card) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨hml, hv⟩ := (ideal_eq_vanishing ℓ p).mp hp
    exact vanishing_mem_heavy ℓ p hml hv
  · apply Submodule.span_le.mpr
    rintro p ⟨S, hS, rfl⟩
    refine ⟨xMon S, ?_⟩
    change ML (majOne ℓ * xMon S) = xMon S
    rw [mul_comm]
    exact heavy_monomial_absorbs_majority ℓ S hS

theorem light_inter_ideal (ℓ : ℕ) (p : MvPolynomial (Fin ℓ) (ZMod 2))
    (hp : p ∈ monomialSpan (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2))
    (hi : p ∈ (majorityMul ℓ).range) : p = 0 := by
  rw [ideal_eq_heavy] at hi
  obtain ⟨_, hl⟩ := (mem_monomialSpan_iff _ _).mp hp
  obtain ⟨_, hh⟩ := (mem_monomialSpan_iff _ _).mp hi
  apply MvPolynomial.support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have := hl s hs
  have := hh s hs
  omega

end AC02Frege.MajorityIdeal
end

section
-- Inlined Solutions.MajorityInjective

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation
open AC02Frege.BooleanBasis AC02Frege.BooleanFlip AC02Frege.MajorityIdeal

namespace AC02Frege.MajorityInjective

theorem flipped_weight (ℓ : ℕ) (x : Fin ℓ → ZMod 2) :
    (Finset.univ.filter (fun i => 1 + x i = 1)).card +
      (Finset.univ.filter (fun i => x i = 1)).card = ℓ := by
  classical
  have heq : Finset.univ.filter (fun i => 1 + x i = 1) =
      (Finset.univ.filter (fun i => x i = 1))ᶜ := by
    ext i
    rcases eq_zero_or_one (x i) with hi | hi <;> simp [hi, CharTwo.add_self_eq_zero]
  rw [heq, Finset.card_compl]
  have hc := Finset.card_le_univ (Finset.univ.filter (fun i => x i = 1))
  simp only [Fintype.card_fin] at *
  omega

theorem vanishing_H1_degree (ℓ : ℕ) (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin ℓ) (ZMod 2)) (hp : IsMultilinear p) (hne : p ≠ 0)
    (hv : ∀ x : Fin ℓ → ZMod 2,
      ℓ / 2 < (Finset.univ.filter (fun i => x i = 1)).card → eval x p = 0) :
    ℓ / 2 + 1 ≤ p.totalDegree := by
  classical
  by_contra hd
  have hfdeg : (flip p).totalDegree ≤ ℓ / 2 := (flip_degree_le p).trans (by omega)
  have hfml := flip_multilinear p
  have hflight := (mem_light_iff (ℓ / 2) (flip p)).mpr ⟨hfml, hfdeg⟩
  have hfideal : flip p ∈ (majorityMul ℓ).range := by
    apply (ideal_eq_vanishing ℓ (flip p)).mpr
    refine ⟨hfml, ?_⟩
    intro x hx
    rw [flip_eval]
    apply hv
    have hc := flipped_weight ℓ x
    rcases hℓ with ⟨k, hk⟩
    omega
  have hz := light_inter_ideal ℓ (flip p) hflight hfideal
  apply hne
  calc
    p = flip (flip p) := (flip_involution p hp).symm
    _ = flip 0 := congrArg (BooleanFlip.flip (V := Fin ℓ)) hz
    _ = 0 := by simp [BooleanFlip.flip]

theorem majority_injective_light (ℓ : ℕ) (hℓ : Odd ℓ)
    (v w : MvPolynomial (Fin ℓ) (ZMod 2))
    (hv : IsMultilinear v) (hdv : v.totalDegree ≤ ℓ / 2)
    (hw : IsMultilinear w) (hdw : w.totalDegree ≤ ℓ / 2)
    (heq : majorityMul ℓ v = majorityMul ℓ w) : v = w := by
  classical
  have hsum : IsMultilinear (v + w) :=
    (mem_restrictDegree (Fin ℓ) _ 1).mp ((restrictDegree (Fin ℓ) (ZMod 2) 1).add_mem
      ((mem_restrictDegree (Fin ℓ) _ 1).mpr hv) ((mem_restrictDegree (Fin ℓ) _ 1).mpr hw))
  have hd : (v + w).totalDegree ≤ ℓ / 2 :=
    (totalDegree_add _ _).trans (max_le hdv hdw)
  have hz : v + w = 0 := by
    by_contra hne
    have hl := vanishing_H1_degree ℓ hℓ (v + w) hsum hne ?_
    · omega
    · intro x hx
      have he := congrArg (eval x) heq
      change eval x (ML (majOne ℓ * v)) = eval x (ML (majOne ℓ * w)) at he
      simp only [eval_ml, map_mul, majOne_eval, if_pos hx, one_mul] at he
      rw [map_add, he, CharTwo.add_self_eq_zero]
  have he := congrArg (fun p => p + w) hz
  simpa only [CharTwo.add_cancel_right, zero_add] using he

end AC02Frege.MajorityInjective
end

section
-- Inlined Solutions.MajorityBasis

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation
open AC02Frege.BooleanBasis AC02Frege.BooleanFlip AC02Frege.MajorityIdeal
open AC02Frege.MajorityInjective

namespace AC02Frege.MajorityBasis

theorem monomialSpan_eq_span_range {V : Type*} (P : Finset V → Prop) :
    monomialSpan P = Submodule.span (ZMod 2)
      (Set.range (fun S : {S : Finset V // P S} => xMon S.1)) := by
  have hset : {p : MvPolynomial V (ZMod 2) | ∃ S : Finset V, P S ∧ p = xMon S} =
      Set.range (fun S : {S : Finset V // P S} => xMon S.1) := by
    ext p
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨S, hS⟩, rfl⟩
    · rintro ⟨S, rfl⟩
      exact ⟨S.1, S.2, rfl⟩
  exact congrArg (Submodule.span (ZMod 2)) hset

theorem monomialSpan_linearIndependent {V : Type*} (P : Finset V → Prop) :
    LinearIndependent (ZMod 2) (fun S : {S : Finset V // P S} => xMon S.1) :=
  xMon_linearIndependent.comp Subtype.val Subtype.val_injective

theorem split_light_heavy (ℓ : ℕ) (p : MvPolynomial (Fin ℓ) (ZMod 2))
    (hp : IsMultilinear p) :
    ∃ u ∈ monomialSpan (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2),
      ∃ w ∈ (majorityMul ℓ).range, p = u + w := by
  classical
  let L := monomialSpan (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2)
  let H := monomialSpan (fun S : Finset (Fin ℓ) => ℓ / 2 < S.card)
  have hmem : p ∈ L ⊔ H := by
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro s hs
    rw [squarefree_monomial s _ (hp s hs)]
    apply Submodule.smul_mem
    by_cases hd : s.support.card ≤ ℓ / 2
    · exact (show L ≤ L ⊔ H from le_sup_left) (Submodule.subset_span ⟨s.support, hd, rfl⟩)
    · exact (show H ≤ L ⊔ H from le_sup_right)
        (Submodule.subset_span ⟨s.support, by omega, rfl⟩)
  obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp hmem
  refine ⟨u, hu, w, ?_, heq.symm⟩
  rw [ideal_eq_heavy]
  exact hw

noncomputable def lightHeavyEquiv (ℓ : ℕ) (hℓ : Odd ℓ) :
    {S : Finset (Fin ℓ) // S.card ≤ ℓ / 2} ≃
      {T : Finset (Fin ℓ) // ℓ / 2 < T.card} where
  toFun S := ⟨S.1ᶜ, by
    rw [Finset.card_compl]
    have hc := Finset.card_le_univ S.1
    have hS := S.2
    simp only [Fintype.card_fin] at *
    rcases hℓ with ⟨k, hk⟩
    omega⟩
  invFun T := ⟨T.1ᶜ, by
    rw [Finset.card_compl]
    have hc := Finset.card_le_univ T.1
    have hT := T.2
    simp only [Fintype.card_fin] at *
    rcases hℓ with ⟨k, hk⟩
    omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv T := Subtype.ext (compl_compl _)

theorem majority_basis_independent (ℓ : ℕ) (hℓ : Odd ℓ) :
    LinearIndependent (ZMod 2)
      (fun S : {S : Finset (Fin ℓ) // S.card ≤ ℓ / 2} => majorityMul ℓ (xMon S.1)) := by
  apply (monomialSpan_linearIndependent (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2)).map_injOn
  intro v hv w hw heq
  have hv' : v ∈ monomialSpan (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2) := by
    rwa [monomialSpan_eq_span_range]
  have hw' : w ∈ monomialSpan (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2) := by
    rwa [monomialSpan_eq_span_range]
  obtain ⟨hvm, hvd⟩ := (mem_light_iff _ _).mp hv'
  obtain ⟨hwm, hwd⟩ := (mem_light_iff _ _).mp hw'
  exact majority_injective_light ℓ hℓ v w hvm hvd hwm hwd heq

theorem majority_basis_span (ℓ : ℕ) (hℓ : Odd ℓ) :
    (majorityMul ℓ).range = Submodule.span (ZMod 2)
      (Set.range (fun S : {S : Finset (Fin ℓ) // S.card ≤ ℓ / 2} => majorityMul ℓ (xMon S.1))) := by
  classical
  let H := monomialSpan (fun T : Finset (Fin ℓ) => ℓ / 2 < T.card)
  let B := Submodule.span (ZMod 2)
    (Set.range (fun S : {S : Finset (Fin ℓ) // S.card ≤ ℓ / 2} => majorityMul ℓ (xMon S.1)))
  have hH : H = Submodule.span (ZMod 2)
      (Set.range (fun T : {T : Finset (Fin ℓ) // ℓ / 2 < T.card} => xMon T.1)) :=
    monomialSpan_eq_span_range _
  letI : FiniteDimensional (ZMod 2) H := by
    rw [hH]
    exact FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range _)
  have hle : B ≤ H := by
    apply Submodule.span_le.mpr
    rintro p ⟨S, rfl⟩
    change majorityMul ℓ (xMon S.1) ∈ monomialSpan (fun T : Finset (Fin ℓ) => ℓ / 2 < T.card)
    rw [← ideal_eq_heavy]
    exact LinearMap.mem_range_self _ _
  have heq : Module.finrank (ZMod 2) B = Module.finrank (ZMod 2) H := by
    rw [show Module.finrank (ZMod 2) B =
      Fintype.card {S : Finset (Fin ℓ) // S.card ≤ ℓ / 2} from
        finrank_span_eq_card (majority_basis_independent ℓ hℓ)]
    rw [hH, finrank_span_eq_card (monomialSpan_linearIndependent _)]
    exact Fintype.card_congr (lightHeavyEquiv ℓ hℓ)
  have hBH := Submodule.eq_of_le_of_finrank_eq hle heq
  rw [ideal_eq_heavy]
  exact hBH.symm

theorem ideal_has_light_preimage (ℓ : ℕ) (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin ℓ) (ZMod 2)) (hp : p ∈ (majorityMul ℓ).range) :
    ∃ v, IsMultilinear v ∧ v.totalDegree ≤ ℓ / 2 ∧ majorityMul ℓ v = p := by
  classical
  let L := monomialSpan (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2)
  have heq : L.map (majorityMul ℓ) = (majorityMul ℓ).range := by
    rw [show L = Submodule.span (ZMod 2)
      (Set.range (fun S : {S : Finset (Fin ℓ) // S.card ≤ ℓ / 2} => xMon S.1)) from
        monomialSpan_eq_span_range _]
    rw [Submodule.map_span, ← Set.range_comp, majority_basis_span ℓ hℓ]
    rfl
  rw [← heq] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨hml, hd⟩ := (mem_light_iff _ _).mp hv
  exact ⟨v, hml, hd, rfl⟩

end AC02Frege.MajorityBasis
end

section
-- Inlined Solutions.MajorityExpansion

open MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation
open AC02Frege.BooleanBasis AC02Frege.BooleanFlip AC02Frege.MajorityIdeal
open AC02Frege.MajorityInjective AC02Frege.MajorityBasis

namespace AC02Frege.MajorityExpansion

theorem unique_expansion (ℓ : ℕ) (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin ℓ) (ZMod 2)) (hp : IsMultilinear p) :
    ∃! uv : MvPolynomial (Fin ℓ) (ZMod 2) × MvPolynomial (Fin ℓ) (ZMod 2),
      IsMultilinear uv.1 ∧ IsMultilinear uv.2 ∧ uv.1.totalDegree ≤ ℓ / 2 ∧
        uv.2.totalDegree ≤ ℓ / 2 ∧ p = uv.1 + majorityMul ℓ uv.2 := by
  classical
  obtain ⟨u, hu, w, hw, heq⟩ := split_light_heavy ℓ p hp
  obtain ⟨hum, hud⟩ := (mem_light_iff _ _).mp hu
  obtain ⟨v, hvm, hvd, hvp⟩ := ideal_has_light_preimage ℓ hℓ w hw
  have hpuv : p = u + majorityMul ℓ v := by rw [hvp]; exact heq
  refine ⟨(u, v), ⟨hum, hvm, hud, hvd, hpuv⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu'm, hv'm, hu'd, hv'd, heq'⟩
  have hrel : u' - u = majorityMul ℓ v - majorityMul ℓ v' := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    exact heq'.symm.trans (hpuv.trans (add_comm _ _))
  have hlight : u' - u ∈ monomialSpan (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2) :=
    Submodule.sub_mem _ ((mem_light_iff _ _).mpr ⟨hu'm, hu'd⟩) hu
  have hideal : u' - u ∈ (majorityMul ℓ).range := by
    rw [hrel]
    exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hu'eq : u' = u := sub_eq_zero.mp (light_inter_ideal ℓ (u' - u) hlight hideal)
  have hveq : majorityMul ℓ v' = majorityMul ℓ v := by
    apply add_left_cancel (a := u)
    rw [← hpuv, ← hu'eq]
    exact heq'.symm
  exact Prod.ext hu'eq (majority_injective_light ℓ hℓ v' v hv'm hv'd hvm hvd hveq)

end AC02Frege.MajorityExpansion
end

section
-- Inlined Solutions.MajorityFunctionBasis

open MvPolynomial AC02Frege Module
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation AC02Frege.BooleanBasis
open AC02Frege.MajorityIdeal AC02Frege.MajorityInjective AC02Frege.MajorityBasis
open AC02Frege.MajorityExpansion

namespace AC02Frege.MajorityFunctionBasis

abbrev LightIndex (ℓ : ℕ) := {S : Finset (Fin ℓ) // S.card ≤ ℓ / 2}

noncomputable abbrev LightSpace (ℓ : ℕ) :=
  monomialSpan (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2)

noncomputable def lightBasis (ℓ : ℕ) :
    Basis (LightIndex ℓ) (ZMod 2) (LightSpace ℓ) := by
  let b := Basis.span (monomialSpan_linearIndependent (fun S : Finset (Fin ℓ) => S.card ≤ ℓ / 2))
  exact b.map (LinearEquiv.ofEq _ _ (monomialSpan_eq_span_range _).symm)

@[simp] theorem lightBasis_coe (ℓ : ℕ) (S : LightIndex ℓ) :
    ((lightBasis ℓ S : LightSpace ℓ) : MvPolynomial (Fin ℓ) (ZMod 2)) = xMon S.1 := by
  simp only [lightBasis, Basis.map_apply]
  rw [LinearEquiv.coe_ofEq_apply]
  exact Basis.coe_span_apply _ _

noncomputable def pairEvaluation (ℓ : ℕ) :
    LightSpace ℓ × LightSpace ℓ →ₗ[ZMod 2] ((Fin ℓ → ZMod 2) → ZMod 2) where
  toFun uv x := eval x ((uv.1 : MvPolynomial (Fin ℓ) (ZMod 2)) + majorityMul ℓ uv.2)
  map_add' u v := by
    ext x
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, Pi.add_apply]
    abel
  map_smul' c u := by
    ext x
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul,
      ← smul_add, RingHom.id_apply, Pi.smul_apply]
    rw [smul_eval]
    rfl

theorem pair_polynomial_multilinear (ℓ : ℕ) (uv : LightSpace ℓ × LightSpace ℓ) :
    IsMultilinear ((uv.1 : MvPolynomial (Fin ℓ) (ZMod 2)) + majorityMul ℓ uv.2) := by
  have hu := ((mem_light_iff _ _).mp uv.1.2).1
  have hv : IsMultilinear (majorityMul ℓ uv.2) := by
    change IsMultilinear (ML (majOne ℓ * (uv.2 : MvPolynomial (Fin ℓ) (ZMod 2))))
    exact ml_multilinear _
  exact (mem_restrictDegree (Fin ℓ) _ 1).mp ((restrictDegree (Fin ℓ) (ZMod 2) 1).add_mem
    ((mem_restrictDegree (Fin ℓ) _ 1).mpr hu) ((mem_restrictDegree (Fin ℓ) _ 1).mpr hv))

theorem pairEvaluation_injective (ℓ : ℕ) (hℓ : Odd ℓ) : Function.Injective (pairEvaluation ℓ) := by
  intro u v huv
  have hpoly : (u.1 : MvPolynomial (Fin ℓ) (ZMod 2)) + majorityMul ℓ u.2 =
      (v.1 : MvPolynomial (Fin ℓ) (ZMod 2)) + majorityMul ℓ v.2 := by
    apply multilinear_ext (pair_polynomial_multilinear ℓ u) (pair_polynomial_multilinear ℓ v)
    intro x
    exact congrFun huv x
  obtain ⟨hu1m, hu1d⟩ := (mem_light_iff _ _).mp u.1.2
  obtain ⟨hu2m, hu2d⟩ := (mem_light_iff _ _).mp u.2.2
  obtain ⟨hv1m, hv1d⟩ := (mem_light_iff _ _).mp v.1.2
  obtain ⟨hv2m, hv2d⟩ := (mem_light_iff _ _).mp v.2.2
  have heq := (unique_expansion ℓ hℓ _ (pair_polynomial_multilinear ℓ u)).unique
    (y₁ := ((u.1 : MvPolynomial (Fin ℓ) (ZMod 2)), (u.2 : MvPolynomial (Fin ℓ) (ZMod 2))))
    (y₂ := ((v.1 : MvPolynomial (Fin ℓ) (ZMod 2)), (v.2 : MvPolynomial (Fin ℓ) (ZMod 2))))
    ⟨hu1m, hu2m, hu1d, hu2d, rfl⟩ ⟨hv1m, hv2m, hv1d, hv2d, hpoly⟩
  exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))

theorem pairEvaluation_surjective (ℓ : ℕ) (hℓ : Odd ℓ) : Function.Surjective (pairEvaluation ℓ) := by
  intro f
  obtain ⟨p, hp⟩ := LinearMap.range_eq_top.mp (MvPolynomial.range_evalᵢ (Fin ℓ) (ZMod 2)) f
  let p' : restrictDegree (Fin ℓ) (ZMod 2) (Fintype.card (ZMod 2) - 1) := p
  have hml : IsMultilinear p'.1 := by
    apply (mem_restrictDegree (Fin ℓ) _ 1).mp
    simpa only [ZMod.card, Nat.reduceSub] using p'.2
  obtain ⟨uv, huv, _⟩ := unique_expansion ℓ hℓ p'.1 hml
  obtain ⟨hum, hvm, hud, hvd, heq⟩ := huv
  refine ⟨(⟨uv.1, (mem_light_iff _ _).mpr ⟨hum, hud⟩⟩,
    ⟨uv.2, (mem_light_iff _ _).mpr ⟨hvm, hvd⟩⟩), ?_⟩
  ext x
  change eval x (uv.1 + majorityMul ℓ uv.2) = f x
  rw [← heq]
  exact congrFun hp x

noncomputable def pairEvaluationEquiv (ℓ : ℕ) (hℓ : Odd ℓ) :
    (LightSpace ℓ × LightSpace ℓ) ≃ₗ[ZMod 2] ((Fin ℓ → ZMod 2) → ZMod 2) :=
  LinearEquiv.ofBijective (pairEvaluation ℓ)
    ⟨pairEvaluation_injective ℓ hℓ, pairEvaluation_surjective ℓ hℓ⟩

noncomputable def blockFunctionBasis (ℓ : ℕ) (hℓ : Odd ℓ) :
    Basis (LightIndex ℓ ⊕ LightIndex ℓ) (ZMod 2) ((Fin ℓ → ZMod 2) → ZMod 2) :=
  ((lightBasis ℓ).prod (lightBasis ℓ)).map (pairEvaluationEquiv ℓ hℓ)

@[simp] theorem blockFunctionBasis_inl (ℓ : ℕ) (hℓ : Odd ℓ)
    (S : LightIndex ℓ) (x : Fin ℓ → ZMod 2) :
    blockFunctionBasis ℓ hℓ (Sum.inl S) x = eval x (xMon S.1) := by
  change eval x
    (((((lightBasis ℓ).prod (lightBasis ℓ)) (Sum.inl S)).1 : MvPolynomial (Fin ℓ) (ZMod 2)) +
      majorityMul ℓ ((((lightBasis ℓ).prod (lightBasis ℓ)) (Sum.inl S)).2)) = _
  simp only [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Submodule.coe_zero,
    map_zero, add_zero, lightBasis_coe]

@[simp] theorem blockFunctionBasis_inr (ℓ : ℕ) (hℓ : Odd ℓ)
    (S : LightIndex ℓ) (x : Fin ℓ → ZMod 2) :
    blockFunctionBasis ℓ hℓ (Sum.inr S) x = eval x (majOne ℓ) * eval x (xMon S.1) := by
  change eval x
    (((((lightBasis ℓ).prod (lightBasis ℓ)) (Sum.inr S)).1 : MvPolynomial (Fin ℓ) (ZMod 2)) +
      majorityMul ℓ ((((lightBasis ℓ).prod (lightBasis ℓ)) (Sum.inr S)).2)) = _
  simp only [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, Submodule.coe_zero,
    zero_add, lightBasis_coe]
  change eval x (ML (majOne ℓ * xMon S.1)) = _
  rw [eval_ml, map_mul]

noncomputable def allBlockFunctionBasis (n ℓ : ℕ) (hℓ : Odd ℓ) :
    Basis (Fin n → LightIndex ℓ ⊕ LightIndex ℓ) (ZMod 2)
      ((Fin n → Fin ℓ → ZMod 2) → ZMod 2) :=
  ProofComplexity.productFunctionBasis (fun _ : Fin n => blockFunctionBasis ℓ hℓ)

theorem allBlockFunctionBasis_apply (n ℓ : ℕ) (hℓ : Odd ℓ)
    (k : Fin n → LightIndex ℓ ⊕ LightIndex ℓ) (x : Fin n → Fin ℓ → ZMod 2) :
    allBlockFunctionBasis n ℓ hℓ k x = ∏ i, blockFunctionBasis ℓ hℓ (k i) (x i) := by
  exact ProofComplexity.productFunctionBasis_apply _ _ _

end AC02Frege.MajorityFunctionBasis
end

section
-- Inlined Solutions.MajorityTensorIndex

open Module MvPolynomial AC02Frege
open AC02Frege.MajorityFunctionBasis

namespace AC02Frege.MajorityTensorIndex

def tensorSection {n ℓ : ℕ} (A : Finset (Fin n × Fin ℓ)) (i : Fin n) : Finset (Fin ℓ) :=
  Finset.univ.filter (fun a => (i, a) ∈ A)

theorem section_image {n ℓ : ℕ} (A : Finset (Fin n × Fin ℓ)) (i : Fin n) :
    (tensorSection A i).image (fun a => (i, a)) = blockPart A i := by
  ext v
  rcases v with ⟨j, a⟩
  simp only [Finset.mem_image, tensorSection, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq, blockPart]
  constructor
  · rintro ⟨b, hb, hij, hba⟩
    subst j; subst b
    exact ⟨hb, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨a, ha, rfl, rfl⟩

theorem section_card {n ℓ : ℕ} (A : Finset (Fin n × Fin ℓ)) (i : Fin n) :
    (tensorSection A i).card = (blockPart A i).card := by
  rw [← section_image]
  exact (Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)).symm

abbrev GlobalLight (n ℓ : ℕ) := {A : Finset (Fin n × Fin ℓ) // A ∈ lightSets n ℓ}

def sections {n ℓ : ℕ} (A : GlobalLight n ℓ) (i : Fin n) : LightIndex ℓ :=
  ⟨tensorSection A.1 i, by
    rw [section_card]
    exact (Finset.mem_filter.mp A.2).2 i⟩

def assemble {n ℓ : ℕ} (S : Fin n → LightIndex ℓ) : Finset (Fin n × Fin ℓ) :=
  Finset.univ.filter (fun v => v.2 ∈ (S v.1).1)

@[simp] theorem section_assemble {n ℓ : ℕ} (S : Fin n → LightIndex ℓ) (i : Fin n) :
    tensorSection (assemble S) i = (S i).1 := by
  ext a
  simp [tensorSection, assemble]

@[simp] theorem assemble_sections {n ℓ : ℕ} (A : GlobalLight n ℓ) :
    assemble (sections A) = A.1 := by
  ext v
  simp [assemble, sections, tensorSection]

def lightSetEquiv (n ℓ : ℕ) : (Fin n → LightIndex ℓ) ≃ GlobalLight n ℓ where
  toFun S := ⟨assemble S, by
    simp only [lightSets, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [← section_card, section_assemble]
    exact (S i).2⟩
  invFun A := sections A
  left_inv S := by funext i; apply Subtype.ext; exact section_assemble S i
  right_inv A := Subtype.ext (assemble_sections A)

def pack {n ℓ : ℕ} (A : GlobalLight n ℓ) (J : Finset (Fin n)) :
    Fin n → LightIndex ℓ ⊕ LightIndex ℓ :=
  fun i => if i ∈ J then Sum.inr (sections A i) else Sum.inl (sections A i)

def unpackSupports {n ℓ : ℕ} (k : Fin n → LightIndex ℓ ⊕ LightIndex ℓ) :
    Fin n → LightIndex ℓ := fun i => Sum.elim id id (k i)

def unpackHeavy {n ℓ : ℕ} (k : Fin n → LightIndex ℓ ⊕ LightIndex ℓ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (k i).isRight = true)

def tensorIndexEquiv (n ℓ : ℕ) :
    (Fin n → LightIndex ℓ ⊕ LightIndex ℓ) ≃ GlobalLight n ℓ × Finset (Fin n) where
  toFun k := (lightSetEquiv n ℓ (unpackSupports k), unpackHeavy k)
  invFun AJ := pack AJ.1 AJ.2
  left_inv k := by
    funext i
    change (if i ∈ unpackHeavy k then
      Sum.inr (sections (lightSetEquiv n ℓ (unpackSupports k)) i)
      else Sum.inl (sections (lightSetEquiv n ℓ (unpackSupports k)) i)) = k i
    have hs : sections (lightSetEquiv n ℓ (unpackSupports k)) i = unpackSupports k i := by
      exact congrFun ((lightSetEquiv n ℓ).left_inv (unpackSupports k)) i
    rw [hs]
    cases h : k i <;> simp [unpackHeavy, unpackSupports, h]
  right_inv AJ := by
    rcases AJ with ⟨A, J⟩
    have hs : unpackSupports (pack A J) = sections A := by
      funext i
      simp only [unpackSupports, pack]
      split_ifs <;> rfl
    apply Prod.ext
    · change lightSetEquiv n ℓ (unpackSupports (pack A J)) = A
      rw [hs]
      exact (lightSetEquiv n ℓ).right_inv A
    · ext i
      by_cases hi : i ∈ J <;> simp [unpackHeavy, pack, hi]

end AC02Frege.MajorityTensorIndex
end

section
-- Inlined Solutions.MajorityCoordinateBasis

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFunctionBasis AC02Frege.MajorityTensorIndex

namespace AC02Frege.MajorityCoordinateBasis

noncomputable def uncurryFunctions (n ℓ : ℕ) :
    ((Fin n → Fin ℓ → ZMod 2) → ZMod 2) ≃ₗ[ZMod 2]
      ((Fin n × Fin ℓ → ZMod 2) → ZMod 2) where
  toFun f x := f (fun i a => x (i, a))
  invFun f x := f (fun v => x v.1 v.2)
  left_inv f := by funext x; rfl
  right_inv f := by funext x; rfl
  map_add' f g := rfl
  map_smul' c f := rfl

noncomputable def coordinateBasis (n ℓ : ℕ) (hℓ : Odd ℓ) :
    Basis (GlobalLight n ℓ × Finset (Fin n)) (ZMod 2)
      ((Fin n × Fin ℓ → ZMod 2) → ZMod 2) :=
  ((allBlockFunctionBasis n ℓ hℓ).reindex (tensorIndexEquiv n ℓ)).map (uncurryFunctions n ℓ)

theorem xMon_eval_blocks {n ℓ : ℕ} (A : Finset (Fin n × Fin ℓ))
    (x : Fin n × Fin ℓ → ZMod 2) :
    eval x (xMon A) = ∏ i : Fin n, eval (fun a => x (i, a)) (xMon (tensorSection A i)) := by
  classical
  simp only [xMon_eval, tensorSection, Finset.prod_filter]
  rw [← Finset.prod_product']
  simp only [Finset.univ_product_univ]
  rw [← Finset.prod_filter]
  simp

theorem hBlock_eval {n ℓ : ℕ} (i : Fin n) (x : Fin n × Fin ℓ → ZMod 2) :
    eval x (hBlock i) = eval (fun a => x (i, a)) (majOne ℓ) := by
  exact eval_rename_prod_mk _ _ _

theorem coordinateBasis_apply {n ℓ : ℕ} (hℓ : Odd ℓ) (A : GlobalLight n ℓ)
    (J : Finset (Fin n)) (x : Fin n × Fin ℓ → ZMod 2) :
    coordinateBasis n ℓ hℓ (A, J) x =
      eval x (xMon A.1) * ∏ i ∈ J, eval x (hBlock i) := by
  classical
  rw [coordinateBasis, Basis.map_apply, Basis.reindex_apply]
  change allBlockFunctionBasis n ℓ hℓ (pack A J) (fun i a => x (i, a)) = _
  rw [allBlockFunctionBasis_apply]
  have hf (i : Fin n) : blockFunctionBasis ℓ hℓ (pack A J i) (fun a => x (i, a)) =
      eval (fun a => x (i, a)) (xMon (tensorSection A.1 i)) *
        (if i ∈ J then eval x (hBlock i) else 1) := by
    unfold pack
    split_ifs with hi
    · rw [blockFunctionBasis_inr, hBlock_eval]
      exact mul_comm _ _
    · rw [blockFunctionBasis_inl, mul_one]
      rfl
  simp only [hf]
  rw [Finset.prod_mul_distrib, ← xMon_eval_blocks, ← Finset.prod_filter]
  simp

theorem eval_bind_majority {n ℓ : ℕ} (p : MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n × Fin ℓ → ZMod 2) :
    eval x (bind₁ (fun i => hBlock (ℓ := ℓ) i) p) = eval (fun i => eval x (hBlock i)) p := by
  exact eval₂Hom_bind₁ _ _ _ _

theorem coordinateBasis_polynomial {n ℓ : ℕ} (hℓ : Odd ℓ) (A : GlobalLight n ℓ)
    (J : Finset (Fin n)) (x : Fin n × Fin ℓ → ZMod 2) :
    coordinateBasis n ℓ hℓ (A, J) x =
      eval x (xMon A.1 * bind₁ (fun i => hBlock (ℓ := ℓ) i) (xMon J)) := by
  rw [map_mul, eval_bind_majority, xMon_eval J, coordinateBasis_apply]

end AC02Frege.MajorityCoordinateBasis
end

section
-- Inlined Solutions.MajorityExpansionCoordinates

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityTensorIndex AC02Frege.MajorityCoordinateBasis
open ProofComplexity.BooleanCoordinates

namespace AC02Frege.MajorityExpansionCoordinates

noncomputable def familyCoeffs {n ℓ : ℕ}
    (q : Finset (Fin n × Fin ℓ) → MvPolynomial (Fin n) (ZMod 2)) :
    GlobalLight n ℓ × Finset (Fin n) → ZMod 2 :=
  fun AJ => monoCoeffs (q AJ.1.1) AJ.2

noncomputable def coeffFamily {n ℓ : ℕ}
    (c : GlobalLight n ℓ × Finset (Fin n) → ZMod 2) :
    Finset (Fin n × Fin ℓ) → MvPolynomial (Fin n) (ZMod 2) :=
  fun A => if hA : A ∈ lightSets n ℓ then monoPoly (fun J => c (⟨A, hA⟩, J)) else 0

theorem coeffFamily_multilinear {n ℓ : ℕ}
    (c : GlobalLight n ℓ × Finset (Fin n) → ZMod 2) :
    ∀ A, IsMultilinear (coeffFamily c A) := by
  intro A
  unfold coeffFamily
  split_ifs
  · exact monoPoly_multilinear _
  · simpa only [map_zero] using ml_multilinear (0 : MvPolynomial (Fin n) (ZMod 2))

theorem coeffFamily_off_light {n ℓ : ℕ}
    (c : GlobalLight n ℓ × Finset (Fin n) → ZMod 2) :
    ∀ A ∉ lightSets n ℓ, coeffFamily c A = 0 := by
  intro A hA
  simp only [coeffFamily, dif_neg hA]

theorem familyCoeffs_coeffFamily {n ℓ : ℕ}
    (c : GlobalLight n ℓ × Finset (Fin n) → ZMod 2) :
    familyCoeffs (coeffFamily c) = c := by
  classical
  funext AJ
  rcases AJ with ⟨A, J⟩
  simp only [familyCoeffs, coeffFamily, dif_pos A.2, monoCoeffs_poly]

theorem coeffFamily_familyCoeffs {n ℓ : ℕ}
    (q : Finset (Fin n × Fin ℓ) → MvPolynomial (Fin n) (ZMod 2))
    (hq : ∀ A, IsMultilinear (q A)) (hz : ∀ A ∉ lightSets n ℓ, q A = 0) :
    coeffFamily (familyCoeffs q) = q := by
  classical
  funext A
  unfold coeffFamily
  split_ifs with hA
  · change monoPoly (monoCoeffs (q A)) = q A
    rw [monoPoly_coeffs, ml_of_multilinear _ (hq A)]
  · exact (hz A hA).symm

theorem eval_as_monoCoeffs {V : Type} [Fintype V]
    (p : MvPolynomial V (ZMod 2)) (hp : IsMultilinear p) (x : V → ZMod 2) :
    eval x p = ∑ S : Finset V, monoCoeffs p S * ∏ i ∈ S, x i := by
  classical
  conv_lhs => rw [monoCoeffs_sum p hp]
  simp only [map_sum, smul_eval, xMon_eval]

theorem eval_expand_as_basis {n ℓ : ℕ} (hℓ : Odd ℓ)
    (q : Finset (Fin n × Fin ℓ) → MvPolynomial (Fin n) (ZMod 2))
    (hq : ∀ A, IsMultilinear (q A)) :
    (fun x : Fin n × Fin ℓ → ZMod 2 => eval x (expand q)) =
      (coordinateBasis n ℓ hℓ).equivFun.symm (familyCoeffs q) := by
  classical
  rw [Basis.equivFun_symm_apply]
  funext x
  simp only [expand, eval_ml, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort (lightSets n ℓ)]
  apply Finset.sum_congr rfl
  intro A _
  rw [map_mul, eval_bind_majority, eval_as_monoCoeffs _ (hq A.1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [coordinateBasis_apply]
  change eval x (xMon A.1) * (monoCoeffs (q A.1) J * _) =
    monoCoeffs (q A.1) J * (eval x (xMon A.1) * _)
  ring

theorem majority_expansion {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) : ∃! q, IsExpansion p q := by
  classical
  let b := coordinateBasis n ℓ hℓ
  let f : (Fin n × Fin ℓ → ZMod 2) → ZMod 2 := fun x => eval x p
  let c := b.equivFun f
  have heval : (fun x : Fin n × Fin ℓ → ZMod 2 => eval x (expand (coeffFamily c))) = f := by
    rw [eval_expand_as_basis hℓ _ (coeffFamily_multilinear c), familyCoeffs_coeffFamily]
    exact b.equivFun.symm_apply_apply f
  refine ⟨coeffFamily c, ⟨coeffFamily_multilinear c, coeffFamily_off_light c, ?_⟩, ?_⟩
  · apply multilinear_ext (ml_multilinear _) (ml_multilinear _)
    intro x
    rw [eval_ml p x]
    exact congrFun heval x
  · intro q hq
    obtain ⟨hml, hz, hexp⟩ := hq
    have hcrepr : familyCoeffs q = c := by
      apply b.equivFun.symm.injective
      rw [← eval_expand_as_basis hℓ q hml]
      change (fun x : Fin n × Fin ℓ → ZMod 2 => eval x (expand q)) = b.equivFun.symm (b.equivFun f)
      rw [b.equivFun.symm_apply_apply]
      funext x
      rw [hexp, eval_ml]
    calc
      q = coeffFamily (familyCoeffs q) := (coeffFamily_familyCoeffs q hml hz).symm
      _ = coeffFamily c := congrArg coeffFamily hcrepr

end AC02Frege.MajorityExpansionCoordinates
end

section
-- Inlined Solutions.MajorityGrading

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanBasis AC02Frege.MajorityFoundation
open AC02Frege.MajorityIdeal AC02Frege.MajorityBasis AC02Frege.MajorityFunctionBasis
open AC02Frege.MajorityTensorIndex AC02Frege.MajorityCoordinateBasis

namespace AC02Frege.MajorityGrading

theorem light_block_repr_inr (ℓ : ℕ) (hℓ : Odd ℓ) (S : Finset (Fin ℓ))
    (hS : S.card ≤ ℓ / 2) (T : LightIndex ℓ) :
    (blockFunctionBasis ℓ hℓ).repr (fun x => eval x (xMon S)) (Sum.inr T) = 0 := by
  have heq : (fun x => eval x (xMon S)) = blockFunctionBasis ℓ hℓ (Sum.inl ⟨S, hS⟩) := by
    funext x
    exact (blockFunctionBasis_inl ℓ hℓ ⟨S, hS⟩ x).symm
  rw [heq, Basis.repr_self]
  simp

theorem heavy_block_repr_inl (ℓ : ℕ) (hℓ : Odd ℓ) (S : Finset (Fin ℓ))
    (hS : ℓ / 2 < S.card) (T : LightIndex ℓ) :
    (blockFunctionBasis ℓ hℓ).repr (fun x => eval x (xMon S)) (Sum.inl T) = 0 := by
  have hideal : xMon S ∈ (majorityMul ℓ).range := by
    rw [ideal_eq_heavy]
    exact Submodule.subset_span ⟨S, hS, rfl⟩
  obtain ⟨v, hvm, hvd, hveq⟩ := ideal_has_light_preimage ℓ hℓ (xMon S) hideal
  let v' : LightSpace ℓ := ⟨v, (mem_light_iff _ _).mpr ⟨hvm, hvd⟩⟩
  have heq : (fun x => eval x (xMon S)) = pairEvaluationEquiv ℓ hℓ (0, v') := by
    funext x
    change eval x (xMon S) = eval x (0 + majorityMul ℓ v)
    rw [zero_add, hveq]
  rw [heq]
  change ((lightBasis ℓ).prod (lightBasis ℓ)).repr
    ((pairEvaluationEquiv ℓ hℓ).symm ((pairEvaluationEquiv ℓ hℓ) (0, v'))) (Sum.inl T) = 0
  rw [LinearEquiv.symm_apply_apply, Basis.prod_repr_inl]
  simp

theorem block_repr_zero_wrong_flag (ℓ : ℕ) (hℓ : Odd ℓ) (S : Finset (Fin ℓ))
    (k : LightIndex ℓ ⊕ LightIndex ℓ)
    (hk : k.isRight ≠ decide (ℓ / 2 < S.card)) :
    (blockFunctionBasis ℓ hℓ).repr (fun x => eval x (xMon S)) k = 0 := by
  classical
  cases k with
  | inl T =>
    have hS : ℓ / 2 < S.card := by simpa using hk
    exact heavy_block_repr_inl ℓ hℓ S hS T
  | inr T =>
    have hS : S.card ≤ ℓ / 2 := by simpa using hk
    exact light_block_repr_inr ℓ hℓ S hS T

theorem scalar_monomial_coordinate {n ℓ : ℕ} (hℓ : Odd ℓ) (T : Finset (Fin n × Fin ℓ))
    (A : GlobalLight n ℓ) (J : Finset (Fin n)) :
    (coordinateBasis n ℓ hℓ).repr (fun x => eval x (xMon T)) (A, J) =
      ∏ i : Fin n, (blockFunctionBasis ℓ hℓ).repr
        (fun x => eval x (xMon (tensorSection T i))) (pack A J i) := by
  have hfun : (fun x : Fin n × Fin ℓ → ZMod 2 => eval x (xMon T)) =
      uncurryFunctions n ℓ (fun x => ∏ i : Fin n, eval (x i) (xMon (tensorSection T i))) := by
    funext x
    exact xMon_eval_blocks T x
  rw [hfun]
  change (allBlockFunctionBasis n ℓ hℓ).repr
    ((uncurryFunctions n ℓ).symm ((uncurryFunctions n ℓ) _)) ((tensorIndexEquiv n ℓ).symm (A, J)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact ProofComplexity.productFunctionBasis_repr
    (fun _ : Fin n => blockFunctionBasis ℓ hℓ)
    (fun i x => eval x (xMon (tensorSection T i))) (pack A J)

theorem scalar_monomial_zero_other_grade {n ℓ : ℕ} (hℓ : Odd ℓ)
    (T : Finset (Fin n × Fin ℓ)) (A : GlobalLight n ℓ) (J : Finset (Fin n))
    (hJ : J ≠ heavyBlocks T) :
    (coordinateBasis n ℓ hℓ).repr (fun x => eval x (xMon T)) (A, J) = 0 := by
  classical
  rw [scalar_monomial_coordinate]
  have hex : ∃ i : Fin n, (pack A J i).isRight ≠ decide (ℓ / 2 < (tensorSection T i).card) := by
    by_contra hn
    push Not at hn
    apply hJ
    ext i
    have hi := hn i
    rw [section_card] at hi
    by_cases hij : i ∈ J <;> simp [pack, hij, heavyBlocks] at hi ⊢
    · exact hi
    · exact hi
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (block_repr_zero_wrong_flag ℓ hℓ _ _ hi)

end AC02Frege.MajorityGrading
end

section
-- Inlined Solutions.BooleanCoordinateDegree

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanBasis

namespace ProofComplexity.BooleanCoordinates

theorem indicator_injective {V : Type} :
    Function.Injective (fun S : Finset V => Finsupp.indicator S (fun _ _ => (1 : ℕ))) := by
  intro S T h
  have hs := congrArg Finsupp.support h
  simpa only [indicator_support] using hs

theorem monoCoeffs_eq_coeff {V : Type} [Fintype V] (p : MvPolynomial V (ZMod 2))
    (S : Finset V) : monoCoeffs p S = (ML p).coeff (Finsupp.indicator S (fun _ _ => 1)) := by
  classical
  have h := congrArg (fun q : MvPolynomial V (ZMod 2) =>
    q.coeff (Finsupp.indicator S (fun _ _ => 1))) (monoPoly_coeffs p)
  rw [monoPoly_sum] at h
  simp only [coeff_sum, coeff_smul, xMon_eq_monomial, coeff_monomial,
    indicator_injective.eq_iff] at h
  simpa using h

theorem multilinear_degree_le_iff {V : Type} [Fintype V]
    (p : MvPolynomial V (ZMod 2)) (hp : IsMultilinear p) (Q : ℕ) :
    p.totalDegree ≤ Q ↔ ∀ S : Finset V, monoCoeffs p S ≠ 0 → S.card ≤ Q := by
  classical
  constructor
  · intro hd S hS
    rw [monoCoeffs_eq_coeff, ml_of_multilinear _ hp] at hS
    have hs := le_totalDegree (mem_support_iff.mpr hS)
    have hsq : ∀ i, (Finsupp.indicator S (fun _ _ => (1 : ℕ))) i ≤ 1 := by
      intro i
      simp only [Finsupp.indicator_apply]
      split_ifs <;> omega
    rw [squarefree_sum _ hsq, indicator_support] at hs
    omega
  · intro hc
    conv_lhs => rw [monoCoeffs_sum p hp]
    apply totalDegree_finsetSum_le
    intro S _
    by_cases hS : monoCoeffs p S = 0
    · simp only [hS, zero_smul, totalDegree_zero, zero_le]
    · exact (totalDegree_smul_le _ _).trans (by rw [xMon_totalDegree]; exact hc S hS)

theorem monoCoeffs_zero {V : Type} [Fintype V] :
    monoCoeffs (0 : MvPolynomial V (ZMod 2)) = 0 := by
  simp [monoCoeffs]

theorem monoPoly_zero {V : Type} [Fintype V] :
    monoPoly (0 : Finset V → ZMod 2) = 0 := by
  simp [monoPoly]

theorem monoCoeffs_eq_zero_iff {V : Type} [Fintype V]
    (p : MvPolynomial V (ZMod 2)) (hp : IsMultilinear p) : monoCoeffs p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have heq := congrArg monoPoly h
    simpa only [monoPoly_coeffs, ml_of_multilinear _ hp, monoPoly_zero] using heq
  · rintro rfl
    exact monoCoeffs_zero

end ProofComplexity.BooleanCoordinates
end

section
-- Inlined Solutions.MajorityGradeProjection

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.MajorityTensorIndex AC02Frege.MajorityCoordinateBasis
open AC02Frege.MajorityExpansionCoordinates AC02Frege.MajorityGrading
open ProofComplexity.BooleanCoordinates

namespace AC02Frege.MajorityGradeProjection

noncomputable def coords {n ℓ : ℕ} (hℓ : Odd ℓ) (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) :
    GlobalLight n ℓ × Finset (Fin n) → ZMod 2 :=
  (coordinateBasis n ℓ hℓ).equivFun (fun x => eval x p)

theorem coords_scalar_sum {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : IsMultilinear p)
    (A : GlobalLight n ℓ) (J : Finset (Fin n)) :
    coords hℓ p (A, J) = ∑ T : Finset (Fin n × Fin ℓ), monoCoeffs p T *
      (coordinateBasis n ℓ hℓ).repr (fun x => eval x (xMon T)) (A, J) := by
  classical
  have heval : (fun x : Fin n × Fin ℓ → ZMod 2 => eval x p) =
      ∑ T : Finset (Fin n × Fin ℓ), monoCoeffs p T • (fun x => eval x (xMon T)) := by
    funext x
    conv_lhs => rw [monoCoeffs_sum p hp]
    simp only [map_sum, smul_eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold coords
  rw [heval, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply,
    Finsupp.coe_finsetSum, Finsupp.coe_smul]

noncomputable def gradePart {n ℓ : ℕ}
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (H : Finset (Fin n)) :
    MvPolynomial (Fin n × Fin ℓ) (ZMod 2) :=
  monoPoly (fun T => if heavyBlocks T = H then monoCoeffs p T else 0)

theorem gradePart_multilinear {n ℓ : ℕ}
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (H : Finset (Fin n)) :
    IsMultilinear (gradePart p H) := monoPoly_multilinear _

theorem gradePart_coeffs {n ℓ : ℕ}
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (H : Finset (Fin n))
    (T : Finset (Fin n × Fin ℓ)) :
    monoCoeffs (gradePart p H) T = if heavyBlocks T = H then monoCoeffs p T else 0 := by
  exact congrFun (monoCoeffs_poly _) T

theorem coords_gradePart {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : IsMultilinear p)
    (H : Finset (Fin n)) (A : GlobalLight n ℓ) (J : Finset (Fin n)) :
    coords hℓ (gradePart p H) (A, J) = if J = H then coords hℓ p (A, J) else 0 := by
  classical
  rw [coords_scalar_sum hℓ _ (gradePart_multilinear p H)]
  simp only [gradePart_coeffs]
  by_cases hJ : J = H
  · rw [if_pos hJ, coords_scalar_sum hℓ p hp]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hT : heavyBlocks T = H
    · rw [if_pos hT]
    · rw [if_neg hT, zero_mul, scalar_monomial_zero_other_grade hℓ T A J (by simpa [hJ] using Ne.symm hT),
        mul_zero]
  · rw [if_neg hJ]
    apply Finset.sum_eq_zero
    intro T _
    by_cases hT : heavyBlocks T = H
    · rw [if_pos hT, scalar_monomial_zero_other_grade hℓ T A J (by simpa [hT] using hJ), mul_zero]
    · rw [if_neg hT, zero_mul]

theorem coords_zero_iff {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : IsMultilinear p) :
    coords hℓ p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have he : (fun x : Fin n × Fin ℓ → ZMod 2 => eval x p) = 0 := by
      exact (coordinateBasis n ℓ hℓ).equivFun.injective (by simpa only [coords, map_zero] using h)
    apply multilinear_ext hp
      (by simpa only [map_zero] using ml_multilinear (0 : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)))
    intro x
    simpa only [map_zero, Pi.zero_apply] using congrFun he x
  · rintro rfl
    have heval : (fun x : Fin n × Fin ℓ → ZMod 2 =>
        eval x (0 : MvPolynomial (Fin n × Fin ℓ) (ZMod 2))) = 0 := by
      funext x
      exact map_zero _
    rw [coords, heval, map_zero]

theorem grading_bound_iff {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : IsMultilinear p) (Q : ℕ) :
    (∀ A : GlobalLight n ℓ, ∀ J : Finset (Fin n), coords hℓ p (A, J) ≠ 0 → J.card ≤ Q) ↔
      ∀ T : Finset (Fin n × Fin ℓ), monoCoeffs p T ≠ 0 → (heavyBlocks T).card ≤ Q := by
  classical
  constructor
  · intro hc T hT
    by_contra hd
    have hz : coords hℓ (gradePart p (heavyBlocks T)) = 0 := by
      funext AJ
      rcases AJ with ⟨A, J⟩
      rw [coords_gradePart hℓ p hp]
      split_ifs with hJ
      · have hzero : coords hℓ p (A, J) = 0 := by
          by_contra hne
          have := hc A J hne
          rw [hJ] at this
          exact hd this
        exact hzero
      · rfl
    have hpzero := (coords_zero_iff hℓ _ (gradePart_multilinear p _)).mp hz
    have hm := congrArg (fun q => monoCoeffs q T) hpzero
    rw [gradePart_coeffs, if_pos rfl, monoCoeffs_zero] at hm
    exact hT hm
  · intro hm A J hc
    by_contra hd
    apply hc
    rw [coords_scalar_sum hℓ p hp]
    apply Finset.sum_eq_zero
    intro T _
    by_cases hT : heavyBlocks T = J
    · have hzero : monoCoeffs p T = 0 := by
        by_contra hne
        have := hm T hne
        rw [hT] at this
        exact hd this
      rw [hzero, zero_mul]
    · rw [scalar_monomial_zero_other_grade hℓ T A J (Ne.symm hT), mul_zero]

end AC02Frege.MajorityGradeProjection
end

section
-- Inlined Solutions.MajorityCoefficientDegree

open Module MvPolynomial AC02Frege
open AC02Frege.BooleanAlgebra AC02Frege.BooleanBasis AC02Frege.MajorityTensorIndex
open AC02Frege.MajorityCoordinateBasis AC02Frege.MajorityExpansionCoordinates
open AC02Frege.MajorityGradeProjection ProofComplexity.BooleanCoordinates

namespace AC02Frege.MajorityCoefficientDegree

theorem coeffPoly_expansion {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) : IsExpansion p (coeffPoly p) := by
  classical
  have he := majority_expansion hℓ p
  unfold coeffPoly
  rw [dif_pos he]
  exact he.choose_spec.1

theorem coeffPoly_coords {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) :
    familyCoeffs (coeffPoly p) = coords hℓ p := by
  obtain ⟨hml, _, hexp⟩ := coeffPoly_expansion hℓ p
  apply (coordinateBasis n ℓ hℓ).equivFun.symm.injective
  rw [← eval_expand_as_basis hℓ _ hml]
  change (fun x : Fin n × Fin ℓ → ZMod 2 => eval x (expand (coeffPoly p))) =
    (coordinateBasis n ℓ hℓ).equivFun.symm
      ((coordinateBasis n ℓ hℓ).equivFun (fun x => eval x p))
  rw [LinearEquiv.symm_apply_apply]
  funext x
  rw [hexp, eval_ml]

theorem sup_poly_degree_le_iff {I V : Type} [Fintype V] (s : Finset I)
    (q : I → MvPolynomial V (ZMod 2)) (Q : ℕ) :
    s.sup (fun A => if q A = 0 then (⊥ : WithBot ℕ) else ((q A).totalDegree : WithBot ℕ)) ≤ (Q : WithBot ℕ) ↔
      ∀ A ∈ s, (q A).totalDegree ≤ Q := by
  classical
  rw [Finset.sup_le_iff]
  constructor
  · intro h A hA
    by_cases hz : q A = 0
    · simp only [hz, totalDegree_zero, zero_le]
    · have hd := h A hA
      rw [if_neg hz] at hd
      exact_mod_cast hd
  · intro h A hA
    by_cases hz : q A = 0
    · simp only [if_pos hz, bot_le]
    · rw [if_neg hz]
      exact_mod_cast h A hA

theorem coeffDeg_le_iff_coords {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (Q : ℕ) :
    coeffDeg p ≤ (Q : WithBot ℕ) ↔
      ∀ A : GlobalLight n ℓ, ∀ J : Finset (Fin n), coords hℓ p (A, J) ≠ 0 → J.card ≤ Q := by
  classical
  have hml := (coeffPoly_expansion hℓ p).1
  have hc (A : GlobalLight n ℓ) (J : Finset (Fin n)) :
      monoCoeffs (coeffPoly p A.1) J = coords hℓ p (A, J) :=
    congrFun (coeffPoly_coords hℓ p) (A, J)
  rw [coeffDeg, Finset.sup_le_iff]
  constructor
  · intro hd A J hJ
    have hdeg : (coeffPoly p A.1).totalDegree ≤ Q := by
      by_cases hz : coeffPoly p A.1 = 0
      · simp only [hz, totalDegree_zero, zero_le]
      · have hb := hd A.1 A.2
        rw [if_neg hz] at hb
        exact_mod_cast hb
    apply (multilinear_degree_le_iff _ (hml A.1) Q).mp hdeg J
    rw [hc]
    exact hJ
  · intro hd A hA
    by_cases hz : coeffPoly p A = 0
    · rw [if_pos hz]
      exact bot_le
    · rw [if_neg hz]
      apply WithBot.coe_le_coe.mpr
      apply (multilinear_degree_le_iff _ (hml A) Q).mpr
      intro J hJ
      exact hd ⟨A, hA⟩ J (by rwa [← hc ⟨A, hA⟩ J])

theorem scalar_coords_bound_iff {n ℓ : ℕ}
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : IsMultilinear p) (Q : ℕ) :
    (∀ T : Finset (Fin n × Fin ℓ), monoCoeffs p T ≠ 0 → (heavyBlocks T).card ≤ Q) ↔
      ∀ s ∈ p.support, (heavyBlocks s.support).card ≤ Q := by
  classical
  constructor
  · intro h s hs
    apply h s.support
    rw [monoCoeffs_eq_coeff, ml_of_multilinear _ hp, ← squarefree_eq_indicator s (hp s hs)]
    exact mem_support_iff.mp hs
  · intro h T hT
    rw [monoCoeffs_eq_coeff, ml_of_multilinear _ hp] at hT
    have hs := h _ (mem_support_iff.mpr hT)
    simpa only [indicator_support] using hs

theorem coeffDeg_threshold {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : IsMultilinear p) (Q : ℕ) :
    coeffDeg p ≤ (Q : WithBot ℕ) ↔ ∀ s ∈ p.support, (heavyBlocks s.support).card ≤ Q :=
  (coeffDeg_le_iff_coords hℓ p Q).trans
    ((grading_bound_iff hℓ p hp Q).trans (scalar_coords_bound_iff p hp Q))

theorem coeffDeg_ne_bot {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : IsMultilinear p) (hne : p ≠ 0) :
    coeffDeg p ≠ ⊥ := by
  classical
  have hcne : coords hℓ p ≠ 0 := by
    intro hz
    exact hne ((coords_zero_iff hℓ p hp).mp hz)
  obtain ⟨⟨A, J⟩, hAJ⟩ := Function.ne_iff.mp hcne
  have hqne : coeffPoly p A.1 ≠ 0 := by
    intro hz
    have hc := congrFun (coeffPoly_coords hℓ p) (A, J)
    change monoCoeffs (coeffPoly p A.1) J = coords hℓ p (A, J) at hc
    rw [hz, monoCoeffs_zero] at hc
    exact hAJ hc.symm
  have hle := Finset.le_sup (s := lightSets n ℓ)
    (f := fun A => if coeffPoly p A = 0 then (⊥ : WithBot ℕ) else (coeffPoly p A).totalDegree) A.2
  rw [if_neg hqne] at hle
  intro hbot
  change ((coeffPoly p A.1).totalDegree : WithBot ℕ) ≤ coeffDeg p at hle
  rw [hbot] at hle
  simpa using hle

theorem coeffDeg_scalar {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : IsMultilinear p) (hne : p ≠ 0) :
    coeffDeg p = ((p.support.sup (fun s => (heavyBlocks s.support).card) : ℕ) : WithBot ℕ) := by
  classical
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (coeffDeg_ne_bot hℓ p hp hne)
  have hupper : coeffDeg p ≤
      ((p.support.sup (fun s => (heavyBlocks s.support).card) : ℕ) : WithBot ℕ) :=
    (coeffDeg_threshold hℓ p hp _).mpr (fun s hs => Finset.le_sup (f := fun s => (heavyBlocks s.support).card) hs)
  have hdu : d ≤ p.support.sup (fun s => (heavyBlocks s.support).card) := by
    rw [← hd] at hupper
    exact WithBot.coe_le_coe.mp hupper
  have hlower : p.support.sup (fun s => (heavyBlocks s.support).card) ≤ d := by
    apply Finset.sup_le
    exact (coeffDeg_threshold hℓ p hp d).mp (by rw [← hd]; exact le_rfl)
  rw [← hd, Nat.le_antisymm hdu hlower]
  rfl

end AC02Frege.MajorityCoefficientDegree
end

section
-- Inlined Solutions.MajorityFibreModel

open Module MvPolynomial AC02Frege SemAC02
open AC02Frege.BooleanAlgebra AC02Frege.MajorityFoundation AC02Frege.MajorityTensorIndex
open AC02Frege.MajorityCoordinateBasis AC02Frege.MajorityCoefficientDegree

namespace AC02Frege.MajorityFibreModel

def ones {ℓ : ℕ} (X : Fin ℓ → Bool) : Finset (Fin ℓ) :=
  Finset.univ.filter (fun i => X i = true)

def minorityZero (ℓ : ℕ) : (Fin ℓ → Bool) → Bool :=
  fun X => decide ((ones X).card ≤ ℓ / 2)

theorem minorityZero_antitone (ℓ : ℕ) : Antitone (minorityZero ℓ) := by
  intro X Y hXY
  apply Bool.le_iff_imp.mpr
  intro hY
  simp only [minorityZero, decide_eq_true_eq] at hY ⊢
  have hsub : ones X ⊆ ones Y := by
    intro i hi
    simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hle := hXY i
    rw [hi] at hle
    exact Bool.eq_true_of_true_le hle
  exact (Finset.card_le_card hsub).trans hY

theorem ones_indicator (ℓ : ℕ) (S : Finset (Fin ℓ)) : ones (indicatorVec S) = S := by
  ext i
  simp [ones, indicatorVec]

theorem minorityZero_indicator (ℓ : ℕ) (S : Finset (Fin ℓ)) :
    minorityZero ℓ (indicatorVec S) = true ↔ S.card ≤ ℓ / 2 := by
  simp only [minorityZero, ones_indicator, decide_eq_true_eq]

theorem ones_not_card (ℓ : ℕ) (X : Fin ℓ → Bool) :
    (ones (fun i => !X i)).card + (ones X).card = ℓ := by
  have heq : ones (fun i => !X i) = (ones X)ᶜ := by
    ext i
    cases h : X i <;> simp [ones, h]
  rw [heq, Finset.card_compl]
  have hc := Finset.card_le_univ (ones X)
  simp only [Fintype.card_fin] at *
  omega

theorem fibre_hBlock {n ℓ : ℕ} (hℓ : Odd ℓ) (z : Fin n → Bool)
    (X : Fin n × Fin ℓ → Bool) (hX : InFiber (minorityZero ℓ) z X) (i : Fin n) :
    eval (toF2 X) (hBlock i) = toF2 z i := by
  have hXi := hX i
  have hcard : Finset.univ.filter (fun j => toF2 X (i, j) = 1) = ones (fun j => X (i, j)) := by
    ext j
    cases h : X (i, j) <;> simp [toF2, ones, h]
  rw [hBlock_eval, majOne_eval]
  change (if ℓ / 2 < (Finset.univ.filter (fun j => toF2 X (i, j) = 1)).card then 1 else 0) = toF2 z i
  rw [hcard]
  cases hz : z i
  · simp only [InFiber, hz, Bool.false_eq_true, ↓reduceIte, minorityZero, decide_eq_true_eq] at hXi
    rw [if_neg (by omega)]
    simp [toF2, hz]
  · simp only [InFiber, hz, ↓reduceIte, minorityZero, decide_eq_true_eq] at hXi
    have hc := ones_not_card ℓ (fun j => X (i, j))
    have hh : ℓ / 2 < (ones (fun j => X (i, j))).card := by
      rcases hℓ with ⟨k, hk⟩
      omega
    rw [if_pos hh]
    simp [toF2, hz]

theorem lnSupport_iff_light {n ℓ : ℕ} (A : Finset (Fin n × Fin ℓ)) :
    IsLnSupport (minorityZero ℓ) A ↔ A ∈ lightSets n ℓ := by
  simp only [IsLnSupport, minorityZero_indicator, lightSets, Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro i
  change (tensorSection A i).card ≤ ℓ / 2 ↔ (blockPart A i).card ≤ ℓ / 2
  rw [section_card]

def globalIndexEquiv (n ℓ : ℕ) :
    SemAC02.FibreBasis.GlobalIndex (minorityZero ℓ) n ≃ GlobalLight n ℓ where
  toFun A := ⟨A.1, (lnSupport_iff_light A.1).mp A.2⟩
  invFun A := ⟨A.1, (lnSupport_iff_light A.1).mpr A.2⟩
  left_inv A := rfl
  right_inv A := rfl

theorem toF2_surjective {V : Type} : Function.Surjective (toF2 (V := V)) := by
  intro x
  refine ⟨fun i => decide (x i = 1), ?_⟩
  funext i
  rcases eq_zero_or_one (x i) with hi | hi <;> simp [toF2, hi]

theorem multilinear_ext_bool {V : Type} [Finite V] (p q : MvPolynomial V (ZMod 2))
    (hp : IsMultilinear p) (hq : IsMultilinear q)
    (he : ∀ X : V → Bool, eval (toF2 X) p = eval (toF2 X) q) : p = q := by
  apply multilinear_ext hp hq
  intro x
  obtain ⟨X, rfl⟩ := toF2_surjective x
  exact he X

end AC02Frege.MajorityFibreModel
end

section
-- Inlined Solutions.MajorityCoefficientFibres

open Module MvPolynomial AC02Frege SemAC02
open AC02Frege.BooleanAlgebra AC02Frege.MajorityTensorIndex AC02Frege.MajorityCoordinateBasis
open AC02Frege.MajorityExpansionCoordinates AC02Frege.MajorityCoefficientDegree
open AC02Frege.MajorityFibreModel

namespace AC02Frege.MajorityCoefficientFibres

theorem subst_on_fibre {n ℓ : ℕ} (hℓ : Odd ℓ) (z : Fin n → Bool)
    (X : Fin n × Fin ℓ → Bool) (hX : InFiber (minorityZero ℓ) z X)
    (q : MvPolynomial (Fin n) (ZMod 2)) :
    eval (toF2 X) (bind₁ (fun i => hBlock (ℓ := ℓ) i) q) = eval (toF2 z) q := by
  rw [eval_bind_majority]
  have heq : (fun i => eval (toF2 X) (hBlock (ℓ := ℓ) i)) = toF2 z := by
    funext i
    exact fibre_hBlock hℓ z X hX i
  rw [heq]

theorem coefficient_on_fibre {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2))
    (S : SemAC02.FibreBasis.GlobalIndex (minorityZero ℓ) n) (z : Fin n → Bool) :
    SemAC02.FibreCoordinates.coordinates (minorityZero ℓ) (minorityZero_antitone ℓ) p S z =
      eval (toF2 z) (coeffPoly p S.1) := by
  classical
  have hc : ∀ (z : Fin n → Bool) (X : Fin n × Fin ℓ → Bool), InFiber (minorityZero ℓ) z X →
      eval (toF2 X) p = ∑ S : SemAC02.FibreBasis.GlobalIndex (minorityZero ℓ) n,
        eval (toF2 z) (coeffPoly p S.1) * eval (toF2 X) (xMon S.1) := by
    intro z X hX
    have he := congrArg (eval (toF2 X)) (coeffPoly_expansion hℓ p).2.2
    change eval (toF2 X) (ML (∑ A ∈ lightSets n ℓ,
      xMon A * bind₁ (fun i => hBlock (ℓ := ℓ) i) (coeffPoly p A))) = eval (toF2 X) (ML p) at he
    rw [eval_ml, eval_ml, map_sum] at he
    simp only [map_mul, subst_on_fibre hℓ z X hX] at he
    have hsum : (∑ A ∈ lightSets n ℓ, eval (toF2 X) (xMon A) * eval (toF2 z) (coeffPoly p A)) =
        ∑ S : SemAC02.FibreBasis.GlobalIndex (minorityZero ℓ) n,
          eval (toF2 z) (coeffPoly p S.1) * eval (toF2 X) (xMon S.1) := by
      rw [← Finset.sum_coe_sort (lightSets n ℓ)]
      rw [← (globalIndexEquiv n ℓ).sum_comp
        (fun A : GlobalLight n ℓ => eval (toF2 X) (xMon A.1) * eval (toF2 z) (coeffPoly p A.1))]
      apply Finset.sum_congr rfl
      intro A _
      exact mul_comm _ _
    exact he.symm.trans hsum
  exact (SemAC02.FibreCoordinates.coordinates_unique (minorityZero ℓ) (minorityZero_antitone ℓ)
    p (fun S z => eval (toF2 z) (coeffPoly p S.1)) hc S z).symm

theorem coeffPoly_congr {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p q : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hpq : ML p = ML q) :
    coeffPoly p = coeffPoly q := by
  have hq := coeffPoly_expansion hℓ q
  have hq' : IsExpansion p (coeffPoly q) := ⟨hq.1, hq.2.1, hq.2.2.trans hpq.symm⟩
  exact (majority_expansion hℓ p).unique (coeffPoly_expansion hℓ p) hq'

theorem light_product_degree {n ℓ : ℕ} (hℓ : Odd ℓ)
    (B A : GlobalLight n ℓ) (v : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) :
    (coeffPoly (xMon B.1 * v) A.1).totalDegree ≤ v.totalDegree := by
  let g := minorityZero ℓ
  let hg := minorityZero_antitone ℓ
  let S := (globalIndexEquiv n ℓ).symm A
  have hf : xMon B.1 ∈ lnSpan g n := Submodule.subset_span
    ⟨B.1, (lnSupport_iff_light B.1).mpr B.2, rfl⟩
  have hc := SemAC02.CoefficientControl.coefficient_degree g hg (xMon B.1) hf v S
  obtain ⟨r, hr, he⟩ := (SemAC02.CoordinateSpaces.mem_degreeSpace _).mp hc
  have heq : ML r = coeffPoly (xMon B.1 * v) A.1 := by
    apply multilinear_ext_bool _ _ (ml_multilinear _) ((coeffPoly_expansion hℓ _).1 A.1)
    intro z
    rw [eval_ml]
    exact (he z).trans (coefficient_on_fibre hℓ (xMon B.1 * v) S z)
  rw [← heq]
  exact (AC02Frege.BooleanFlip.ml_totalDegree_le r).trans hr

theorem light_product_blocks {n ℓ : ℕ} (hℓ : Odd ℓ)
    (B A : GlobalLight n ℓ) (v : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) :
    (coeffPoly (xMon B.1 * v) A.1).totalDegree ≤ (v.vars.image Prod.fst).card := by
  classical
  let g := minorityZero ℓ
  let hg := minorityZero_antitone ℓ
  let S := (globalIndexEquiv n ℓ).symm A
  have hf : xMon B.1 ∈ lnSpan g n := Submodule.subset_span
    ⟨B.1, (lnSupport_iff_light B.1).mpr B.2, rfl⟩
  have hc := SemAC02.CoefficientControl.coefficient_locality g hg (xMon B.1) hf v
    (v.vars.image Prod.fst) (fun w hw => Finset.mem_image.mpr ⟨w, hw, rfl⟩) S
  obtain ⟨r, hr, he⟩ := SemAC02.BooleanLocality.represents_local_function (v.vars.image Prod.fst)
    (SemAC02.CoordinateSpaces.coordinateMap g hg S (xMon B.1 * v)) hc
  have heq : ML r = coeffPoly (xMon B.1 * v) A.1 := by
    apply multilinear_ext_bool _ _ (ml_multilinear _) ((coeffPoly_expansion hℓ _).1 A.1)
    intro z
    rw [eval_ml]
    exact (he z).trans (coefficient_on_fibre hℓ (xMon B.1 * v) S z)
  rw [← heq]
  exact (AC02Frege.BooleanFlip.ml_totalDegree_le r).trans hr

theorem light_product_function_bounds {n ℓ : ℕ} (hℓ : Odd ℓ)
    (B A : GlobalLight n ℓ) (v : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) :
    (coeffPoly (xMon B.1 * v) A.1).totalDegree ≤ (ML v).totalDegree ∧
      (coeffPoly (xMon B.1 * v) A.1).totalDegree ≤ blocksOf v := by
  have he := congrFun (coeffPoly_congr hℓ (xMon B.1 * ML v) (xMon B.1 * v)
    (ml_mul_right _ _)) A.1
  rw [← he]
  exact ⟨light_product_degree hℓ B A (ML v), light_product_blocks hℓ B A (ML v)⟩

end AC02Frege.MajorityCoefficientFibres
end

section
-- Inlined Solutions.MajorityCoefficientAlgebra

open Module MvPolynomial AC02Frege SemAC02
open AC02Frege.BooleanAlgebra AC02Frege.MajorityTensorIndex AC02Frege.MajorityCoefficientDegree
open AC02Frege.MajorityFibreModel AC02Frege.MajorityCoefficientFibres

namespace AC02Frege.MajorityCoefficientAlgebra

theorem multilinear_add {V : Type} (p q : MvPolynomial V (ZMod 2))
    (hp : IsMultilinear p) (hq : IsMultilinear q) : IsMultilinear (p + q) :=
  (mem_restrictDegree V _ 1).mp ((restrictDegree V (ZMod 2) 1).add_mem
    ((mem_restrictDegree V _ 1).mpr hp) ((mem_restrictDegree V _ 1).mpr hq))

theorem multilinear_smul {V : Type} (a : ZMod 2) (p : MvPolynomial V (ZMod 2))
    (hp : IsMultilinear p) : IsMultilinear (a • p) :=
  (mem_restrictDegree V _ 1).mp ((restrictDegree V (ZMod 2) 1).smul_mem a
    ((mem_restrictDegree V _ 1).mpr hp))

theorem coefficient_characterization {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (A : GlobalLight n ℓ)
    (r : MvPolynomial (Fin n) (ZMod 2)) (hr : IsMultilinear r)
    (he : ∀ z : Fin n → Bool, SemAC02.FibreCoordinates.coordinates (minorityZero ℓ)
      (minorityZero_antitone ℓ) p ((globalIndexEquiv n ℓ).symm A) z = eval (toF2 z) r) :
    coeffPoly p A.1 = r := by
  apply multilinear_ext_bool _ _ ((coeffPoly_expansion hℓ p).1 A.1) hr
  intro z
  exact (coefficient_on_fibre hℓ p ((globalIndexEquiv n ℓ).symm A) z).symm.trans (he z)

noncomputable def coefficientMap {n ℓ : ℕ} (hℓ : Odd ℓ) (A : GlobalLight n ℓ) :
    MvPolynomial (Fin n × Fin ℓ) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) where
  toFun p := coeffPoly p A.1
  map_add' p q := by
    apply coefficient_characterization hℓ _ A _
      (multilinear_add _ _ ((coeffPoly_expansion hℓ p).1 A.1) ((coeffPoly_expansion hℓ q).1 A.1))
    intro z
    rw [SemAC02.FibreCoordinates.coordinates_add, map_add]
    exact congrArg₂ (· + ·)
      (coefficient_on_fibre hℓ p ((globalIndexEquiv n ℓ).symm A) z)
      (coefficient_on_fibre hℓ q ((globalIndexEquiv n ℓ).symm A) z)
  map_smul' a p := by
    change coeffPoly (a • p) A.1 = a • coeffPoly p A.1
    apply coefficient_characterization hℓ _ A _
      (multilinear_smul a _ ((coeffPoly_expansion hℓ p).1 A.1))
    intro z
    rw [SemAC02.FibreCoordinates.coordinates_smul, smul_eval]
    exact congrArg (fun x => a * x)
      (coefficient_on_fibre hℓ p ((globalIndexEquiv n ℓ).symm A) z)

theorem coefficientMap_mul_base {n ℓ : ℕ} (hℓ : Odd ℓ) (A : GlobalLight n ℓ)
    (q : MvPolynomial (Fin n) (ZMod 2)) (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) :
    coefficientMap hℓ A (bind₁ (fun i => hBlock (ℓ := ℓ) i) q * p) =
      ML (q * coefficientMap hℓ A p) := by
  apply coefficient_characterization hℓ _ A _ (ml_multilinear _)
  intro z
  let S := (globalIndexEquiv n ℓ).symm A
  have he : (fun X : SemAC02.FibreBasis.Fibre (minorityZero ℓ) z =>
      eval (toF2 X.1) (bind₁ (fun i => hBlock (ℓ := ℓ) i) q * p)) =
      eval (toF2 z) q • (fun X : SemAC02.FibreBasis.Fibre (minorityZero ℓ) z => eval (toF2 X.1) p) := by
    funext X
    rw [map_mul, subst_on_fibre hℓ z X.1 X.2]
    rfl
  have hc : SemAC02.FibreCoordinates.coordinates (minorityZero ℓ) (minorityZero_antitone ℓ)
      (bind₁ (fun i => hBlock (ℓ := ℓ) i) q * p) S z =
      eval (toF2 z) q * SemAC02.FibreCoordinates.coordinates (minorityZero ℓ)
        (minorityZero_antitone ℓ) p S z := by
    unfold SemAC02.FibreCoordinates.coordinates
    rw [he, map_smul]
    rfl
  rw [hc, eval_ml, map_mul, coefficient_on_fibre hℓ p S z]
  rfl

theorem coefficientMap_product {n ℓ : ℕ} (hℓ : Odd ℓ) (A : GlobalLight n ℓ)
    (p v : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) :
    coefficientMap hℓ A (p * v) = ∑ B ∈ lightSets n ℓ,
      ML (coeffPoly p B * coefficientMap hℓ A (xMon B * v)) := by
  classical
  let P := ∑ B ∈ lightSets n ℓ,
    xMon B * bind₁ (fun i => hBlock (ℓ := ℓ) i) (coeffPoly p B)
  have hp : ML P = ML p := (coeffPoly_expansion hℓ p).2.2
  have hmul : ML (P * v) = ML (p * v) := by
    calc
      ML (P * v) = ML (ML P * v) := (ml_mul_left P v).symm
      _ = ML (ML p * v) := by rw [hp]
      _ = ML (p * v) := ml_mul_left p v
  have hmap : coefficientMap hℓ A (P * v) = coefficientMap hℓ A (p * v) :=
    congrFun (coeffPoly_congr hℓ _ _ hmul) A.1
  rw [← hmap]
  change coefficientMap hℓ A ((∑ B ∈ lightSets n ℓ,
    xMon B * bind₁ (fun i => hBlock (ℓ := ℓ) i) (coeffPoly p B)) * v) = _
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro B _
  have he : (xMon B * bind₁ (fun i => hBlock (ℓ := ℓ) i) (coeffPoly p B)) * v =
      bind₁ (fun i => hBlock (ℓ := ℓ) i) (coeffPoly p B) * (xMon B * v) := by ring
  rw [he, coefficientMap_mul_base]

end AC02Frege.MajorityCoefficientAlgebra
end

section
-- Inlined Solutions.MajorityMultiplication

open Module MvPolynomial AC02Frege LiftSAParity
open AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip AC02Frege.Support
open AC02Frege.MajorityTensorIndex AC02Frege.MajorityCoefficientDegree
open AC02Frege.MajorityCoefficientFibres AC02Frege.MajorityCoefficientAlgebra

namespace AC02Frege.MajorityMultiplication

theorem coeffDeg_bot_iff {n ℓ : ℕ} (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) :
    coeffDeg p = ⊥ ↔ ∀ A ∈ lightSets n ℓ, coeffPoly p A = 0 := by
  classical
  constructor
  · intro hp A hA
    by_contra hne
    have hle := Finset.le_sup (s := lightSets n ℓ)
      (f := fun A => if coeffPoly p A = 0 then (⊥ : WithBot ℕ) else (coeffPoly p A).totalDegree) hA
    rw [if_neg hne] at hle
    change ((coeffPoly p A).totalDegree : WithBot ℕ) ≤ coeffDeg p at hle
    rw [hp] at hle
    exact WithBot.not_coe_le_bot _ hle
  · intro hp
    apply le_antisymm
    · unfold coeffDeg
      apply Finset.sup_le
      intro A hA
      rw [if_pos (hp A hA)]
    · exact bot_le

theorem coefficient_degree_le_beta {n ℓ : ℕ} (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2))
    (b : ℕ) (hp : coeffDeg p ≤ (b : WithBot ℕ)) (A : GlobalLight n ℓ) :
    (coeffPoly p A.1).totalDegree ≤ b := by
  classical
  by_cases hz : coeffPoly p A.1 = 0
  · simp only [hz, totalDegree_zero, zero_le]
  · have hle := Finset.le_sup (s := lightSets n ℓ)
      (f := fun A => if coeffPoly p A = 0 then (⊥ : WithBot ℕ) else (coeffPoly p A).totalDegree) A.2
    rw [if_neg hz] at hle
    have hh := hle.trans hp
    exact_mod_cast hh

theorem beta_le_of_coefficient_degree {n ℓ : ℕ} (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2))
    (b : ℕ) (hp : ∀ A : GlobalLight n ℓ, (coeffPoly p A.1).totalDegree ≤ b) :
    coeffDeg p ≤ (b : WithBot ℕ) := by
  classical
  unfold coeffDeg
  apply Finset.sup_le
  intro A hA
  split_ifs
  · exact bot_le
  · exact WithBot.coe_le_coe.mpr (hp ⟨A, hA⟩)

noncomputable def consequenceSpace {n : ℕ} (F : CNF (Fin n)) (D : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) where
  carrier := CD F D
  zero_mem' := ⟨by simpa only [map_zero] using ml_multilinear (0 : MvPolynomial (Fin n) (ZMod 2)),
    pc_zero F D⟩
  add_mem' := by
    intro p q hp hq
    exact ⟨multilinear_add p q hp.1 hq.1, pc_add F D hp.2 hq.2⟩
  smul_mem' := by
    intro a p hp
    exact ⟨multilinear_smul a p hp.1, pc_smul F D hp.2 a⟩

theorem consequence_mul {n : ℕ} (F : CNF (Fin n)) (D : ℕ)
    (p q : MvPolynomial (Fin n) (ZMod 2)) (hp : p ∈ CD F D)
    (hd : p.totalDegree + q.totalDegree ≤ D) : ML (p * q) ∈ CD F D :=
  ⟨ml_multilinear _, pc_multilinearization F D (p * q) (pc_polynomial_mul F D p q hp.2 hd)⟩

theorem product_zero_coefficients {n ℓ : ℕ} (hℓ : Odd ℓ)
    (p v : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : coeffDeg p = ⊥) :
    ∀ A : GlobalLight n ℓ, coefficientMap hℓ A (p * v) = 0 := by
  classical
  intro A
  rw [coefficientMap_product]
  apply Finset.sum_eq_zero
  intro B hB
  rw [(coeffDeg_bot_iff p).mp hp B hB, zero_mul, map_zero]

theorem multiplication_estimate {n ℓ : ℕ} (hℓ : Odd ℓ)
    (v : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (d : ℕ)
    (hv : ∀ B A : GlobalLight n ℓ, (coefficientMap hℓ A (xMon B.1 * v)).totalDegree ≤ d) :
    ∀ p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2), coeffDeg (p * v) ≤ coeffDeg p + (d : WithBot ℕ) := by
  classical
  intro p
  by_cases hp : coeffDeg p = ⊥
  · have hz : coeffDeg (p * v) = ⊥ := (coeffDeg_bot_iff _).mpr
      (fun A hA => product_zero_coefficients hℓ p v hp ⟨A, hA⟩)
    rw [hz, hp]
    exact bot_le
  · obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hp
    have hbound : coeffDeg (p * v) ≤ ((b + d : ℕ) : WithBot ℕ) := by
      apply beta_le_of_coefficient_degree
      intro A
      change (coefficientMap hℓ A (p * v)).totalDegree ≤ b + d
      rw [coefficientMap_product]
      apply totalDegree_finsetSum_le
      intro B hB
      apply (ml_totalDegree_le _).trans
      apply (totalDegree_mul _ _).trans
      exact Nat.add_le_add (coefficient_degree_le_beta p b (by rw [← hb]; exact le_rfl) ⟨B, hB⟩)
        (hv ⟨B, hB⟩ A)
    rw [← hb]
    exact_mod_cast hbound

theorem multiplication_preserves {n ℓ : ℕ} (hℓ : Odd ℓ) (F : CNF (Fin n)) (D : ℕ)
    (v : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (d : ℕ)
    (hv : ∀ B A : GlobalLight n ℓ, (coefficientMap hℓ A (xMon B.1 * v)).totalDegree ≤ d)
    (p : MvPolynomial (Fin n × Fin ℓ) (ZMod 2)) (hp : p ∈ CHat F ℓ D)
    (hd : coeffDeg p + (d : WithBot ℕ) ≤ (D : WithBot ℕ)) : p * v ∈ CHat F ℓ D := by
  classical
  intro A hA
  change coefficientMap hℓ ⟨A, hA⟩ (p * v) ∈ CD F D
  by_cases hz : coeffDeg p = ⊥
  · rw [product_zero_coefficients hℓ p v hz ⟨A, hA⟩]
    exact (consequenceSpace F D).zero_mem
  · obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hz
    have hbd : b + d ≤ D := by
      rw [← hb] at hd
      have hc : ((b + d : ℕ) : WithBot ℕ) = (b : WithBot ℕ) + (d : WithBot ℕ) := WithBot.coe_add b d
      exact WithBot.coe_le_coe.mp (hc.trans_le hd)
    rw [coefficientMap_product]
    apply (consequenceSpace F D).sum_mem
    intro B hB
    apply consequence_mul F D _ _ (hp B hB)
    have hpb := coefficient_degree_le_beta p b (by rw [← hb]; exact le_rfl) ⟨B, hB⟩
    exact (Nat.add_le_add hpb (hv ⟨B, hB⟩ ⟨A, hA⟩)).trans hbd

end AC02Frege.MajorityMultiplication
end

section
-- Inlined Solutions.LiftedClauseBasics

open Module MvPolynomial AC02Frege LiftSAParity
open AC02Frege.BooleanAlgebra AC02Frege.BooleanRestrictions AC02Frege.MajorityFoundation

namespace AC02Frege.LiftedClauseBasics

theorem litPoly_degree {V : Type} (l : V × Bool) : (litPoly l).totalDegree ≤ 1 := by
  cases l with
  | mk i b =>
    cases b
    · change (1 + X i : MvPolynomial V (ZMod 2)).totalDegree ≤ 1
      exact (totalDegree_add _ _).trans (by simp)
    · simp [litPoly]

theorem complement_factor_degree {V : Type} (l : V × Bool) :
    (1 + litPoly l).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (by simpa using litPoly_degree l)

theorem clauseCompl_degree {V : Type} (J : Clause V) : (clauseCompl J).totalDegree ≤ J.card := by
  classical
  apply (totalDegree_finsetProd J _).trans
  calc
    (∑ l ∈ J, (1 + litPoly l).totalDegree) ≤ ∑ _l ∈ J, 1 :=
      Finset.sum_le_sum (fun l _ => complement_factor_degree l)
    _ = J.card := by simp

theorem complement_factor_vars {V : Type} (l : V × Bool) :
    (1 + litPoly l).vars ⊆ {l.1} := by
  classical
  apply (vars_add_subset _ _).trans
  simp only [vars_one, Finset.empty_union]
  cases l with
  | mk i b =>
    cases b
    · change (1 + X i : MvPolynomial V (ZMod 2)).vars ⊆ {i}
      simpa using vars_add_subset (1 : MvPolynomial V (ZMod 2)) (X i)
    · simp [litPoly]

theorem clauseCompl_vars {V : Type} [DecidableEq V] (J : Clause V) : (clauseCompl J).vars ⊆ J.image Prod.fst := by
  classical
  intro v hv
  have hv' : v ∈ J.biUnion (fun l => (1 + litPoly l).vars) := vars_prod _ hv
  obtain ⟨l, hl, hvl⟩ := Finset.mem_biUnion.mp hv'
  have heq := Finset.mem_singleton.mp (complement_factor_vars l hvl)
  exact Finset.mem_image.mpr ⟨l, hl, heq.symm⟩

theorem lifted_clause_origin {n ℓ : ℕ} (F : CNF (Fin n)) (C : Clause (Fin n × Fin ℓ))
    (hC : C ∈ lift F ℓ) :
    ∃ J ∈ F, C ∈ liftClause ℓ J ∧ ∀ l ∈ C, l.1.1 ∈ J.image Prod.fst := by
  classical
  obtain ⟨J, hJ, hCJ⟩ := Finset.mem_biUnion.mp hC
  refine ⟨J, hJ, hCJ, ?_⟩
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hCJ
  intro l hl
  obtain ⟨j, _, hlj⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hlj
  exact Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩

theorem lifted_clause_blocks {n ℓ : ℕ} (F : CNF (Fin n)) (C : Clause (Fin n × Fin ℓ))
    (hC : C ∈ lift F ℓ) : blocksOf (clauseCompl C) ≤ width F := by
  classical
  obtain ⟨J, hJ, _, horigin⟩ := lifted_clause_origin F C hC
  have hsub : (ML (clauseCompl C)).vars.image Prod.fst ⊆ J.image Prod.fst := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    have hv' := clauseCompl_vars C (ml_vars_subset _ hv)
    obtain ⟨l, hl, hvl⟩ := Finset.mem_image.mp hv'
    rw [← hvl]
    exact horigin l hl
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (show J.card ≤ width F from Finset.le_sup (f := Finset.card) hJ))

theorem clauseCompl_nonzero_literals {V : Type} (C : Clause V) (x : V → ZMod 2)
    (hC : eval x (clauseCompl C) ≠ 0) : ∀ l ∈ C, eval x (litPoly l) = 0 := by
  classical
  have hp : (∏ l ∈ C, (1 + eval x (litPoly l))) ≠ 0 := by
    simpa only [clauseCompl, map_prod, map_add, map_one] using hC
  intro l hl
  have hf := Finset.prod_ne_zero_iff.mp hp l hl
  rcases eq_zero_or_one (eval x (litPoly l)) with h0 | h1
  · exact h0
  · exact False.elim (hf (by rw [h1, CharTwo.add_self_eq_zero]))

end AC02Frege.LiftedClauseBasics
end

section
-- Inlined Solutions.ClauseComplementCertificate

set_option maxHeartbeats 2000000

namespace AC02Frege.ClauseComplementCertificate

open MvPolynomial LiftSAParity

lemma finite_product_certificate {V I : Type} (S : Finset I)
    (x : I → MvPolynomial V (ZMod 2)) {r : ℕ} (hx : ∀ i ∈ S, (x i).totalDegree ≤ r) :
    ∃ v : I → MvPolynomial V (ZMod 2),
      1+(∏ i ∈ S, (1+x i)) = ∑ i ∈ S, v i*x i ∧
      ∀ i, (v i).totalDegree ≤ (S.card-1)*r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,?_,fun _ => by simp⟩
    simp [CharTwo.add_self_eq_zero]
  | @insert j S hj ih =>
    obtain ⟨v,hv,hdv⟩ := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    let p := ∏ i ∈ S, (1+x i)
    have hp : p.totalDegree ≤ S.card*r := by
      apply (totalDegree_finsetProd _ _).trans
      calc
        _ ≤ ∑ _i ∈ S, r := by
          apply Finset.sum_le_sum
          intro i hi
          exact (totalDegree_add _ _).trans (max_le (by simp)
            (hx i (Finset.mem_insert_of_mem hi)))
        _ = _ := by simp
    refine ⟨fun i => if i=j then p else v i,?_,?_⟩
    · rw [Finset.sum_insert hj,Finset.prod_insert hj]
      simp only [ite_true]
      have hsum : (∑ i ∈ S, (if i=j then p else v i)*x i) = ∑ i ∈ S, v i*x i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_neg (by intro he; subst i; exact hj hi)]
      rw [hsum,← hv]
      change 1+(1+x j)*p = p*x j+(1+p)
      ring
    · intro i
      rw [Finset.card_insert_of_notMem hj,Nat.add_sub_cancel]
      dsimp only
      split_ifs
      · exact hp
      · exact (hdv i).trans (Nat.mul_le_mul_right r (by omega))

end AC02Frege.ClauseComplementCertificate
end

section
-- Inlined Solutions.ResRulePreservation

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.ResRulePreservation

open Module MvPolynomial LiftSAParity AC02Frege.BooleanAlgebra AC02Frege.BooleanFlip AC02Frege.Support
open AdmissibleWeightedConsequence ResLineApproximation ResLineTransport AdmissiblePCConsequence

variable {n D K R r : ℕ} (F : CNF (Fin n))
  (f : MvPolynomial (Fin n) (ZMod 2)) (hf : f.totalDegree ≤ K)
  (P : RLine (Fin n) → MvPolynomial (Fin n) (ZMod 2))
  (hP : ∀ L, (∀ u ∈ L, u.totalDegree ≤ r) → (P L).totalDegree ≤ R)
  (hcert : ∀ L, (∀ u ∈ L, u.totalDegree ≤ r) →
    ∃ v : MvPolynomial (Fin n) (ZMod 2) → MvPolynomial (Fin n) (ZMod 2),
      ML (1+P L) = ML (∑ u ∈ L, v u*u) ∧ ∀ u, (v u).totalDegree ≤ R)

include hf hP hcert

lemma structural (L₀ L : RLine (Fin n))
    (hL₀ : ∀ u ∈ L₀, u.totalDegree ≤ r) (hL : ∀ u ∈ L, u.totalDegree ≤ r)
    (hkeep : ∀ u ∈ L₀, u=0 ∨ u∈L)
    (hprem : Valid (consequence F D) f (P L₀))
    (herr : ∀ u ∈ L, Valid (consequence F D) f (P L*u))
    (hD : K+2*R+2*r ≤ D) : Valid (consequence F D) f (P L) := by
  have h := line_absorb (consequence F D) (admissible F) f hf L₀ (P L₀) (P L) 1 hL₀
    (hP L₀ hL₀) (hP L hL) (by simp) (hcert L₀ hL₀) hprem (by
      intro u hu
      rcases hkeep u hu with rfl | huL
      · simpa using valid_zero (consequence F D) f
      · simpa using herr u huL) hD
  simpa using h

lemma remove (L₀ L : RLine (Fin n)) (u : MvPolynomial (Fin n) (ZMod 2))
    (hL₀ : ∀ v ∈ L₀, v.totalDegree ≤ r) (hL : ∀ v ∈ L, v.totalDegree ≤ r)
    (hu : u.totalDegree ≤ r) (hkeep : ∀ v ∈ L₀, v∈L ∨ v=u)
    (hprem : Valid (consequence F D) f (P L₀))
    (herr : ∀ v ∈ L, Valid (consequence F D) f (P L*v))
    (hD : K+2*R+2*r ≤ D) : Valid (consequence F D) f ((1+u)*P L) :=
  remove_polynomial (consequence F D) (admissible F) f hf L₀ L u (P L₀) (P L)
    hL₀ (hP L₀ hL₀) (hP L hL) hu hkeep (hcert L₀ hL₀) hprem herr hD

lemma multiplication (A : RLine (Fin n)) (u v : MvPolynomial (Fin n) (ZMod 2))
    (hL₀ : ∀ z ∈ insert u A, z.totalDegree ≤ r)
    (hL : ∀ z ∈ insert (1+(1+u)*v) A, z.totalDegree ≤ r)
    (hprem : Valid (consequence F D) f (P (insert u A)))
    (herr : ∀ z ∈ insert (1+(1+u)*v) A,
      Valid (consequence F D) f (P (insert (1+(1+u)*v) A)*z))
    (hD : K+2*R+2*r ≤ D) : Valid (consequence F D) f (P (insert (1+(1+u)*v) A)) := by
  classical
  let w := 1+(1+u)*v
  let L := insert w A
  have hu := hL₀ u (Finset.mem_insert_self _ _)
  have hw := hL w (Finset.mem_insert_self _ _)
  have hrem := remove F f hf P hP hcert (insert u A) L u hL₀ hL hu (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inr rfl
    · exact Or.inl (Finset.mem_insert_of_mem hz)) hprem herr hD
  have hcompdeg : ((1+u)*P L).totalDegree ≤ r+R :=
    (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_add _ _).trans (max_le (by simp) hu)) (hP L hL))
  have hnewdeg : (1+w).totalDegree ≤ r := (totalDegree_add _ _).trans (max_le (by simp) hw)
  have hh := valid_mul (consequence F D) f (admissible F) hf hrem hcompdeg hnewdeg
    (by exact_mod_cast (show K+(r+R)+r ≤ D by omega))
  have he : ML (((1+u)*P L)*(1+w))=ML ((1+w)*P L) := by
    apply multilinear_ext (ml_multilinear _) (ml_multilinear _)
    intro x
    simp only [eval_ml, map_mul, map_add, map_one, w]
    have ha : eval x u=0 ∨ eval x u=1 := by
      generalize eval x u = a
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ha with ha | ha <;>
      simp [ha, CharTwo.add_self_eq_zero, CharTwo.add_cancel_left, mul_comm]
  have hc := (valid_congr (consequence F D) f _ _ he).mp hh
  exact close_single (consequence F D) f (P L) w hc (herr w (Finset.mem_insert_self _ _))

lemma input_clause (J : Clause (Fin n)) (hJF : J∈F)
    (hL : ∀ u ∈ J.image litPoly, u.totalDegree ≤ r)
    (herr : ∀ u ∈ J.image litPoly, Valid (consequence F D) f (P (J.image litPoly)*u))
    (hD : K+2*R+2*r+2*width F ≤ D) :
    Valid (consequence F D) f (P (J.image litPoly)) := by
  classical
  let L := J.image litPoly
  let g := clauseCompl J
  have hJw : J.card ≤ width F := Finset.le_sup hJF
  have hgd : g.totalDegree ≤ J.card := by
    unfold g clauseCompl
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _l ∈ J, 1 := by
        apply Finset.sum_le_sum
        intro l hl
        have hd : (litPoly l).totalDegree ≤ 1 := LiftedClauseBasics.litPoly_degree l
        exact (totalDegree_add _ _).trans (max_le (by simp) hd)
      _ = _ := by simp
  have hg : ML g ∈ consequence F D := by
    apply (mem_consequence F _).mpr
    exact ⟨ml_multilinear _, pc_multilinearization F D g
      (pc_axiom F D g (Or.inl ⟨J,hJF,rfl⟩) (by omega))⟩
  have hfp : (ML (f*P L)).totalDegree ≤ K+R :=
    (ml_totalDegree_le _).trans ((totalDegree_mul _ _).trans (Nat.add_le_add hf (hP L hL)))
  have hgml := (ml_totalDegree_le g).trans hgd
  have hb : (((ML g).totalDegree+(ML (f*P L)).totalDegree : ℕ) : ℕ∞) ≤ (D : ℕ∞) := by
    exact_mod_cast (show (ML g).totalDegree+(ML (f*P L)).totalDegree ≤ D by omega)
  have hc := (admissible F).2 _ hg (ML (f*P L)) (ml_multilinear _) hb
  have hfirst : Valid (consequence F D) f (P L*g) := by
    change ML (f*(P L*g)) ∈ consequence F D
    convert hc using 1
    rw [ml_mul_left, ml_mul_right]
    congr 1
    ring
  have hsecond : Valid (consequence F D) f (P L*(1+g)) := by
    obtain ⟨v,hv,hdv⟩ := ClauseComplementCertificate.finite_product_certificate J litPoly
      (r := 1) (fun l hl => LiftedClauseBasics.litPoly_degree l)
    apply valid_certificate (consequence F D) f J (admissible F) hf _
      (fun l => P L*litPoly l) v
      (multiply_certificate J (P L) (1+g) litPoly v (congrArg ML hv))
    · intro l hl
      exact herr _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
    · intro l hl
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP L hL)
        (hL _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)))
    · intro l hl
      exact (hdv l).trans (by omega : (J.card-1)*1 ≤ width F)
    · exact_mod_cast (show K+(R+r)+width F ≤ D by omega)
  have hh := valid_add (consequence F D) f hfirst hsecond
  have he : P L*g+P L*(1+g)=P L := by
    ring_nf
    simp only [CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]
  rwa [he] at hh

theorem inference {E : RLine (Fin n) → Prop} {L : RLine (Fin n)}
    (hprev : ∀ L₀, E L₀ → (∀ u ∈ L₀, u.totalDegree ≤ r) ∧
      Valid (consequence F D) f (P L₀))
    (hL : ∀ u ∈ L, u.totalDegree ≤ r)
    (herr : ∀ u ∈ L, Valid (consequence F D) f (P L*u))
    (hD : K+2*R+2*r+2*width F ≤ D) (hinf : ResInfers F E L) :
    Valid (consequence F D) f (P L) := by
  classical
  have hbase : K+2*R+2*r ≤ D := by omega
  cases hinf with
  | axOne => simpa using herr 1 (Finset.mem_singleton_self _)
  | axBool v =>
    have h1 := herr (X v) (by simp)
    have h2 := herr (1+X v) (by simp)
    have hh := valid_add (consequence F D) f h1 h2
    have he : P {X v,1+X v}*X v+P {X v,1+X v}*(1+X v)=P {X v,1+X v} := by
      ring_nf
      simp only [CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]
    rwa [he] at hh
  | input J hJF => exact input_clause F f hf P hP hcert J hJF hL herr hD
  | weaken L L₀ hE hsub =>
    obtain ⟨hL₀,hprem⟩ := hprev L₀ hE
    exact structural F f hf P hP hcert L₀ L hL₀ hL
      (fun u hu => Or.inr (hsub hu)) hprem herr hbase
  | del A hE =>
    obtain ⟨hL₀,hprem⟩ := hprev (insert 0 L) hE
    apply structural F f hf P hP hcert (insert 0 L) L hL₀ hL _ hprem herr hbase
    intro u hu
    exact Finset.mem_insert.mp hu
  | lin A B u v hE₁ hE₂ =>
    obtain ⟨hL₁,hprem₁⟩ := hprev (insert u A) hE₁
    obtain ⟨hL₂,hprem₂⟩ := hprev (insert v B) hE₂
    let L := insert (1+u+v) (A∪B)
    have hcomp₁ := remove F f hf P hP hcert (insert u A) L u hL₁ hL
      (hL₁ u (by simp)) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Or.inr rfl
        · exact Or.inl (by simp [L,hz])) hprem₁ herr hbase
    have hcomp₂ := remove F f hf P hP hcert (insert v B) L v hL₂ hL
      (hL₂ v (by simp)) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Or.inr rfl
        · exact Or.inl (by simp [L,hz])) hprem₂ herr hbase
    have hh := valid_add (consequence F D) f hcomp₁ hcomp₂
    have he : (1+u)*P L+(1+v)*P L=(1+(1+u+v))*P L := by ring
    rw [he] at hh
    exact close_single (consequence F D) f (P L) (1+u+v) hh (herr _ (by simp [L]))
  | mul A u v hE =>
    obtain ⟨hL₀,hprem⟩ := hprev (insert u A) hE
    exact multiplication F f hf P hP hcert A u v hL₀ hL hprem herr hbase

theorem preservation (π : List (RLine (Fin n)))
    (hπ : IsResRefutation (r : ℕ∞) F π) (hEmpty : P ∅=1)
    (herr : ∀ L ∈ π, ∀ u ∈ L, Valid (consequence F D) f (P L*u))
    (hD : K+2*R+2*r+2*width F ≤ D) : ML f ∈ consequence F D := by
  rcases hπ with ⟨hdeg,hinfers,hlast⟩
  have hgood : ∀ L ∈ π, ∀ u ∈ L, u.totalDegree ≤ r := by
    intro L hL u hu
    exact_mod_cast hdeg L hL u hu
  have hindex : ∀ k (hk : k<π.length), Valid (consequence F D) f (P π[k]) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      apply inference F f hf P hP hcert _ (hgood _ (List.getElem_mem hk))
        (herr _ (List.getElem_mem hk)) hD (hinfers k hk)
      intro L hE
      obtain ⟨j,hjk,hj⟩ := hE
      obtain ⟨hjlen,hjval⟩ := List.getElem?_eq_some_iff.mp hj
      refine ⟨hgood L (List.mem_of_getElem? hj), ?_⟩
      simpa only [hjval] using ih j hjk hjlen
  have hall : ∀ L∈π, Valid (consequence F D) f (P L) := by
    intro L hL
    obtain ⟨k,hk,hval⟩ := List.mem_iff_getElem.mp hL
    simpa only [hval] using hindex k hk
  have hh := hall ∅ (List.mem_of_getLast? hlast)
  simpa only [Valid, hEmpty, mul_one] using hh

end AC02Frege.Supplement.ResRulePreservation
end

section
-- Inlined Solutions.ResCommonMultiplier

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace AC02Frege.Supplement.ResCommonMultiplier

open Module MvPolynomial LiftSAParity AC02Frege.BooleanAlgebra
open ResLineApproximation AdmissibleApproximation AdmissibleWeightedConsequence AdmissiblePCConsequence
open ProofComplexity.FiniteCodimensionLoss

lemma threshold_pos {n D K : ℕ} (F : CNF (Fin n)) (hF : ¬ PCDerivable F D 1) :
    0 < threshold (consequence F D) K := by
  have h1 : (1 : MvPolynomial (Fin n) (ZMod 2)) ∈ SemAC02.Ble (Fin n) K := by
    exact Submodule.subset_span ⟨∅, by simp, by simp [xMon]⟩
  have hlt : SemAC02.Ble (Fin n) K ⊓ consequence F D < SemAC02.Ble (Fin n) K := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hh : (1 : MvPolynomial (Fin n) (ZMod 2)) ∈
        SemAC02.Ble (Fin n) K ⊓ consequence F D := by rw [he]; exact h1
    exact one_not_mem F hF hh.2
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  have ht := threshold_rank_nullity (consequence F D) (K := K)
  omega

theorem rank_criterion {n D K r t : ℕ} (F : CNF (Fin n))
    (π : List (RLine (Fin n))) (hπ : IsResRefutation (r : ℕ∞) F π)
    (hrK : r≤K) (hKn : 2*K<n)
    (hD₁ : K+(t+2)*r ≤ D) (hD₂ : K+2*(t*r)+2*r+2*width F ≤ D) :
    (threshold (consequence F D) K : ℝ) ≤
      (π.length : ℝ)*Real.exp (-(etaFrac n K r*t))*(threshold (consequence F D) K : ℝ) := by
  classical
  let C := consequence F D
  let Good := fun L : RLine (Fin n) => ∀ u∈L, u.totalDegree≤r
  have hDf : ((K+(t+2)*r : ℕ) : ℕ∞) ≤ (D : ℕ∞) := by exact_mod_cast hD₁
  let b : (L : RLine (Fin n)) → Fin t → MvPolynomial (Fin n) (ZMod 2) → ZMod 2 :=
    fun L => if hL : Good L then Classical.choose (finite_set C (admissible F) L hL hrK hKn hDf)
      else fun _ _ => 0
  let P := fun L => lineProduct L (b L)
  have hP (L) (hL : Good L) : (P L).totalDegree ≤ t*r := lineProduct_degree L (b L) hL
  have hcert (L) (hL : Good L) :
      ∃ v : MvPolynomial (Fin n) (ZMod 2) → MvPolynomial (Fin n) (ZMod 2),
        ML (1+P L)=ML (∑ u∈L, v u*u) ∧ ∀ u, (v u).totalDegree≤t*r := by
    obtain ⟨v,hv,hd⟩ := lineProduct_certificate L (b L) hL
    exact ⟨v,hv, fun u => (hd u).trans (Nat.mul_le_mul_right r (Nat.sub_le t 1))⟩
  have hPempty : P ∅=1 := by
    simp only [P, lineProduct, ApproximantProducts.product, Finset.sum_empty, add_zero,
      Finset.prod_const_one]
    exact ml_of_multilinear _ (by simpa [xMon] using xMon_multilinear (∅ : Finset (Fin n)))
  let E := Real.exp (-(etaFrac n K r*t))*(threshold C K : ℝ)
  have hE : 0≤E := mul_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hGood : ∀ L∈π, Good L := by
    intro L hL u hu
    exact_mod_cast hπ.1 L hL u hu
  have hRank (L) (hL : L∈π.toFinset) : (rank C K L (P L) : ℝ) ≤ E := by
    have hg := hGood L (List.mem_toFinset.mp hL)
    dsimp only [P,b]
    rw [dif_pos hg]
    exact Classical.choose_spec (finite_set C (admissible F) L hg hrK hKn hDf)
  let B := SemAC02.Ble (Fin n) K
  let G := fun L => space C L (P L)
  let common := B ⊓ π.toFinset.inf G
  have hcommon : common ≤ B ⊓ C := by
    intro f hf
    have hfb := (SemAC02.BooleanDegreeSpaces.mem_Ble_iff K f).mp hf.1
    refine ⟨hf.1, ?_⟩
    have herr : ∀ L∈π, ∀ u∈L, Valid C f (P L*u) := by
      intro L hL u hu
      have hs := (mem_finset_inf π.toFinset G f).mp hf.2 L (List.mem_toFinset.mpr hL)
      have hx := ((mem_space C L (P L) f).mp hs).2 u hu
      simpa only [Valid, mul_assoc] using hx
    have hc := ResRulePreservation.preservation F f hfb.2 P hP hcert π hπ hPempty herr hD₂
    rwa [ml_of_multilinear f hfb.1] at hc
  have hdim := Submodule.finrank_mono hcommon
  have ht := threshold_rank_nullity C (K := K)
  have hle : threshold C K ≤ codim B (π.toFinset.inf G) := by
    change threshold C K ≤ finrank (ZMod 2) B-finrank (ZMod 2) common
    change finrank (ZMod 2) common ≤ finrank (ZMod 2) ↥(B⊓C) at hdim
    change threshold C K+finrank (ZMod 2) ↥(B⊓C)=finrank (ZMod 2) B at ht
    apply Nat.le_sub_of_add_le
    calc
      _ ≤ threshold C K+finrank (ZMod 2) ↥(B⊓C) := Nat.add_le_add_left hdim _
      _ = _ := ht
  have hcod := codim_finset B π.toFinset G
  have hsum : ((∑ L∈π.toFinset, rank C K L (P L) : ℕ) : ℝ) ≤ (π.length : ℝ)*E := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _L∈π.toFinset, E := Finset.sum_le_sum hRank
      _ = (π.toFinset.card : ℝ)*E := by simp
      _ ≤ (π.length : ℝ)*E := mul_le_mul_of_nonneg_right
        (by exact_mod_cast List.toFinset_card_le π) hE
  have hnat : threshold C K ≤ ∑ L∈π.toFinset, rank C K L (P L) := hle.trans hcod
  have hr : (threshold C K : ℝ) ≤ (π.length : ℝ)*E :=
    (by exact_mod_cast hnat : (threshold C K : ℝ) ≤ ((∑ L∈π.toFinset, rank C K L (P L) : ℕ) : ℝ)).trans hsum
  simpa only [E, mul_assoc] using hr

theorem log_bound {n D K r t : ℕ} (F : CNF (Fin n)) (hF : ¬ PCDerivable F D 1)
    (π : List (RLine (Fin n))) (hπ : IsResRefutation (r : ℕ∞) F π)
    (hrK : r≤K) (hKn : 2*K<n)
    (hD₁ : K+(t+2)*r ≤ D) (hD₂ : K+2*(t*r)+2*r+2*width F ≤ D) :
    etaFrac n K r*t ≤ Real.log π.length := by
  have hc := rank_criterion F π hπ hrK hKn hD₁ hD₂
  have hh : (0 : ℝ)<(threshold (consequence F D) K : ℝ) := by exact_mod_cast threshold_pos F hF
  have hS : (0 : ℝ)<(π.length : ℝ) := by
    have hn : π≠[] := by
      intro he
      have h := hπ.2.2
      rw [he] at h
      cases h
    exact_mod_cast List.length_pos_iff.mpr hn
  by_contra hbad
  have hb : Real.log (π.length : ℝ)<etaFrac n K r*t := lt_of_not_ge hbad
  have hs : (π.length : ℝ)*Real.exp (-(etaFrac n K r*t))<1 := by
    rw [← Real.exp_log hS, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have ht := mul_lt_mul_of_pos_right hs hh
  nlinarith

end AC02Frege.Supplement.ResCommonMultiplier
end

section
-- Inlined Solutions.PangBinomialRatio

set_option maxHeartbeats 2000000

namespace AC02Frege.Supplement.PangBinomialRatio

open Finset

lemma choose_le_count (n j : ℕ) : n.choose j ≤ monoCount n j := by
  unfold monoCount
  exact single_le_sum (fun i hi => Nat.zero_le _) (by simp)

lemma count_succ (n j : ℕ) : monoCount n (j+1)=monoCount n j+n.choose (j+1) := by
  unfold monoCount
  exact sum_range_succ _ _

lemma count_step_nat (n j : ℕ) (hjn : j<n) :
    (j+1)*monoCount n (j+1) ≤ (n+1)*monoCount n j := by
  have hc := Nat.choose_succ_right_eq n j
  have hm := choose_le_count n j
  have hb := Nat.mul_le_mul_right (n-j) hm
  have hd : n-j+j=n := Nat.sub_add_cancel (by omega)
  rw [count_succ]
  nlinarith

lemma count_step (n j : ℕ) (hjn : j<n) :
    ((j+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)*(monoCount n (j+1) : ℝ) ≤
      (monoCount n j : ℝ) := by
  have hh : (((j+1 : ℕ) : ℝ)*(monoCount n (j+1) : ℝ)) ≤
      ((n+1 : ℕ) : ℝ)*(monoCount n j : ℝ) := by exact_mod_cast count_step_nat n j hjn
  have hn : (0 : ℝ)<((n+1 : ℕ) : ℝ) := by positivity
  apply (mul_le_mul_iff_of_pos_right hn).mp
  calc
    _ = (((j+1 : ℕ) : ℝ)*(monoCount n (j+1) : ℝ)) := by field_simp
    _ ≤ _ := hh
    _ = _ := by ring

theorem count_ratio_power (n K r : ℕ) (hrK : r≤K) (hKn : K≤n) (a : ℝ) (ha : 0≤a)
    (hbase : a≤((K-r+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)) :
    a^r*(monoCount n K : ℝ) ≤ (monoCount n (K-r) : ℝ) := by
  have hchain : ∀ m, m≤r → a^m*(monoCount n K : ℝ) ≤ (monoCount n (K-m) : ℝ) := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hi := ih (by omega)
      have hstep := count_step n (K-m-1) (by omega)
      have heq : K-m-1+1=K-m := by omega
      rw [heq] at hstep
      have hsmall : a≤((K-m : ℕ) : ℝ)/((n+1 : ℕ) : ℝ) := hbase.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast (show K-r+1≤K-m by omega)) (by positivity))
      calc
        _ = a*(a^m*(monoCount n K : ℝ)) := by rw [pow_succ]; ring
        _ ≤ a*(monoCount n (K-m) : ℝ) := mul_le_mul_of_nonneg_left hi ha
        _ ≤ ((K-m : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)*(monoCount n (K-m) : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
        _ ≤ (monoCount n (K-m-1) : ℝ) := hstep
        _ = _ := by congr 2
  exact hchain r le_rfl

theorem eta_lower (n K r : ℕ) (hrK : r≤K) (hKn : K≤n) (a : ℝ) (ha : 0≤a)
    (hbase : a≤((K-r+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)) :
    a^r/2≤etaFrac n K r := by
  have h := count_ratio_power n K r hrK hKn a ha hbase
  have hM : (0 : ℝ)<(monoCount n K : ℝ) := by
    exact_mod_cast ApproximateBinomialRatios.monoCount_pos n K
  unfold etaFrac
  apply (le_div_iff₀ hM).mpr
  linarith

end AC02Frege.Supplement.PangBinomialRatio
end

section
-- Inlined Solutions.PangParameters

set_option maxHeartbeats 2000000

namespace AC02Frege.Supplement.PangParameters

theorem ready (n D r w : ℕ) (hr : 1≤r) (hDr : 32*r≤D) (hDw : 8*w≤D) (hDn : D≤n) :
    let K := D/4
    let t := D/(16*r)
    r≤K ∧ 2*K<n ∧ K+(t+2)*r≤D ∧ K+2*(t*r)+2*r+2*w≤D ∧
    (D : ℝ)/(128*r)*((D : ℝ)/(16*n))^r ≤ etaFrac n K r*t := by
  intro K t
  have hDpos : 0<D := by nlinarith
  have hn : 0<n := lt_of_lt_of_le hDpos hDn
  have h4K : 4*K≤D := by simpa only [K, Nat.mul_comm] using Nat.div_mul_le_self D 4
  have hKrem : D<4*(K+1) := Nat.lt_mul_div_succ D (by omega)
  have h16t : 16*r*t≤D := by
    simpa only [t, Nat.mul_comm] using Nat.div_mul_le_self D (16*r)
  have htrem : D<16*r*(t+1) := Nat.lt_mul_div_succ D (by nlinarith)
  have hrK : r≤K := by dsimp [K]; omega
  have hKn : 2*K<n := by nlinarith
  have hb₁ : K+(t+2)*r≤D := by nlinarith
  have hb₂ : K+2*(t*r)+2*r+2*w≤D := by nlinarith
  refine ⟨hrK,hKn,hb₁,hb₂,?_⟩
  have hnR : (0 : ℝ)<(n : ℝ) := by exact_mod_cast hn
  have hrR : (0 : ℝ)<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hbaseNat : D≤8*(K-r+1) := by omega
  have hbaseR : (D : ℝ)≤8*((K-r+1 : ℕ) : ℝ) := by exact_mod_cast hbaseNat
  have hn2 : ((n+1 : ℕ) : ℝ)≤2*(n : ℝ) := by exact_mod_cast (show n+1≤2*n by omega)
  have hbase : (D : ℝ)/(16*n)≤((K-r+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hbaseR (show 0≤((n+1 : ℕ) : ℝ) by positivity)
    have hh' := mul_le_mul_of_nonneg_left hn2 (show 0≤8*((K-r+1 : ℕ) : ℝ) by positivity)
    nlinarith
  have hη := PangBinomialRatio.eta_lower n K r hrK (by omega : K≤n)
    ((D : ℝ)/(16*n)) (by positivity) hbase
  have htR : (D : ℝ)/(32*r)≤(t : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<32*(r : ℝ))).mpr
    have hdiv : 2≤t := by
      dsimp [t]
      apply (Nat.le_div_iff_mul_le (by nlinarith : 0<16*r)).mpr
      nlinarith
    have hremR : (D : ℝ)<16*(r : ℝ)*((t : ℝ)+1) := by exact_mod_cast htrem
    have ht1 : (1 : ℝ)≤(t : ℝ) := by exact_mod_cast (show 1≤t by omega)
    nlinarith
  have hp : 0≤((D : ℝ)/(16*n))^r := by positivity
  calc
    _ ≤ ((D : ℝ)/(32*r))*(((D : ℝ)/(16*n))^r/2) := by
      have hh : (D : ℝ)/(128*r)≤(D : ℝ)/(64*r) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
      calc
        _ ≤ ((D : ℝ)/(64*r))*((D : ℝ)/(16*n))^r := mul_le_mul_of_nonneg_right hh hp
        _ = _ := by ring
    _ ≤ (t : ℝ)*(etaFrac n K r) := mul_le_mul htR hη (div_nonneg hp (by norm_num)) (by positivity)
    _ = _ := by ring

end AC02Frege.Supplement.PangParameters
end

section
-- Inlined Solutions.PangDegreeSize

set_option maxHeartbeats 2000000

namespace AC02Frege.Supplement.PangDegreeSize

open LiftSAParity

theorem degree_size {n : ℕ} (F : CNF (Fin n)) (D r : ℕ)
    (hunsat : ¬ Satisfiable F) (hdeg : ¬ AC02Frege.PCDerivable F D 1)
    (hr : 32*r≤D) (hw : 8*AC02Frege.width F≤D) (hDn : D≤n)
    (π : List (RLine (Fin n))) (hπ : IsResRefutation (r : ℕ∞) F π) :
    (D : ℝ)/(128*r)*((D : ℝ)/(16*n))^r ≤ Real.log π.length := by
  by_cases hr0 : r=0
  · have hlen : 1≤π.length := by
      have hn : π≠[] := by
        intro he
        have hh := hπ.2.2
        rw [he] at hh
        cases hh
      exact List.length_pos_iff.mpr hn
    simpa [hr0] using Real.log_nonneg (show (1 : ℝ)≤(π.length : ℝ) by exact_mod_cast hlen)
  · have hr1 : 1≤r := by omega
    obtain ⟨hrK,hKn,hD₁,hD₂,hnum⟩ := PangParameters.ready n D r (width F) hr1 hr hw hDn
    exact hnum.trans (ResCommonMultiplier.log_bound F hdeg π hπ hrK hKn hD₁ hD₂)

end AC02Frege.Supplement.PangDegreeSize
end

open AC02Frege AC02Frege.Supplement MvPolynomial LiftSAParity

theorem solution {n : ℕ} (F : CNF (Fin n)) (D r : ℕ)
    (hunsat : ¬ Satisfiable F) (hdeg : ¬ AC02Frege.PCDerivable F D 1)
    (hr : 32 * r ≤ D) (hw : 8 * AC02Frege.width F ≤ D) (hDn : D ≤ n)
    (π : List (RLine (Fin n))) (hπ : IsResRefutation (r : ℕ∞) F π) :
    (D : ℝ) / (128 * r) * ((D : ℝ) / (16 * n)) ^ r ≤ Real.log π.length  := by
  exact AC02Frege.Supplement.PangDegreeSize.degree_size F D r hunsat hdeg hr hw hDn π hπ
