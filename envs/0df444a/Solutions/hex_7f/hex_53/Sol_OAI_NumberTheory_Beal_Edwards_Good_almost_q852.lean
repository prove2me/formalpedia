-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Edwards.Good.almost_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:35:50.894489+00:00
-- url     : https://prove2.me/submissions/152404b6-e367-4a79-a294-419eb2473f88

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_56.hex_61.Def_OAIQ852BL008
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_bd.hex_ac.Thm_OAI_NumberTheory_Beal_Edwards_Good_flip_q852
import Theorems.hex_e7.hex_73.Thm_OAI_NumberTheory_Beal_Edwards_shear_polar_q852

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Form
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

variable {R S : Type}

namespace Form

lemma ext {v w : Form R} (h : ∀ i, v.get i = w.get i) : v = w :=
  congrArg ofFn (funext h)

lemma map_swap (f : R → S) (v : Form R) :
    v.swap.map f = (v.map f).swap := rfl

end Form

variable [Zero R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [SMul ℕ R]

/- Universal charts: the form in the frame (P, rotated normalized gradient at P)
where we take the gradient of either the form Z or its normalized Hessian Y.
These are formulas in the invariants (x,y,z) at P. -/

variable [Zero S] [Add S] [Sub S] [Neg S] [Mul S] [Pow S ℕ] [SMul ℕ S]

namespace Preserves

variable {f : R → S} (h : Preserves f)
include h

lemma shear (v : Form R) (a : R) :
    (v.shear a).map f = (v.map f).shear (f a) := by
  simp only [Form.map, Form.shear, h.add, h.mul, h.smul]

end Preserves

lemma intCast_preserves (A : Type) [CommRing A] : Preserves (Int.cast : ℤ → A) := by
  constructor <;> simp [nsmul_eq_mul]

end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Tactic_PackedRingCore
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed polynomial identity check: soundness

Our packed-ring tactic verifies a commutative-ring identity by Kronecker substitution.
We reduce it to a single kernel integer equality test: substitute widely-separated
powers into LHS - RHS. To pack more tightly for (multi)homogeneous inputs the checker
accepts linear relations on exponents; it verifies them by weighted degree bounds.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Tactic.PackedRing
variable {n : ℕ}

open MvPolynomial

private lemma literal_eq {R : Type*} [CommRing R] (k : ℕ) : (literal k : R) = k := by
  simp [literal]
  split_ifs <;> simp_all

private lemma eval_natural {R : Type*} [CommRing R] (f : ℤ →+* R)
    (v : Fin n → R) (e : Expr n) :
    eval₂Hom f v (e.eval X) = e.eval v := by
  unfold Expr.eval
  induction e <;> simp only [literal_eq, eval₂Hom_X', map_natCast, map_neg,
    map_add, map_sub, map_mul, map_pow, *]

private lemma major_natural {R : Type*} [CommSemiring R] (f : ℕ →+* R)
    (v : Fin n → R) (e : Expr n) :
    eval₂Hom f v (e.major X) = e.major v := by
  unfold Expr.major
  induction e <;> simp only [eval₂Hom_X', map_natCast, map_add, map_mul, map_pow, *]

section
variable {p p' : MvPolynomial (Fin n) ℤ} {q q' : MvPolynomial (Fin n) ℕ}

private lemma dominated_nat (k : ℕ) : Dominated (n := n) k k := by
  intro d
  rw [← map_natCast (C (R := ℤ) (σ := Fin n)), ← map_natCast (C (R := ℕ) (σ := Fin n)),
    coeff_C, coeff_C]
  split <;> simp

private lemma Dominated.neg (h : Dominated p q) : Dominated (-p) q := by
  intro d; simpa [coeff_neg] using h d

private lemma Dominated.add (h : Dominated p q) (h' : Dominated p' q') :
    Dominated (p + p') (q + q') := by
  intro d
  simp only [coeff_add]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h d) (h' d))

private lemma Dominated.mul (h : Dominated p q) (h' : Dominated p' q') :
    Dominated (p * p') (q * q') := by
  intro d
  rw [coeff_mul, coeff_mul]
  apply (Int.natAbs_sum_le ..).trans
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (h x.1) (h' x.2)

private lemma Dominated.pow (h : Dominated p q) (k : ℕ) : Dominated (p ^ k) (q ^ k) := by
  induction k with
  | zero => simpa using dominated_nat (n := n) 1
  | succ _ ih => simpa only [pow_succ] using ih.mul h

end

private lemma eval_dominated (e : Expr n) : Dominated (e.eval X) (e.major X) := by
  unfold Expr.eval Expr.major
  induction e with
  | var i =>
    intro d
    change Int.natAbs ((X i).coeff d) ≤ (X i).coeff d
    rw [coeff_X, coeff_X]
    split <;> simp
  | num k => simpa only [literal_eq] using dominated_nat (n := n) k
  | neg _ h => exact h.neg
  | add _ _ h h' => exact h.add h'
  | sub _ _ h h' => simpa only [sub_eq_add_neg] using h.add h'.neg
  | mul _ _ h h' => exact h.mul h'
  | pow _ k h => exact h.pow k

private lemma coeff_le_bound (e : Expr n) (d : Fin n →₀ ℕ) :
    Int.natAbs ((e.eval X).coeff d) ≤ e.bound := by
  apply (eval_dominated e d).trans
  unfold Expr.bound
  rw [← major_natural (RingHom.id ℕ)]
  change (e.major X).coeff d ≤ eval₂ _ _ _
  rw [eval₂_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one, RingHom.id_apply]
  by_cases hd : (e.major X).coeff d = 0
  · exact hd ▸ Nat.zero_le _
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (mem_support_iff.mpr hd)

section
variable {w : Fin n → ℤ} {p q : MvPolynomial (Fin n) ℤ} {a b : WithBot ℤ}

private lemma Below.neg (h : Below w p a) : Below w (-p) a := by
  unfold Below
  rw [support_neg]
  exact h

private lemma Below.add (h : Below w p a) (h' : Below w q b) :
    Below w (p + q) (max a b) := by
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with hp | hq
  · exact le_max_of_le_left (h d hp)
  · exact le_max_of_le_right (h' d hq)

private lemma Below.mul (h : Below w p a) (h' : Below w q b) :
    Below w (p * q) (a + b) := by
  intro d hd
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  have eqn : linear w (i + j) = linear w i + linear w j := by
    simp [linear, mul_add, Finset.sum_add_distrib]
  rw [eqn, WithBot.coe_add]
  exact add_le_add (h i hi) (h' j hj)

private lemma Below.pow (h : Below w p a) (k : ℕ) : Below w (p ^ k) (k • a) := by
  induction k with
  | zero => simp [Below, linear]
  | succ _ ih => simpa only [pow_succ, succ_nsmul] using ih.mul h

end

private lemma upper_correct (e : Expr n) (w : Fin n → ℤ) :
    Below w (e.eval X) (e.upper w) := by
  unfold Expr.eval Expr.upper
  induction e with
  | var i =>
    change Below w (X i) (w i)
    unfold Below
    rw [support_X]
    simp [linear, Finsupp.single_apply, apply_ite, Finset.sum_ite_eq]
  | num k =>
    change Below w (literal k) (if k = 0 then ⊥ else ↑(0 : ℤ))
    rw [literal_eq]
    split
    · subst k; simp [Below]
    · intro d hd
      rw [mem_support_iff, ← map_natCast C, coeff_C] at hd
      split at hd
      · subst d; simp [linear]
      · contradiction
  | neg _ h => exact h.neg
  | add _ _ h h' => exact h.add h'
  | sub _ _ h h' => simpa only [sub_eq_add_neg] using h.add h'.neg
  | mul _ _ h h' => exact h.mul h'
  | pow _ k h => exact h.pow k

private lemma width_correct (e : Expr n) (w : Fin n → ℤ)
    {a b : Fin n →₀ ℕ} (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support) :
    linear w a - linear w b ≤ (e.width w : ℤ) := by
  have h := add_le_add (upper_correct e w _ ha) (upper_correct e (-w) _ hb)
  have eqn : linear (-w) b = -linear w b := by simp [linear]
  rw [← WithBot.coe_add, eqn, ← sub_eq_add_neg] at h
  unfold Expr.width
  generalize e.upper w + e.upper (-w) = s at *
  cases s with
  | bot => simp at h
  | coe c => exact le_trans (WithBot.coe_le_coe.mp h) (Int.self_le_toNat _)

private lemma skip_recovers (e : Expr n) (hs : Hints n) {a b : Fin n →₀ ℕ}
    (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support) (k : Fin n)
    (skip : e.skip hs k.val = true)
    (prev : ∀ i : Fin n, i.val < k.val → a i = b i) :
    a k = b k := by
  cases hint : hs k.val with
  | none => simp [Expr.skip, hint] at skip
  | some w =>
    simp [Expr.skip, hint, k.isLt] at skip
    obtain ⟨hw, h0⟩ := skip
    have eqn : linear (truncate k.val w) a = linear (truncate k.val w) b := by
      have h := width_correct e (truncate k.val w) ha hb
      have h' := width_correct e (truncate k.val w) hb ha
      rw [h0] at h h'
      omega
    replace eqn := sub_eq_zero.mpr eqn
    unfold linear at eqn
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k] at eqn
    · simp [truncate] at eqn
      have := mul_left_cancel₀ hw (sub_eq_zero.mp eqn)
      exact_mod_cast this
    · intro i _ hik
      by_cases h : k.val < i.val
      · simp [truncate, h]
      · rw [prev i (by omega), sub_self]
    · simp

private lemma recover_pair {rad x y a b : ℕ}
    (h₁ : (x : ℤ) - y ≤ rad) (h₂ : (y : ℤ) - x ≤ rad)
    (he : (rad + 1) * a + x = (rad + 1) * b + y) :
    a = b ∧ x = y := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have h := Nat.mul_le_mul_left (rad + 1) hab
    rw [Nat.mul_succ] at h
    omega
  · omega
  · have h := Nat.mul_le_mul_left (rad + 1) hab
    rw [Nat.mul_succ] at h
    omega

private lemma injective (e : Expr n) (hs : Hints n) {a b : Fin n →₀ ℕ}
    (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support)
    (m : ℕ) (hm : m ≤ n)
    (he : linear (e.weight hs m) a = linear (e.weight hs m) b) :
    ∀ i : Fin n, i.val < m → a i = b i := by
  induction m with
  | zero => simp
  | succ k ih =>
    let t : Fin n := ⟨k, by omega⟩
    specialize ih (by omega)
    change linear (if e.skip hs k then e.weight hs k else _) a =
      linear (if e.skip hs k then e.weight hs k else _) b at he
    suffices key : (∀ i : Fin n, i.val < k → a i = b i) ∧ a t = b t by
      intro i hi
      obtain lt | eq := lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)
      · exact key.left i lt
      · exact (Fin.ext eq : i = t) ▸ key.right
    by_cases h : e.skip hs k = true
    · rw [ite_eq_left h] at he
      exact ⟨ih he, skip_recovers e hs ha hb t h (ih he)⟩
    · rw [ite_eq_right h] at he
      let r := e.width (axis k) + 1
      have axisEq (i : Fin n) : k = i.val ↔ t = i := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have form (d : Fin n →₀ ℕ) :
          linear (fun i => r * e.weight hs k i + if k = i.1 then 1 else 0) d =
          r * linear (e.weight hs k) d + d t := by
        simp [linear, add_mul, mul_assoc, Finset.sum_add_distrib, axisEq, Finset.mul_sum]
      replace he := (form a).symm.trans (he.trans (form b))
      have ax (d : Fin n →₀ ℕ) : linear (axis k) d = (d t : ℤ) := by
        simp [linear, axis, axisEq]
      have h₁ := width_correct e (axis k) ha hb
      have h₂ := width_correct e (axis k) hb ha
      rw [ax, ax] at h₁ h₂
      obtain ⟨h₃, h₄⟩ := recover_pair h₁ h₂ he
      exact ⟨ih h₃, h₄⟩

private lemma zero_of_test (e : Expr n) (hs : Hints n) (h : e.test hs = 0) : poly e = 0 := by
  let w := e.weight hs n
  let B : ℤ := ↑(e.bound + 1 : ℕ)
  let f := fun d => (poly e).coeff d * B ^ linear w d
  have hc : ∑ d ∈ (poly e).support, f d = 0 := by
    change e.eval (fun i => B ^ w i) = 0 at h
    rw [← eval_natural (RingHom.id ℤ)] at h
    change eval₂ _ _ (poly e) = 0 at h
    rw [eval₂_eq'] at h
    simpa only [f, linear, Nat.cast_id, RingHom.id_apply, ← pow_mul,
      Finset.prod_pow_eq_pow_sum] using h
  by_contra hne
  obtain ⟨a, ha, hmin⟩ := (poly e).support.exists_min_image (linear w)
    (Finset.nonempty_iff_ne_empty.mpr fun he => hne (support_eq_empty.mp he))
  have hd : B ^ (linear w a + 1) ∣ f a := by
    rw [← Finset.add_sum_erase _ f ha] at hc
    rw [eq_neg_of_add_eq_zero_left hc]
    apply dvd_neg.mpr
    refine Finset.dvd_sum fun d hd => ?_
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_ne (hmin d hm) fun he => hne ?_
    exact Finsupp.ext fun i => injective e hs hm ha n le_rfl he.symm i i.isLt
  have hb : B ≠ 0 := by unfold B; omega
  dsimp only [f] at hd
  rw [pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ hb)] at hd
  have hlt : ((poly e).coeff a).natAbs < B.natAbs := by
    rw [show B.natAbs = e.bound + 1 from Int.natAbs_natCast _]
    exact Nat.lt_succ_iff.mpr (coeff_le_bound e a)
  exact hlt.not_ge (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    (Int.natAbs_dvd_natAbs.mpr hd))

/-- Soundness of the packed check. -/
theorem equal_of_test {R : Type*} [CommRing R] (v : Fin n → R)
    (a b : Expr n) (hs : Hints n) (h : (Expr.sub a b).test hs = 0) :
    a.eval v = b.eval v := by
  apply sub_eq_zero.mp
  change (Expr.sub a b).eval v = 0
  rw [← eval_natural (Int.castRingHom R)]
  change eval₂Hom _ _ (poly _) = 0
  rw [zero_of_test _ _ h, map_zero]

end OAI.NumberTheory.Beal.Tactic.PackedRing
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Klein
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Icosahedral identities

See Form for context/credits. We use the classical icosahedral binary forms
(Klein), here scaled to allow easy calculations over the reals. We include
explicit polar and transformation formulas.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

/-! ## Polar coefficients of the degree-twelve Klein form

In `Z (u P + v Q)` the coefficient of `u^(12-i) v^i` is the polar
coefficient times `choose(12,i)`, divided by seven when `i = 6`.
This is the basis of `Form`. Swapping `P` and `Q` gives the opposite slot.
-/

variable (P Q : Point)


set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma swap_polar : polar Q P = (polar P Q).swap := by exact (@OAI.NumberTheory.Beal.Edwards.Form.ext Real (OAI.NumberTheory.Beal.Edwards.polar Q P) (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @OAI.NumberTheory.Beal.Edwards.Slot.casesOn (fun (t : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq OAI.NumberTheory.Beal.Edwards.Slot i t → @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) i (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i0) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i0 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.Z Q)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i0 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i1) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i1 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real
    (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff1 Q P)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i1 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i2) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i2 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff2 Q P)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i2 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i3) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i3 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff3 Q P)) i
    (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i3 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i4) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i4 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff4 Q P)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i4 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i5) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i5 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff5 Q P)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i5 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i6) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i6 (fun
    (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) ((by (try delta OAI.NumberTheory.Beal.Edwards.Form.get OAI.NumberTheory.Beal.Edwards.polar OAI.NumberTheory.Beal.Edwards.Form.swap OAI.NumberTheory.Beal.Edwards.Slot.deg.match_1); exact ((by (try delta OAI.NumberTheory.Beal.Edwards.polarCoeff6); exact (@OAI.NumberTheory.Beal.Tactic.PackedRing.equal_of_test (nat_lit 4) Real Real.commRing (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList Real Real.commRing (nat_lit 4) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u Q) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v Q) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v P) (@List.nil Real)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 144))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add
    (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 42)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 6))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat
    (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 6)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 6)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 42)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat
    (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 6)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 36)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 5)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 225)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow
    (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 4))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 2))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 2))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
    (nat_lit 3)))) (nat_lit 2)))) (nat_lit 4)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 400)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 3))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 3))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat
    (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 3))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 225)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 2))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 4))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 4))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 36)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
    (nat_lit 3)))) (nat_lit 0))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 42)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 6)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 6))
    (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 6)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 42)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 6))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var
    (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 5))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 144))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 42)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var
    (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 6))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 6)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow
    (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 6)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 42)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4)
    (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 6)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 36)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 5)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 225)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 4))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat
    (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 2))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 2))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 4)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 400)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat
    (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 3))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 3))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 3))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul
    (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 225)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (nat_lit 2))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 4))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 4))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat
    (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 36)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
    (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 42)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 5))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow
    (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 6)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 6)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (nat_lit 6)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 42)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow
    (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (nat_lit 6))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (nat_lit 5))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 4) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (@List.nil (Option (List Int)))))))) ((by decide +kernel))))))) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i6 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i7) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i7 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff5 P Q)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i7 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i8) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i8 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real
    (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff4 P Q)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i8 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i9) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i9 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff3 P Q)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i9 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i10) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i10 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff2 P Q)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i10 h))
    (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i11) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i11 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.polarCoeff1 P Q)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i11 h)) (fun (h : @Eq OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i12) ↦ @Eq.ndrec OAI.NumberTheory.Beal.Edwards.Slot OAI.NumberTheory.Beal.Edwards.Slot.i12 (fun (i : OAI.NumberTheory.Beal.Edwards.Slot) ↦ @Eq Real (@OAI.NumberTheory.Beal.Edwards.Form.get Real (OAI.NumberTheory.Beal.Edwards.polar Q P) i) (@OAI.NumberTheory.Beal.Edwards.Form.get Real (@OAI.NumberTheory.Beal.Edwards.Form.swap Real (OAI.NumberTheory.Beal.Edwards.polar P Q)) i)) (@Eq.refl Real (OAI.NumberTheory.Beal.Edwards.Z P)) i (@Eq.symm OAI.NumberTheory.Beal.Edwards.Slot i OAI.NumberTheory.Beal.Edwards.Slot.i12 h)) (@Eq.refl OAI.NumberTheory.Beal.Edwards.Slot i))

end
end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds over the reals (see Form for context/credits)

First, uniform bounds on the forms in terms of the Euclidean norm. For some
idea of how the positivity certificates in `angular` were obtained, put

  d = (u² + v²)², t = uv(u²+uv-v²).

Several key forms are homogeneous polynomials in d and t. Consequently they
can be bounded by univariate methods, with t/d in [-3/19,9/22].
The certificates use expansion in the Bernstein basis there (or on one of
the subintervals cut out by 1/5), after removing some even-powered factors.
For example: Z = -1728 t (d² - td - t²), so one can factor (d-3t)² out of
320 d³ + Z and expand the remaining degree-one polynomial in the basis
{19t + 3d, 9d - 22t}.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

lemma N_nonneg (P : Point) : 0 ≤ N P := by
  simpa only [N, dot, sq] using add_nonneg (sq_nonneg P.u) (sq_nonneg P.v)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma gram (P Q : Point) :
    N P * N Q = det P Q ^ 2 + dot P Q ^ 2 := by
  unfold N dot det
  exact (@OAI.NumberTheory.Beal.Tactic.PackedRing.equal_of_test (nat_lit 4) Real Real.commRing (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList Real Real.commRing (nat_lit 4) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u Q) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v Q) (@List.nil Real)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))))) (nat_lit 2)) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.pow (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))))) (nat_lit 2))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 4) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))))) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (@List.nil (Option (List Int)))))))) ((by decide +kernel)))

lemma det_sq_le (P Q : Point) : det P Q ^ 2 ≤ N P * N Q := by
  rw [gram]
  exact le_add_of_nonneg_right (sq_nonneg _)

end
end OAI.NumberTheory.Beal.Edwards
end
end

section
-- module Solutions.OAIQ852BL.Beal_Edwards_Descent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent to a small obstruction (see Form for context/credits)

* Call a frame (P,Q) in the physical real plane "good" if its determinant
  is ±1, the binary form Z is integral in this frame (with our polar
  convention), and some point of its lattice (with coprime coordinates)
  gives a target solution under (Z,Y).
* A target solution lifts to a physical point P, and our formulas with
  rotated gradients allow us to embed P into a good frame.
* Reduce (shorten) this frame preserving goodness.
* The reduced frame gives an obstruction in the sense of Spec.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards

noncomputable section

namespace Good

variable {P Q : Point}

/- Changes of frame -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma swap (h : Good P Q) : Good Q P := by
  constructor
  · rw [show det Q P = -det P Q by unfold det; exact (@OAI.NumberTheory.Beal.Tactic.PackedRing.equal_of_test (nat_lit 4) Real Real.commRing (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList Real Real.commRing (nat_lit 4) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u Q) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v Q) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u P) (@List.nil Real)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 4) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (@List.nil (Option (List Int)))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))), neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.swap, by rw [Form.map_swap, e, ← swap_polar]⟩
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨n,m,z,y,cp.symm,bad,?_⟩
    rw [show add (dil n Q) (dil m P) = add (dil m P) (dil n Q) by
      ext <;> exact add_comm _ _]
    exact hh

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma det_flip : det P (dil (-1) Q) = -det P Q := by
  dsimp only [det,dil]; exact (@OAI.NumberTheory.Beal.Tactic.PackedRing.equal_of_test (nat_lit 4) Real Real.commRing (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList Real Real.commRing (nat_lit 4) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v Q) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u Q) (@List.nil Real)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 1))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.num (nat_lit 4) (nat_lit 1))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 4) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 4) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 3))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 4) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (@List.nil (Option (List Int)))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma det_shear (a : ℝ) : det P (add Q (dil a P)) = det P Q := by
  dsimp only [det,add,dil]; exact (@OAI.NumberTheory.Beal.Tactic.PackedRing.equal_of_test (nat_lit 5) Real Real.commRing (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList Real Real.commRing (nat_lit 5) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v Q) (@List.cons Real a (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u Q) (@List.nil Real))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 5) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))))) (@List.nil (Option (List Int))))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma shear (h : Good P Q) (a : ℤ) : Good P (add Q (dil a P)) := by
  constructor
  · rw [det_shear, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.shear a, by rw [(intCast_preserves ℝ).shear, e, shear_polar_q852]⟩
  · obtain ⟨m,n,z,y,cp,bad,hh⟩ := h.hit
    refine ⟨m-n*a,n,z,y, by simpa using cp, bad, ?_⟩

    have e : add (dil ((m:ℝ)-n*a) P) (dil n (add Q (dil a P))) =
        add (dil m P) (dil n Q) := by
      ext <;> dsimp only [add,dil] <;> first
                                         | exact
                                             (@OAI.NumberTheory.Beal.Tactic.PackedRing.equal_of_test (nat_lit 5) Real Real.commRing (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList Real Real.commRing (nat_lit 5) (@List.cons Real (@Int.cast Real Real.instIntCast m) (@List.cons Real (@Int.cast Real Real.instIntCast n) (@List.cons Real (@Int.cast Real Real.instIntCast a) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u Q) (@List.nil Real))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 5) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))))))) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))))) (@List.nil (Option (List Int))))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))
                                         | exact
                                             (@OAI.NumberTheory.Beal.Tactic.PackedRing.equal_of_test (nat_lit 5) Real Real.commRing (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList Real Real.commRing (nat_lit 5) (@List.cons Real (@Int.cast Real Real.instIntCast m) (@List.cons Real (@Int.cast Real Real.instIntCast n) (@List.cons Real (@Int.cast Real Real.instIntCast a) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v Q) (@List.nil Real))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 5) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))))))) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))))))) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))))) (@List.nil (Option (List Int))))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))
    rw [Int.cast_sub, Int.cast_mul, e]
    exact hh

lemma pos (h : Good P Q) : 0 < N P := by
  have d := det_sq_le P Q
  rw [h.det_sq] at d
  exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one d) (N_nonneg Q)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma center (h : Good P Q) : ∃ Q', Good P Q' ∧
    0 ≤ det P Q' * X P ∧ |dot P Q'| ≤ 0.5 * N P := by
  obtain ⟨R, hr, hx⟩ : ∃ R, Good P R ∧ 0 ≤ det P R * X P := by
    rcases le_total 0 (det P Q * X P) with hx|hx
    · exact ⟨Q,h,hx⟩
    · refine ⟨_, h.flip_q852, ?_⟩
      rwa [det_flip, neg_mul, neg_nonneg]
  let a := round (dot P R / N P)
  refine ⟨_, hr.shear (-a), by rwa [det_shear], ?_⟩
  have e : dot P (add R (dil (-(a:ℝ)) P)) = (dot P R / N P - a) * N P := by
    rw [sub_mul, div_mul_cancel₀ _ h.pos.ne']
    dsimp only [add,dil,N,dot]
    exact (@OAI.NumberTheory.Beal.Tactic.PackedRing.equal_of_test (nat_lit 5) Real Real.commRing (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.varsOfList Real Real.commRing (nat_lit 5) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u R) (@List.cons Real (@Int.cast Real Real.instIntCast (@round Real Real.instRing Real.linearOrder Real.instFloorRing (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.Beal.Edwards.dot P R) (OAI.NumberTheory.Beal.Edwards.N P)))) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v R) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.u P) (@List.cons Real (OAI.NumberTheory.Beal.Edwards.Point.v P) (@List.nil Real))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.neg (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.sub (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.add (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 3) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 3))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.mul (nat_lit 5) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Expr.var (nat_lit 5) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (nat_lit 4) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 4)))))))) (@OAI.NumberTheory.Beal.Tactic.PackedRing.Meta.hintsOfList (nat_lit 5) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))))))) (@List.cons (Option (List Int)) (@Option.none (List Int)) (@List.cons (Option (List Int)) (@Option.some (List Int) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))))) (@List.nil (Option (List Int))))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))
  rw [Int.cast_neg, e, abs_mul, abs_of_pos h.pos]
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  rw [show (0.5:ℝ) = 1/2 by norm_num]
  exact abs_sub_round _

/-- Minimize up to a small additive tolerance. -/
lemma almost_q852_oai (hne : ∃ P Q, Good P Q) :
    ∃ P Q, Good P Q ∧ 0 ≤ det P Q * X P ∧
      |dot P Q| ≤ 0.5 * N P ∧ N P ≤ N Q + 0.0001 := by
  let S := {r | ∃ P Q, Good P Q ∧ r = N P}
  have ne : S.Nonempty := by
    obtain ⟨P,Q,h⟩ := hne
    exact ⟨_,P,Q,h,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P,Q,_,rfl⟩
    exact N_nonneg P
  obtain ⟨_, ⟨P,R,h,rfl⟩, hlo⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right (sInf S) (by norm_num : (0:ℝ) < 0.0001))
  obtain ⟨Q,hq,hx,hd⟩ := h.center
  exact ⟨P,Q,hq,hx,hd, hlo.le.trans (add_le_add
    (csInf_le bd ⟨Q,P,hq.swap,rfl⟩) le_rfl)⟩

end Good

end

end OAI.NumberTheory.Beal.Edwards
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Edwards.Good.almost_q852_oai := @OAI.NumberTheory.Beal.Edwards.Good.almost_q852_oai
