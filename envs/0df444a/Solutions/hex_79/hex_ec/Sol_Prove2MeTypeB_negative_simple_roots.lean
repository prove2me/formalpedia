-- Prove2me | solution 1 for Prove2MeTypeB.negative_simple_roots
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T19:00:18.231151+00:00
-- url     : https://prove2.me/submissions/625ebfdd-3f41-4b87-89da-3a813a6ff723

import Definitions.hex_83.hex_e1.Def_Prove2MeTypeB
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue

namespace Prove2MeTypeB

open Polynomial
open scoped BigOperators

private theorem natDegree_X_mul_finSum_le {n : ℕ} (p : Fin n → Polynomial ℝ)
    (hp : ∀ i, (p i).natDegree ≤ n - 1) : (X * ∑ i, p i).natDegree ≤ n := by
  cases n with
  | zero => simp
  | succ n =>
    have hsum := natDegree_sum_le_of_forall_le Finset.univ p (fun i _ => hp i)
    simpa [Nat.add_comm] using natDegree_mul_le_of_le (natDegree_X (R := ℝ)).le hsum

theorem typeA_natDegree_le (n : ℕ) : (typeA n).natDegree ≤ n - 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [typeA]
    · simp [typeA]
    · rw [typeA]
      apply natDegree_add_le_of_degree_le
      · exact (ih (n + 1) (by omega)).trans (by omega)
      · apply natDegree_X_mul_finSum_le
        intro j
        have hj := j.isLt
        refine (natDegree_mul_le_of_le (natDegree_C_mul_le _ _) le_rfl).trans ?_
        have h₁ := ih (j.val + 2) (by omega)
        have h₂ := ih (n - j.val) (by omega)
        omega

theorem typeB_isMonicOfDegree (n : ℕ) (hn : 1 ≤ n) :
    IsMonicOfDegree (typeB n) (n - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · omega
    · rw [typeB.eq_2]
      simp [typeB.eq_1]
    · let pure : Fin (n + 1) → Polynomial ℝ := fun j =>
        C (Nat.choose (n + 1) (j.val + 1) : ℝ) *
          typeB (j.val + 1) * typeB (n + 1 - (j.val + 1))
      let mixed : Fin n → Polynomial ℝ := fun j =>
        C ((Nat.choose (n + 1) (j.val + 2) : ℝ) * 2 ^ (j.val + 2)) *
          typeA (j.val + 2) * typeB (n + 2 - (j.val + 2))
      have hlast : pure (Fin.last n) = typeB (n + 1) := by
        simp [pure, typeB.eq_1]
      have hprev : IsMonicOfDegree (typeB (n + 1)) n := ih (n + 1) (by omega) (by omega)
      have hpure : (X * ∑ j : Fin n, pure j.castSucc).natDegree ≤ n := by
        apply natDegree_X_mul_finSum_le
        intro j
        have hj := j.isLt
        simp only [pure, Fin.val_castSucc]
        refine (natDegree_mul_le_of_le (natDegree_C_mul_le _ _) le_rfl).trans ?_
        rw [(ih (j.val + 1) (by omega) (by omega)).natDegree_eq,
          (ih (n + 1 - (j.val + 1)) (by omega) (by omega)).natDegree_eq]
        omega
      have hmixed : (X * ∑ j, mixed j).natDegree ≤ n := by
        apply natDegree_X_mul_finSum_le
        intro j
        have hj := j.isLt
        dsimp only [mixed]
        refine (natDegree_mul_le_of_le (natDegree_C_mul_le _ _) le_rfl).trans ?_
        have hA := typeA_natDegree_le (j.val + 2)
        rw [(ih (n + 2 - (j.val + 2)) (by omega) (by omega)).natDegree_eq]
        omega
      rw [typeB]
      change IsMonicOfDegree (typeB (n + 1) + X * (∑ j, pure j) +
        X * (∑ j, mixed j)) (n + 1)
      rw [Fin.sum_univ_castSucc, hlast, mul_add, ← add_assoc]
      have htop : IsMonicOfDegree (X * typeB (n + 1)) (n + 1) := by
        simpa [Nat.add_comm] using (isMonicOfDegree_X (R := ℝ)).mul hprev
      have hrest := natDegree_add_le_of_degree_le hprev.natDegree_eq.le hpure
      exact (htop.add_left (hrest.trans_lt (Nat.lt_succ_self n))).add_right
        (hmixed.trans_lt (Nat.lt_succ_self n))

theorem typeB_natDegree (n : ℕ) (hn : 1 ≤ n) : (typeB n).natDegree = n - 1 :=
  (typeB_isMonicOfDegree n hn).natDegree_eq

theorem typeB_monic (n : ℕ) (hn : 1 ≤ n) : (typeB n).Monic :=
  (typeB_isMonicOfDegree n hn).monic

theorem factorization_of_distinct_roots {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]
    {p : Polynomial R} (hp : p ≠ 0) (r : ι → R) (hr : Function.Injective r)
    (hroot : ∀ i, p.eval (r i) = 0) (hcard : Fintype.card ι = p.natDegree) :
    p = C p.leadingCoeff * ∏ i, (X - C (r i)) := by
  let e : ι ↪ R := ⟨r, hr⟩
  let s := Finset.univ.map e
  have hs : s.card = p.natDegree := by simpa [s] using hcard
  have hroots : p.roots = s.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ hs.ge hp
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hroot i
  have hcount : p.roots.card = p.natDegree := by
    rw [hroots]
    exact hs
  calc
    p = C p.leadingCoeff * (p.roots.map fun a => X - C a).prod :=
      (C_leadingCoeff_mul_prod_multiset_X_sub_C hcount).symm
    _ = C p.leadingCoeff * ∏ i, (X - C (r i)) := by
      rw [hroots, Finset.prod_map_val, Finset.prod_map]
      rfl

end Prove2MeTypeB

namespace Prove2MeTypeB

open Polynomial

noncomputable section

abbrev deformE (q : ℝ) : ℝ := 2 / (1 + q)
abbrev deformK (q : ℝ) : ℝ := (1 + q)^2 / 2

def deformX (q y : ℝ) : ℝ :=
  (q * y ^ (-deformE q) - q⁻¹ * y ^ (2 - deformE q)) / (1 + q)

def deformSlope (q y : ℝ) : ℝ :=
  -(deformK q)⁻¹ * (y^2+q) * y ^ (-1-deformE q)

theorem deformE_pos {q : ℝ} (hq : 0 < q) : 0 < deformE q := by
  unfold deformE
  positivity

theorem deformE_lt {q : ℝ} (hq : 0 < q) : deformE q < 2 := by
  unfold deformE
  apply (div_lt_iff₀ (by positivity)).2
  linarith

theorem hasDerivAt_deformX {q y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    HasDerivAt (deformX q) (deformSlope q y) y := by
  have h1 := (Real.hasDerivAt_rpow_const (x := y) (p := -deformE q) (Or.inl hy.ne')).const_mul q
  have h2 := (Real.hasDerivAt_rpow_const (x := y) (p := 2-deformE q) (Or.inl hy.ne')).const_mul q⁻¹
  have h : HasDerivAt (deformX q) _ y := (h1.sub h2).div_const (1 + q)
  refine h.congr_deriv ?_
  unfold deformSlope
  rw [show -deformE q - 1 = -1-deformE q by ring,
    show 2-deformE q-1 = (-1-deformE q) + 2 by ring,
    Real.rpow_add hy, Real.rpow_two]
  unfold deformK deformE
  field_simp
  ring

/-- A polynomial times a positive power weight and two positive denominators. -/
def deformShape (q t : ℝ) (m k : ℕ) (p : Polynomial ℝ) (y : ℝ) : ℝ :=
  y ^ t * p.eval y / ((y^2+q)^m * (y+q)^k)

def deformStep (q t : ℝ) (m k : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (C (2 * (m : ℝ)) * X^2 * (X+C q) + C (k : ℝ) * X * (X^2+C q) -
    C t * (X^2+C q) * (X+C q)) * p - X * (X^2+C q) * (X+C q) * p.derivative

theorem hasDerivAt_deformShape {q y : ℝ} (hq : 0 < q) (hy : 0 < y)
    (t : ℝ) (m k : ℕ) (p : Polynomial ℝ) :
    HasDerivAt (deformShape q t m k p)
      (-deformShape q (t-1) (m+1) (k+1) (deformStep q t m k p) y) y := by
  have h₁ := (hasDerivAt_pow 2 y).add_const q
  have h₂ := (hasDerivAt_id y).add_const q
  have hden : (y^2+q)^m * (y+q)^k ≠ 0 := by positivity
  have hp := (Real.hasDerivAt_rpow_const (x := y) (p := t) (Or.inl hy.ne')).mul (p.hasDerivAt y)
  have h : HasDerivAt (deformShape q t m k p) _ y := hp.div ((h₁.pow m).mul (h₂.pow k)) hden
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one,
    deformShape, deformStep, eval_sub, eval_add, eval_mul, eval_pow, eval_C,
    eval_X, Nat.cast_ofNat, pow_succ (y^2+q) m, pow_succ (y+q) k]
  have hpow (a : ℝ) (n : ℕ) : (n : ℝ) * a^(n-1) * a = n * a^n := by
    cases n with
    | zero => simp
    | succ n => simp [pow_succ, mul_assoc]
  have ht : y ^ t = y ^ (t-1) * y := calc
    y ^ t = y ^ ((t-1)+1) := by congr 1 <;> ring
    _ = y ^ (t-1) * y := by rw [Real.rpow_add hy, Real.rpow_one]
  rw [ht]
  have hA : y^2+q ≠ 0 := by positivity
  have hB : y+q ≠ 0 := by positivity
  field_simp
  linear_combination
    -(p.eval y * 2 * y * y * (y+q)^k * (y+q)) * hpow (y^2+q) m -
    (p.eval y * y * (y^2+q)^m * (y^2+q)) * hpow (y+q) k

end

end Prove2MeTypeB

namespace Prove2MeTypeB

open Polynomial

noncomputable section

def deformH (P : ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  deformK q ^ (n+1) * deformShape q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n) y

def deformG (Q : ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  deformK q ^ (n+1) * deformShape q (1+(n+1 : ℕ)*deformE q) (2*n+3) 0 (Q n) y

def deformQStep (q t : ℝ) (m : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  (C (2 * (m : ℝ)) * X^2 - C t * (X^2+C q)) * p - X*(X^2+C q)*p.derivative

theorem deformStep_zero_right (q t : ℝ) (m : ℕ) (p : Polynomial ℝ) :
    deformStep q t m 0 p = deformQStep q t m p * (X + C q) := by
  simp only [deformStep, deformQStep, Nat.cast_zero, map_zero, zero_mul, add_zero]
  ring

private theorem step_weight {q y : ℝ} (hq : 0 < q) (hy : 0 < y)
    (n m k : ℕ) (p : Polynomial ℝ) :
    -(deformK q)^(n+1) * deformShape q ((1+(n+1 : ℕ)*deformE q)-1) (m+1) k p y =
      deformSlope q y * ((deformK q)^(n+2) *
        deformShape q (1+(n+2 : ℕ)*deformE q) (m+2) k p y) := by
  have hK : deformK q ≠ 0 := by unfold deformK; positivity
  have hA : y^2+q ≠ 0 := by positivity
  have hB : y+q ≠ 0 := by positivity
  simp only [deformShape, deformSlope, pow_succ (deformK q) (n+1), pow_succ (y^2+q) (m+1)]
  have he : (-1-deformE q) + (1+(n+2 : ℕ)*deformE q) = (1+(n+1 : ℕ)*deformE q)-1 := by
    push_cast
    ring
  rw [← he, Real.rpow_add hy]
  field_simp

theorem hasDerivAt_deformH {P : ℕ → Polynomial ℝ} {q y : ℝ} (hq : 0 < q) (hy : 0 < y)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (n : ℕ) : HasDerivAt (deformH P q n) (deformSlope q y * deformH P q (n+1) y) y := by
  have h := (hasDerivAt_deformShape hq hy (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n)).const_mul
    (deformK q ^ (n+1))
  refine h.congr_deriv ?_
  change deformK q^(n+1) * -deformShape q _ _ _ _ y = _
  rw [mul_neg, ← neg_mul, ← hP]
  have hm : 2*(n+1)+1 = (2*n+1)+2 := by omega
  change _ = deformSlope q y * (deformK q^(n+2) * deformShape q _ (2*(n+1)+1) (n+1+2) _ y)
  rw [hm]
  exact step_weight hq hy n (2*n+1) (n+1+2) (P (n+1))

theorem hasDerivAt_deformG {Q : ℕ → Polynomial ℝ} {q y : ℝ} (hq : 0 < q) (hy : 0 < y)
    (hQ : ∀ n, Q (n+1) = deformQStep q (1+(n+1 : ℕ)*deformE q) (2*n+3) (Q n))
    (n : ℕ) : HasDerivAt (deformG Q q n) (deformSlope q y * deformG Q q (n+1) y) y := by
  have h := (hasDerivAt_deformShape hq hy (1+(n+1 : ℕ)*deformE q) (2*n+3) 0 (Q n)).const_mul
    (deformK q ^ (n+1))
  refine h.congr_deriv ?_
  rw [mul_neg, ← neg_mul, deformStep_zero_right, ← hQ]
  have hc : deformShape q (1+(n+1 : ℕ)*deformE q-1) (2*n+3+1) 1 (Q (n+1) * (X+C q)) y =
      deformShape q (1+(n+1 : ℕ)*deformE q-1) (2*n+3+1) 0 (Q (n+1)) y := by
    simp only [deformShape, eval_mul, eval_add, eval_X, eval_C, pow_one, pow_zero, mul_one]
    have hB : y+q ≠ 0 := by positivity
    have hA : y^2+q ≠ 0 := by positivity
    field_simp
  rw [hc]
  have hm : 2*(n+1)+3 = (2*n+3)+2 := by omega
  change _ = deformSlope q y * (deformK q^(n+2) * deformShape q _ (2*(n+1)+3) 0 _ y)
  rw [hm]
  exact step_weight hq hy n (2*n+3) 0 (Q (n+1))

def deformEta (q : ℝ) : ℝ := (q-1)/(2*q)

def deformGSeed (q : ℝ) : Polynomial ℝ := C (deformEta q) * (X^2-C q) + C 2 * X

theorem hasDerivAt_deformH_seed {P : ℕ → Polynomial ℝ} {q y : ℝ}
    (hq : 0 < q) (hy : 0 < y) (hP : P 0 = 1) :
    HasDerivAt (fun z => 1/(z+q)) (deformSlope q y * deformH P q 0 y) y := by
  have hB : y+q ≠ 0 := by positivity
  have hA : y^2+q ≠ 0 := by positivity
  have hK : deformK q ≠ 0 := by unfold deformK; positivity
  refine ((hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id y).add_const q) hB).congr_deriv ?_
  simp only [deformH, deformSlope, deformShape, hP, id_eq, zero_mul, eval_one, zero_add,
    Nat.cast_one, one_mul, mul_one, pow_one, zero_sub]
  have he : (-1-deformE q) + (1+deformE q) = 0 := by ring
  have hpow := (Real.rpow_add hy ( -1-deformE q) (1+deformE q)).symm
  rw [he, Real.rpow_zero] at hpow
  generalize y ^ (-1-deformE q) = u at hpow ⊢
  generalize y ^ (1+deformE q) = v at hpow ⊢
  field_simp
  linear_combination (y^2+q) * hpow

theorem hasDerivAt_deformG_seed {Q : ℕ → Polynomial ℝ} {q y : ℝ}
    (hq : 0 < q) (hy : 0 < y) (hQ : Q 0 = deformGSeed q) :
    HasDerivAt (fun z => (1+deformEta q*z)/(z^2+q)) (deformSlope q y * deformG Q q 0 y) y := by
  have hA : y^2+q ≠ 0 := by positivity
  have hK : deformK q ≠ 0 := by unfold deformK; positivity
  have h₁ := ((hasDerivAt_id y).const_mul (deformEta q)).const_add 1
  have h₂ := (hasDerivAt_pow 2 y).add_const q
  refine (h₁.div h₂ hA).congr_deriv ?_
  simp only [deformG, deformSlope, deformShape, hQ, deformGSeed, id_eq,
    zero_add, Nat.cast_one, one_mul, mul_one, pow_one, pow_zero, Nat.cast_ofNat, Nat.reduceSub,
    eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  have he : (-1-deformE q) + (1+deformE q) = 0 := by ring
  have hpow := (Real.rpow_add hy (-1-deformE q) (1+deformE q)).symm
  rw [he, Real.rpow_zero] at hpow
  generalize y ^ (-1-deformE q) = u at hpow ⊢
  generalize y ^ (1+deformE q) = v at hpow ⊢
  field_simp
  linear_combination (y^2+q)^3 * (deformEta q * (y^2-q) + 2*y) * hpow

end

end Prove2MeTypeB

namespace Prove2MeTypeB

open Polynomial
open scoped Topology

noncomputable section

theorem deformSlope_ne_zero {q y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    deformSlope q y ≠ 0 := by
  have hK : 0 < deformK q := by unfold deformK; positivity
  unfold deformSlope
  have h1 : -(deformK q)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hK)
  exact ne_of_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 (by positivity))
    (Real.rpow_pos_of_pos hy _))

theorem deformX_eq_zero_iff {q y : ℝ} (hq : 0 < q) (hy : 0 < y) :
    deformX q y = 0 ↔ y = q := by
  unfold deformX
  have he : 2-deformE q = -deformE q + 2 := by ring
  rw [he, Real.rpow_add hy, Real.rpow_two]
  have hq1 : 1 + q ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hq1]
  have heq : q * y ^ (-deformE q) - q⁻¹ * (y ^ (-deformE q) * y^2) =
      y ^ (-deformE q) * (q - q⁻¹*y^2) := by ring
  rw [heq, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hy _).ne', sub_eq_zero]
  constructor
  · intro h
    have h' : q*q = y^2 := by
      have h'' := congrArg (q * ·) h
      simpa [← mul_assoc, mul_inv_cancel₀ hq.ne'] using h''
    nlinarith
  · rintro rfl
    field_simp

theorem deformH_eq_zero_iff {P : ℕ → Polynomial ℝ} {q y : ℝ}
    (hq : 0 < q) (hy : 0 < y) (n : ℕ) : deformH P q n y = 0 ↔ (P n).IsRoot y := by
  unfold deformH deformShape IsRoot
  have hK : deformK q ≠ 0 := by unfold deformK; positivity
  have hden : (y^2+q)^(2*n+1)*(y+q)^(n+2) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hK), div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos hy _).ne']

theorem deformG_eq_zero_iff {Q : ℕ → Polynomial ℝ} {q y : ℝ}
    (hq : 0 < q) (hy : 0 < y) (n : ℕ) : deformG Q q n y = 0 ↔ (Q n).IsRoot y := by
  unfold deformG deformShape IsRoot
  have hK : deformK q ≠ 0 := by unfold deformK; positivity
  have hden : (y^2+q)^(2*n+3)*(y+q)^0 ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hK), div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos hy _).ne']

private theorem deform_seed_identity {P : ℕ → Polynomial ℝ} {q y : ℝ} (hq : 0 < q) (hy : 0 < y)
    (hP0 : P 0 = 1) :
    (1+deformEta q*y)/(y^2+q) = 1/(y+q) + deformX q y * deformH P q 0 y := by
  simp only [deformEta, deformX, deformH, deformShape, hP0, eval_one, Nat.cast_one,
    zero_add, one_mul, mul_one, pow_one]
  have he : 2-deformE q = -deformE q+2 := by ring
  rw [he, Real.rpow_add hy, Real.rpow_two]
  have he' : -deformE q + (1+deformE q) = 1 := by ring
  have hp := (Real.rpow_add hy (-deformE q) (1+deformE q)).symm
  rw [he', Real.rpow_one] at hp
  generalize y ^ (-deformE q) = u at hp ⊢
  generalize y ^ (1+deformE q) = v at hp ⊢
  have hA : y^2+q ≠ 0 := by positivity
  have hB : y+q ≠ 0 := by positivity
  have hL : 1+q ≠ 0 := by positivity
  unfold deformK
  field_simp
  linear_combination (q+y^2)*(y^2-q^2)*(1+q) * hp

variable {P Q : ℕ → Polynomial ℝ} {q : ℝ}

theorem deformGH_identity (hq : 0 < q) (hP0 : P 0 = 1) (hQ0 : Q 0 = deformGSeed q)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (hQ : ∀ n, Q (n+1) = deformQStep q (1+(n+1 : ℕ)*deformE q) (2*n+3) (Q n)) :
    ∀ n y, 0 < y → deformG Q q n y = ((n : ℝ)+2)*deformH P q n y + deformX q y*deformH P q (n+1) y := by
  intro n
  induction n with
  | zero =>
    intro y hy
    have hf := hasDerivAt_deformG_seed hq hy hQ0
    have hg := (hasDerivAt_deformH_seed hq hy hP0).add
      ((hasDerivAt_deformX hq hy).mul (hasDerivAt_deformH hq hy hP 0))
    have hev : (fun z => (1+deformEta q*z)/(z^2+q)) =ᶠ[𝓝 y]
        (fun z => 1/(z+q) + deformX q z * deformH P q 0 z) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using deform_seed_identity hq hz hP0
    have h := (hf.congr_of_eventuallyEq hev.symm).unique hg
    apply mul_right_injective₀ (deformSlope_ne_zero hq hy)
    simp only [Nat.cast_zero, zero_add]
    linear_combination h
  | succ n ih =>
    intro y hy
    have hf := hasDerivAt_deformG hq hy hQ n
    have hg := ((hasDerivAt_deformH hq hy hP n).const_mul ((n : ℝ)+2)).add
      ((hasDerivAt_deformX hq hy).mul (hasDerivAt_deformH hq hy hP (n+1)))
    have hev : deformG Q q n =ᶠ[𝓝 y]
        (fun z => ((n : ℝ)+2)*deformH P q n z + deformX q z * deformH P q (n+1) z) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using ih z hz
    have h := (hf.congr_of_eventuallyEq hev.symm).unique hg
    apply mul_right_injective₀ (deformSlope_ne_zero hq hy)
    push_cast
    linear_combination h

theorem hasDerivAt_deformW {y : ℝ} (hq : 0 < q) (hy : 0 < y) (n : ℕ)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (hGH : deformG Q q n y = ((n : ℝ)+2)*deformH P q n y + deformX q y*deformH P q (n+1) y) :
    HasDerivAt (fun z => deformX q z^(n+2)*deformH P q n z)
      (deformSlope q y * deformX q y^(n+1) * deformG Q q n y) y := by
  refine (((hasDerivAt_deformX hq hy).pow (n+2)).mul (hasDerivAt_deformH hq hy hP n)).congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [hGH, show n+2-1 = n+1 by omega, pow_succ (deformX q y) (n+1)]
  push_cast
  ring

end

end Prove2MeTypeB

namespace Prove2MeTypeB

open Polynomial
open scoped Topology

noncomputable section

private theorem deformShape_deriv_zero_iff {q y t k₀ : ℝ} {m k : ℕ} {p : Polynomial ℝ}
    (hq : 0 < q) (hy : 0 < y) (hk₀ : k₀ ≠ 0) (hroot : p.IsRoot y) :
    deriv (fun z => k₀ * deformShape q t m k p z) y = 0 ↔ p.derivative.IsRoot y := by
  have h := ((hasDerivAt_deformShape hq hy t m k p).const_mul k₀).deriv
  rw [h, mul_eq_zero, or_iff_right hk₀, neg_eq_zero]
  unfold deformShape IsRoot
  have hden : (y^2+q)^(m+1)*(y+q)^(k+1) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos hy _).ne']
  have hp : p.eval y = 0 := hroot
  simp only [deformStep, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, hp,
    mul_zero, zero_sub, neg_eq_zero]
  have hA : y^2+q ≠ 0 := by positivity
  have hB : y+q ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero hy.ne' hA) hB)]

theorem deformH_derivative_root {P : ℕ → Polynomial ℝ} {q y : ℝ} (hq : 0 < q)
    (hy : 0 < y) (n : ℕ)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (hroot : (P n).IsRoot y) : (P (n+1)).IsRoot y ↔ (P n).derivative.IsRoot y := by
  have hK : deformK q ≠ 0 := by unfold deformK; positivity
  rw [← deformH_eq_zero_iff hq hy]
  have h : deriv (deformH P q n) y = 0 ↔ deformH P q (n+1) y = 0 := by
    rw [(hasDerivAt_deformH hq hy hP n).deriv, mul_eq_zero, or_iff_right (deformSlope_ne_zero hq hy)]
  exact h.symm.trans (deformShape_deriv_zero_iff hq hy (pow_ne_zero _ hK) hroot)

theorem deformG_derivative_root {Q : ℕ → Polynomial ℝ} {q y : ℝ} (hq : 0 < q)
    (hy : 0 < y) (n : ℕ) (hroot : (Q n).IsRoot y)
    (hzero : deriv (deformG Q q n) y = 0) : (Q n).derivative.IsRoot y := by
  have hK : deformK q ≠ 0 := by unfold deformK; positivity
  exact (deformShape_deriv_zero_iff hq hy (pow_ne_zero (n+1) hK) hroot).1 hzero

theorem deformG_root_at_multiple_P {P Q : ℕ → Polynomial ℝ} {q y : ℝ}
    (hq : 0 < q) (hy : 0 < y) (n : ℕ)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (hGH : ∀ n y, 0 < y → deformG Q q n y = ((n : ℝ)+2)*deformH P q n y + deformX q y*deformH P q (n+1) y)
    (hyroot : (P n).IsRoot y) (hyderiv : (P n).derivative.IsRoot y) :
    (Q n).IsRoot y ∧ (y = q → (Q n).derivative.IsRoot y) := by
  have h1 := (deformH_eq_zero_iff hq hy n).2 hyroot
  have h2 := (deformH_eq_zero_iff hq hy (n+1)).2
    ((deformH_derivative_root hq hy n hP hyroot).2 hyderiv)
  have h3 : (Q n).IsRoot y := (deformG_eq_zero_iff hq hy n).1 (by simp [hGH n y hy, h1, h2])
  refine ⟨h3, fun hyq => deformG_derivative_root hq hy n h3 ?_⟩
  have hder := ((hasDerivAt_deformH hq hy hP n).const_mul ((n : ℝ)+2)).add
    ((hasDerivAt_deformX hq hy).mul (hasDerivAt_deformH hq hy hP (n+1)))
  have hev : (fun z => ((n : ℝ)+2)*deformH P q n z + deformX q z * deformH P q (n+1) z) =ᶠ[𝓝 y]
      deformG Q q n := by
    filter_upwards [Ioi_mem_nhds hy] with z hz using (hGH n z hz).symm
  rw [(hder.congr_of_eventuallyEq hev.symm).deriv, h2, (deformX_eq_zero_iff hq hy).2 hyq]
  ring

end

end Prove2MeTypeB

namespace Prove2MeTypeB

open Filter Set
open scoped Topology

noncomputable section

/-- The increasing map from the open unit interval onto the positive half-line. -/
def compactPhi (t : ℝ) : ℝ := (1 - t)⁻¹ - 1

/-- The inverse coordinate on the positive half-line. -/
def compactPsi (y : ℝ) : ℝ := 1 - (1 + y)⁻¹

theorem compactPhi_compactPsi (y : ℝ) : compactPhi (compactPsi y) = y := by
  unfold compactPhi compactPsi
  rw [sub_sub_cancel, inv_inv, add_comm, add_sub_cancel_right]

theorem compactPsi_compactPhi (t : ℝ) : compactPsi (compactPhi t) = t := by
  unfold compactPhi compactPsi
  rw [show 1 + ((1 - t)⁻¹ - 1) = (1 - t)⁻¹ by ring, inv_inv, sub_sub_cancel]

theorem compactPsi_mem_Ioo {y : ℝ} (hy : 0 < y) : compactPsi y ∈ Ioo 0 1 := by
  have h : 0 < 1 + y := by linarith
  exact ⟨sub_pos.mpr ((inv_lt_one₀ h).2 (by linarith)), sub_lt_self _ (inv_pos.mpr h)⟩

private theorem compactPhi_pos {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < compactPhi t :=
  sub_pos.mpr ((one_lt_inv₀ (sub_pos.mpr ht.2)).2 (sub_lt_self _ ht.1))

private theorem compactPhi_strictMonoOn : StrictMonoOn compactPhi (Iio 1) := by
  intro a ha b hb hab
  exact sub_lt_sub_right ((inv_lt_inv₀ (sub_pos.mpr ha) (sub_pos.mpr hb)).2
    (sub_lt_sub_left hab 1)) 1

private theorem hasDerivAt_compactPhi {t : ℝ} (ht : t < 1) :
    HasDerivAt compactPhi ((1 - t) ^ 2)⁻¹ t := by
  have h := ((hasDerivAt_id t).const_sub (1 : ℝ)).fun_inv (sub_ne_zero.mpr ht.ne')
  unfold compactPhi
  simpa only [id_eq, neg_neg, one_div] using h.sub_const 1

private theorem tendsto_compactPhi_zero :
    Tendsto compactPhi (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [compactPhi] using
      (hasDerivAt_compactPhi (show (0 : ℝ) < 1 by norm_num)).continuousAt.continuousWithinAt.tendsto
  · filter_upwards [eventually_mem_nhdsWithin, (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with t ht0 ht1
    exact compactPhi_pos ⟨ht0, ht1⟩

private theorem tendsto_compactPhi_one : Tendsto compactPhi (𝓝[<] (1 : ℝ)) atTop := by
  have h : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).continuousAt.continuousWithinAt.tendsto
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show t < 1 from ht)
  have hinv : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp h
  unfold compactPhi
  simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) hinv

open Classical in
/-- The transformed zeros, with the selected ends of the positive half-line inserted. -/
def rolleEndpoints (S : Finset ℝ) (left right : Bool) : Finset ℝ :=
  let E := S.image compactPsi
  let E := if left then insert 0 E else E
  if right then insert 1 E else E

open Classical in
theorem mem_rolleEndpoints {S : Finset ℝ} {left right : Bool} {t : ℝ} :
    t ∈ rolleEndpoints S left right ↔
      (right = true ∧ t = 1) ∨ (left = true ∧ t = 0) ∨ ∃ y ∈ S, compactPsi y = t := by
  cases left <;> cases right <;> simp [rolleEndpoints]

theorem rolleEndpoints_card {S : Finset ℝ} (hpos : ∀ y ∈ S, 0 < y) (left right : Bool) :
    (rolleEndpoints S left right).card =
      S.card + (if left then 1 else 0) + (if right then 1 else 0) := by
  classical
  have hinj : Set.InjOn compactPsi (S : Set ℝ) := fun x _ y _ h => by
    simpa only [compactPhi_compactPsi] using congrArg compactPhi h
  have hcard := Finset.card_image_of_injOn hinj
  have hinterior {t : ℝ} (ht : t ∈ S.image compactPsi) : t ∈ Ioo 0 1 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    exact compactPsi_mem_Ioo (hpos y hy)
  have h₀ : (0 : ℝ) ∉ S.image compactPsi := fun ht => (lt_irrefl 0) (hinterior ht).1
  have h₁ : (1 : ℝ) ∉ S.image compactPsi := fun ht => (lt_irrefl 1) (hinterior ht).2
  have h₁' : (1 : ℝ) ∉ insert 0 (S.image compactPsi) := by simp [h₁]
  cases left <;> cases right <;>
    simp [rolleEndpoints, Finset.card_insert_of_notMem, hcard, h₀, h₁, h₁']

/-- Consecutive compactified zeros bracket an increasing family of stationary points.
A selected left end represents `0⁺`, and a selected right end represents `+∞`. -/
theorem exists_compactified_rolle_gaps {f D : ℝ → ℝ} (S : Finset ℝ) (left right : Bool)
    (hderiv : ∀ y, 0 < y → HasDerivAt f (D y) y)
    (hpos : ∀ y ∈ S, 0 < y) (hzero : ∀ y ∈ S, f y = 0)
    (hleft : left = true → Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hright : right = true → Tendsto f atTop (𝓝 0)) :
    let n := S.card + (if left then 1 else 0) + (if right then 1 else 0)
    let e := (rolleEndpoints S left right).orderEmbOfFin (rolleEndpoints_card hpos left right)
    ∃ c : Fin (n - 1) ↪o ℝ, ∀ i,
      0 < c i ∧ c i ∉ S ∧ D (c i) = 0 ∧
      compactPsi (c i) ∈ Ioo (e ⟨i, by have := i.isLt; omega⟩)
        (e ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) := by
  classical
  intro n e
  let E := rolleEndpoints S left right
  let lo (i : Fin (n - 1)) : Fin n := ⟨i, by have := i.isLt; omega⟩
  let hi (i : Fin (n - 1)) : Fin n := ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
  have hemem (j : Fin n) : e j ∈ E := Finset.orderEmbOfFin_mem _ _ _
  have hbounds {t : ℝ} (ht : t ∈ E) : t ∈ Icc 0 1 := by
    rcases mem_rolleEndpoints.mp ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact Ioo_subset_Icc_self (compactPsi_mem_Ioo (hpos y hy))
  let F := f ∘ compactPhi
  have hcomp {t : ℝ} (ht : t ∈ Ioo 0 1) :
      HasDerivAt F (D (compactPhi t) * ((1 - t) ^ 2)⁻¹) t :=
    (hderiv _ (compactPhi_pos ht)).comp t (hasDerivAt_compactPhi ht.2)
  have hlim_left {t : ℝ} (ht : t ∈ E) (ht1 : t < 1) :
      Tendsto F (𝓝[>] t) (𝓝 0) := by
    rcases mem_rolleEndpoints.mp ht with ⟨_, rfl⟩ | ⟨hl, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (lt_irrefl 1 ht1).elim
    · exact (hleft hl).comp tendsto_compactPhi_zero
    · simpa [F, compactPhi_compactPsi, hzero y hy] using
        (hcomp (compactPsi_mem_Ioo (hpos y hy))).continuousAt.continuousWithinAt.tendsto
  have hlim_right {t : ℝ} (ht : t ∈ E) (ht0 : 0 < t) :
      Tendsto F (𝓝[<] t) (𝓝 0) := by
    rcases mem_rolleEndpoints.mp ht with ⟨hr, rfl⟩ | ⟨_, rfl⟩ | ⟨y, hy, rfl⟩
    · exact (hright hr).comp tendsto_compactPhi_one
    · exact (lt_irrefl 0 ht0).elim
    · simpa [F, compactPhi_compactPsi, hzero y hy] using
        (hcomp (compactPsi_mem_Ioo (hpos y hy))).continuousAt.continuousWithinAt.tendsto
  have hgap (i : Fin (n - 1)) : ∃ t ∈ Ioo (e (lo i)) (e (hi i)), D (compactPhi t) = 0 := by
    have hab : e (lo i) < e (hi i) := e.strictMono (Nat.lt_succ_self (i : ℕ))
    have ha := hbounds (hemem (lo i))
    have hb := hbounds (hemem (hi i))
    obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero' hab
      (hlim_left (hemem (lo i)) (hab.trans_le hb.2))
      (hlim_right (hemem (hi i)) (ha.1.trans_lt hab))
      (fun t ht => hcomp ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩)
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ht.2.trans_le hb.2).ne'
    exact ⟨t, ht, (mul_eq_zero.mp hz).resolve_right (inv_ne_zero (pow_ne_zero _ hne))⟩
  choose t hbetween hD using hgap
  have ht (i : Fin (n - 1)) : t i ∈ Ioo 0 1 :=
    ⟨(hbounds (hemem (lo i))).1.trans_lt (hbetween i).1,
      (hbetween i).2.trans_le (hbounds (hemem (hi i))).2⟩
  have hc : StrictMono (fun i => compactPhi (t i)) := by
    intro i j hij
    have hle : hi i ≤ lo j := Fin.le_def.mpr (Fin.lt_def.mp hij)
    exact compactPhi_strictMonoOn (ht i).2 (ht j).2
      ((hbetween i).2.trans_le ((e.monotone hle).trans (hbetween j).1.le))
  refine ⟨OrderEmbedding.ofStrictMono _ hc, fun i => ⟨compactPhi_pos (ht i), ?_, hD i, ?_⟩⟩
  · intro hy
    have hmem : t i ∈ E := mem_rolleEndpoints.mpr
      (Or.inr (Or.inr ⟨compactPhi (t i), hy, compactPsi_compactPhi _⟩))
    have hrange : Set.range e = (E : Set ℝ) := Finset.range_orderEmbOfFin _ _
    obtain ⟨j, hj⟩ := hrange.symm ▸ (show t i ∈ (E : Set ℝ) from hmem)
    have hlo : lo i < j := e.lt_iff_lt.mp (hj.symm ▸ (hbetween i).1)
    have hhi : j < hi i := e.lt_iff_lt.mp (hj.symm ▸ (hbetween i).2)
    have h₁ := Fin.lt_def.mp hlo
    have h₂ := Fin.lt_def.mp hhi
    dsimp [lo, hi] at h₁ h₂
    omega
  · change compactPsi (compactPhi (t i)) ∈ _
    rw [compactPsi_compactPhi]
    exact hbetween i

end

end Prove2MeTypeB

namespace Prove2MeTypeB

open Filter Polynomial
open scoped Topology

noncomputable section

private def deformAZero (P : ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  deformK q ^ (n + 1) * (P n).eval y / ((y ^ 2 + q) ^ (2 * n + 1) * (y + q) ^ (n + 2))

private def deformATop (P : ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  deformK q ^ (n + 1) * ((P n).eval y / y ^ (3 * n)) /
    ((1 + q * (y⁻¹) ^ 2) ^ (2 * n + 1) * (1 + q * y⁻¹) ^ (n + 2))

private def deformCZero (q y : ℝ) : ℝ := (q - y ^ 2 / q) / (1 + q)

private def deformCTop (q y : ℝ) : ℝ := (q * (y⁻¹) ^ 2 - q⁻¹) / (1 + q)

private theorem deformH_eq_atZero (P : ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) (y : ℝ) :
    deformH P q n y = y ^ (1 + (n + 1 : ℕ) * deformE q) * deformAZero P q n y := by
  simp only [deformH, deformShape, deformAZero, div_eq_mul_inv]
  ring

private theorem deformH_eq_atTop (P : ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) {y : ℝ}
    (hq : 0 < q) (hy : 0 < y) :
    deformH P q n y = y ^ (-((n + 1 : ℕ) * (2 - deformE q) + 1)) * deformATop P q n y := by
  have h₁ : y ^ 2 + q = y ^ 2 * (1 + q * (y⁻¹) ^ 2) := by
    field_simp [hy.ne']
  have h₂ : y + q = y * (1 + q * y⁻¹) := by
    field_simp [hy.ne']
  have hden : (y ^ 2 + q) ^ (2 * n + 1) * (y + q) ^ (n + 2) =
      y ^ (2 * (2 * n + 1) + (n + 2)) *
        ((1 + q * (y⁻¹) ^ 2) ^ (2 * n + 1) * (1 + q * y⁻¹) ^ (n + 2)) := by
    rw [h₁, h₂, mul_pow, mul_pow, pow_add y (2 * (2 * n + 1)) (n + 2), pow_mul y 2 (2 * n + 1)]
    ring
  have hexp : (1 + (n + 1 : ℕ) * deformE q) + (3 * n : ℕ) -
      (2 * (2 * n + 1) + (n + 2) : ℕ) = -((n + 1 : ℕ) * (2 - deformE q) + 1) := by
    push_cast
    ring
  unfold deformH deformShape deformATop
  rw [hden, ← hexp, Real.rpow_sub hy,
    Real.rpow_add hy (1 + (n + 1 : ℕ) * deformE q) (3 * n : ℕ),
    Real.rpow_natCast, Real.rpow_natCast]
  have hA : 1 + q * (y⁻¹) ^ 2 ≠ 0 := by positivity
  have hB : 1 + q * y⁻¹ ≠ 0 := by positivity
  field_simp

private theorem deformX_eq_atZero (q : ℝ) {y : ℝ} (hy : 0 < y) :
    deformX q y = y ^ (-deformE q) * deformCZero q y := by
  rw [deformX, deformCZero, sub_eq_add_neg 2 (deformE q), Real.rpow_add hy, Real.rpow_two]
  simp only [div_eq_mul_inv]
  ring

private theorem deformX_eq_atTop (q : ℝ) {y : ℝ} (hy : 0 < y) :
    deformX q y = y ^ (2 - deformE q) * deformCTop q y := by
  have hexp : (2 - deformE q) + (-2 : ℝ) = -deformE q := by ring
  rw [deformX, deformCTop, ← hexp, Real.rpow_add hy, Real.rpow_neg hy.le, Real.rpow_two, inv_pow]
  simp only [div_eq_mul_inv]
  ring

private theorem deformW_eq_atZero (P : ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) {y : ℝ}
    (hy : 0 < y) :
    deformX q y ^ (n + 2) * deformH P q n y =
      y ^ (1 - deformE q) * (deformCZero q y ^ (n + 2) * deformAZero P q n y) := by
  have hexp : (-deformE q) * (n + 2 : ℕ) + (1 + (n + 1 : ℕ) * deformE q) =
      1 - deformE q := by
    push_cast
    ring
  rw [deformX_eq_atZero q hy, deformH_eq_atZero, mul_pow, ← Real.rpow_mul_natCast hy.le,
    ← hexp, Real.rpow_add hy (-deformE q * (n + 2 : ℕ)) (1 + (n + 1 : ℕ) * deformE q)]
  ring

private theorem deformW_eq_atTop (P : ℕ → Polynomial ℝ) (q : ℝ) (n : ℕ) {y : ℝ}
    (hq : 0 < q) (hy : 0 < y) :
    deformX q y ^ (n + 2) * deformH P q n y =
      y ^ (1 - deformE q) * (deformCTop q y ^ (n + 2) * deformATop P q n y) := by
  have hexp : (2 - deformE q) * (n + 2 : ℕ) + (-((n + 1 : ℕ) * (2 - deformE q) + 1)) =
      1 - deformE q := by
    push_cast
    ring
  rw [deformX_eq_atTop q hy, deformH_eq_atTop P q n hq hy, mul_pow, ← Real.rpow_mul_natCast hy.le,
    ← hexp, Real.rpow_add hy]
  ring

private theorem continuousAt_deformAZero (P : ℕ → Polynomial ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ContinuousAt (deformAZero P q n) 0 := by
  have hp : ContinuousAt (fun y : ℝ => (P n).eval y) 0 := ((P n).hasDerivAt 0).continuousAt
  unfold deformAZero
  exact (continuousAt_const.mul hp).div (by fun_prop) (by positivity)

private theorem tendsto_deformATop {P : ℕ → Polynomial ℝ} {n : ℕ}
    (hP : P n ≠ 0) (hdeg : (P n).natDegree = 3 * n) (q : ℝ) :
    Tendsto (deformATop P q n) atTop (𝓝 (deformK q ^ (n + 1) * (P n).leadingCoeff)) := by
  have hdeg' : (P n).degree = (X ^ (3 * n) : Polynomial ℝ).degree := by
    rw [degree_eq_natDegree hP, hdeg, degree_X_pow]
  have hp : Tendsto (fun y : ℝ => (P n).eval y / y ^ (3 * n)) atTop (𝓝 (P n).leadingCoeff) := by
    simpa using div_tendsto_atTop_leadingCoeff_div_of_degree_eq (P n) (X ^ (3 * n)) hdeg'
  have hinv : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₁ : Tendsto (fun y : ℝ => 1 + q * (y⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using ((hinv.pow 2).const_mul q).const_add 1
  have h₂ : Tendsto (fun y : ℝ => 1 + q * y⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul q).const_add 1
  have hden : Tendsto (fun y : ℝ => (1 + q * (y⁻¹) ^ 2) ^ (2 * n + 1) *
      (1 + q * y⁻¹) ^ (n + 2)) atTop (𝓝 1) := by
    simpa only [one_pow, mul_one] using (h₁.pow (2 * n + 1)).mul (h₂.pow (n + 2))
  unfold deformATop
  simpa only [div_one, Pi.div_def] using
    (hp.const_mul (deformK q ^ (n + 1))).div hden one_ne_zero

private theorem tendsto_rpow_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun y : ℝ => y ^ s) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).continuousWithinAt
    (s := Set.Ioi (0 : ℝ))
  simpa only [ContinuousWithinAt, Real.zero_rpow hs.ne'] using h

theorem tendsto_deformH_zero (P : ℕ → Polynomial ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    Tendsto (deformH P q n) (𝓝[>] 0) (𝓝 0) := by
  have he := deformE_pos hq
  have hs : 0 < 1 + (n + 1 : ℕ) * deformE q := by positivity
  have h := (tendsto_rpow_nhdsGT_zero hs).mul
    (continuousAt_deformAZero P hq n).continuousWithinAt
  simp only [zero_mul] at h
  exact h.congr' (Eventually.of_forall fun y => (deformH_eq_atZero P q n y).symm)

theorem tendsto_deformH_atTop {P : ℕ → Polynomial ℝ} {q : ℝ} (hq : 0 < q) {n : ℕ}
    (hP : P n ≠ 0) (hdeg : (P n).natDegree = 3 * n) :
    Tendsto (deformH P q n) atTop (𝓝 0) := by
  have he : 0 < 2 - deformE q := sub_pos.mpr (deformE_lt hq)
  have hs : 0 < (n + 1 : ℕ) * (2 - deformE q) + 1 := by positivity
  have h := (tendsto_rpow_neg_atTop hs).mul (tendsto_deformATop hP hdeg q)
  simp only [zero_mul] at h
  exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hy => (deformH_eq_atTop P q n hq hy).symm)

theorem tendsto_deformW_zero (P : ℕ → Polynomial ℝ) {q : ℝ} (hq : 1 < q) (n : ℕ) :
    Tendsto (fun y => deformX q y ^ (n + 2) * deformH P q n y) (𝓝[>] 0) (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < 1 - deformE q := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hc : ContinuousAt (deformCZero q) 0 := by unfold deformCZero; fun_prop
  have h := (tendsto_rpow_nhdsGT_zero hs).mul
    (((hc.pow (n + 2)).mul (continuousAt_deformAZero P hq0 n)).continuousWithinAt)
  simp only [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with y hy
  exact (deformW_eq_atZero P q n hy).symm

theorem tendsto_deformW_atTop {P : ℕ → Polynomial ℝ} {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (hP : P n ≠ 0) (hdeg : (P n).natDegree = 3 * n) :
    Tendsto (fun y => deformX q y ^ (n + 2) * deformH P q n y) atTop (𝓝 0) := by
  have hs : 0 < deformE q - 1 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ (by positivity)).2 (by linarith)
  have hinv : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hc : Tendsto (deformCTop q) atTop (𝓝 (-q⁻¹ / (1 + q))) := by
    unfold deformCTop
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_sub] using
      (((hinv.pow 2).const_mul q).sub_const q⁻¹).div_const (1 + q)
  have hr : Tendsto (fun y : ℝ => y ^ (1 - deformE q)) atTop (𝓝 0) := by
    rw [show 1 - deformE q = -(deformE q - 1) by ring]
    exact tendsto_rpow_neg_atTop hs
  have h := hr.mul ((hc.pow (n + 2)).mul (tendsto_deformATop hP hdeg q))
  simp only [zero_mul] at h
  exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hy => (deformW_eq_atTop P q n hq hy).symm)

end

end Prove2MeTypeB

namespace Prove2MeTypeB

open Polynomial

/-- The numerator polynomials in the pole-cancelled recurrence, indexed from `1`. -/
noncomputable def typeB_Q (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => C ((q - 1) / (2 * q)) * (X ^ 2 - C q) + C 2 * X
  | n + 2 =>
    let N : ℝ := (n + 1 : ℕ)
    let Q := typeB_Q q (n + 1)
    (C (4 * N + 2) * X ^ 2 - C (1 + N * (2 / (1 + q))) * (X ^ 2 + C q)) * Q -
      X * (X ^ 2 + C q) * Q.derivative

@[simp] theorem typeB_Q_one (q : ℝ) :
    typeB_Q q 1 = C ((q - 1) / (2 * q)) * (X ^ 2 - C q) + C 2 * X := rfl

theorem typeB_Q_succ (q : ℝ) (n : ℕ) (hn : 0 < n) :
    typeB_Q q (n + 1) =
      (C (4 * (n : ℝ) + 2) * X ^ 2 -
        C (1 + (n : ℝ) * (2 / (1 + q))) * (X ^ 2 + C q)) * typeB_Q q n -
      X * (X ^ 2 + C q) * (typeB_Q q n).derivative := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem coeff_X_mul_derivative (p : Polynomial ℝ) (j : ℕ) :
    (X * p.derivative).coeff j = (j : ℝ) * p.coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- Each coefficient contributes only to its own degree and two degrees higher. -/
theorem typeB_Q_coeff_succ (q : ℝ) (n j : ℕ) (hn : 0 < n) :
    (typeB_Q q (n + 1)).coeff j =
      -(q * (1 + (n : ℝ) * (2 / (1 + q)) + j)) * (typeB_Q q n).coeff j +
      if 2 ≤ j then
        (4 * (n : ℝ) + 1 - (n : ℝ) * (2 / (1 + q)) - ((j - 2 : ℕ) : ℝ)) *
          (typeB_Q q n).coeff (j - 2)
      else 0 := by
  rw [typeB_Q_succ q n hn]
  generalize typeB_Q q n = p
  have h :
      (C (4 * (n : ℝ) + 2) * X ^ 2 -
        C (1 + (n : ℝ) * (2 / (1 + q))) * (X ^ 2 + C q)) * p -
        X * (X ^ 2 + C q) * p.derivative =
      C (4 * (n : ℝ) + 1 - (n : ℝ) * (2 / (1 + q))) * (X ^ 2 * p) -
        C (q * (1 + (n : ℝ) * (2 / (1 + q)))) * p -
        (X ^ 2 * (X * p.derivative) + C q * (X * p.derivative)) := by
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
    ring
  rw [h]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul_derivative]
  split_ifs <;> ring

private theorem typeB_Q_coeff_zero_of_lt (q : ℝ) (n j : ℕ) (hj : 2 * n < j) :
    (typeB_Q q n).coeff j = 0 := by
  induction n generalizing j with
  | zero => simp [typeB_Q]
  | succ n ih =>
    cases n with
    | zero =>
      have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      have hj2 : j ≠ 2 := by omega
      simp [typeB_Q_one, mul_sub, ← map_mul, coeff_C, coeff_X, hj0, hj1.symm, hj2]
    | succ n =>
      rw [typeB_Q_coeff_succ q (n + 1) j (by omega), ih j (by omega),
        if_pos (show 2 ≤ j by omega), ih (j - 2) (by omega)]
      ring

theorem typeB_Q_natDegree_le (q : ℝ) (n : ℕ) : (typeB_Q q n).natDegree ≤ 2 * n :=
  natDegree_le_iff_coeff_eq_zero.mpr (typeB_Q_coeff_zero_of_lt q n)

/-- Within each parity the normalized coefficient is a fixed scalar times a positive number. -/
private theorem typeB_Q_coeff_parity (q : ℝ) (hq : 0 < q) (d w : ℕ) (hdw : d + w = 1)
    (a : ℝ) (hbase : ∀ k ≤ w, ∃ b : ℝ, 0 < b ∧
      (typeB_Q q 1).coeff (2 * k + d) = a * (-1) ^ (w - k) * b)
    (n k : ℕ) (hk : k ≤ n + w) : ∃ b : ℝ, 0 < b ∧
      (typeB_Q q (n + 1)).coeff (2 * k + d) = a * (-1) ^ (n + w - k) * b := by
  have he : 0 < (2 / (1 + q) : ℝ) := by positivity
  have he' : (2 / (1 + q) : ℝ) < 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 1 + q)).2
    linarith
  induction n generalizing k with
  | zero => simpa using hbase k (by omega)
  | succ n ih =>
    rw [typeB_Q_coeff_succ q (n + 1) _ (by omega)]
    let A (j : ℕ) : ℝ := q * (1 + ((n + 1 : ℕ) : ℝ) * (2 / (1 + q)) + j)
    let B (j : ℕ) : ℝ := 4 * ((n + 1 : ℕ) : ℝ) + 1 -
      ((n + 1 : ℕ) : ℝ) * (2 / (1 + q)) - j
    change ∃ b : ℝ, 0 < b ∧
      -A (2 * k + d) * (typeB_Q q (n + 1)).coeff (2 * k + d) +
        (if 2 ≤ 2 * k + d then B (2 * k + d - 2) *
          (typeB_Q q (n + 1)).coeff (2 * k + d - 2) else 0) =
        a * (-1) ^ (n + 1 + w - k) * b
    have hA (j : ℕ) : 0 < A j := by dsimp [A]; positivity
    have hB (j : ℕ) (hj : j ≤ 2 * (n + 1)) : 0 < B j := by
      have hj' : (j : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hj
      have hn' : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left he' hn'
      dsimp [B]
      linarith
    cases k with
    | zero =>
      obtain ⟨b, hb, hb_eq⟩ := ih 0 (by omega)
      refine ⟨A d * b, mul_pos (hA d) hb, ?_⟩
      simp only [Nat.mul_zero, zero_add] at hb_eq ⊢
      rw [if_neg (by omega), add_zero, hb_eq,
        show n + 1 + w - 0 = (n + w - 0) + 1 by omega, pow_succ]
      ring
    | succ k =>
      have hj : 2 * (k + 1) + d - 2 = 2 * k + d := by omega
      have hB' := hB (2 * k + d) (by omega)
      obtain ⟨b, hb, hb_eq⟩ := ih k (by omega)
      rw [if_pos (by omega), hj, hb_eq,
        show n + 1 + w - (k + 1) = n + w - k by omega]
      by_cases hk' : k + 1 ≤ n + w
      · obtain ⟨c, hc, hc_eq⟩ := ih (k + 1) hk'
        refine ⟨A (2 * (k + 1) + d) * c + B (2 * k + d) * b, by positivity, ?_⟩
        rw [hc_eq, show n + w - k = (n + w - (k + 1)) + 1 by omega, pow_succ]
        ring
      · have hz := typeB_Q_coeff_zero_of_lt q (n + 1) (2 * (k + 1) + d) (by omega)
        exact ⟨B (2 * k + d) * b, mul_pos hB' hb, by rw [hz]; ring⟩

private theorem sign_of_pos_multiple (a b : ℝ) (hb : 0 < b) (m : ℕ) :
    SignType.sign (a * (-1) ^ m * b) = SignType.sign a * (-1) ^ m := by
  rw [sign_mul, sign_mul, sign_pow, sign_neg (by norm_num : (-1 : ℝ) < 0), sign_pos hb,
    mul_one]

/-- The even coefficients alternate, with the leading sign given by `(q - 1) / (2 * q)`. -/
theorem typeB_Q_sign_coeff_even (q : ℝ) (hq : 0 < q) (n k : ℕ) (hn : 0 < n)
    (hk : k ≤ n) :
    SignType.sign ((typeB_Q q n).coeff (2 * k)) =
      SignType.sign ((q - 1) / (2 * q)) * (-1) ^ (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hbase (k : ℕ) (hk : k ≤ 1) : ∃ b : ℝ, 0 < b ∧
      (typeB_Q q 1).coeff (2 * k + 0) = (q - 1) / (2 * q) * (-1) ^ (1 - k) * b := by
    interval_cases k
    · refine ⟨q, hq, ?_⟩
      norm_num [typeB_Q_one, mul_sub, ← map_mul]
    · exact ⟨1, zero_lt_one, by norm_num [typeB_Q_one, mul_sub, ← map_mul]⟩
  obtain ⟨b, hb, h⟩ := typeB_Q_coeff_parity q hq 0 1 rfl _ hbase m k hk
  simp only [Nat.add_zero] at h
  rw [h, sign_of_pos_multiple _ _ hb]

/-- The odd coefficients alternate, with a positive highest odd coefficient. -/
theorem typeB_Q_sign_coeff_odd (q : ℝ) (hq : 0 < q) (n k : ℕ) (hk : k < n) :
    SignType.sign ((typeB_Q q n).coeff (2 * k + 1)) = (-1) ^ (n - 1 - k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hbase (k : ℕ) (hk : k ≤ 0) : ∃ b : ℝ, 0 < b ∧
      (typeB_Q q 1).coeff (2 * k + 1) = 1 * (-1) ^ (0 - k) * b := by
    obtain rfl : k = 0 := by omega
    exact ⟨2, by norm_num, by norm_num [typeB_Q_one, mul_sub, ← map_mul]⟩
  obtain ⟨b, hb, h⟩ := typeB_Q_coeff_parity q hq 1 0 rfl 1 hbase m k (by omega)
  rw [h, sign_of_pos_multiple _ _ hb, sign_one, one_mul]
  simp

@[simp] theorem typeB_Q_coeff_even_at_one (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (typeB_Q 1 n).coeff (2 * k) = 0 := by
  apply sign_eq_zero_iff.mp
  rw [typeB_Q_sign_coeff_even 1 zero_lt_one n k hn hk]
  simp

theorem typeB_Q_ne_zero (q : ℝ) (hq : 0 < q) (n : ℕ) (hn : 0 < n) :
    typeB_Q q n ≠ 0 := by
  have h := typeB_Q_sign_coeff_odd q hq n (n - 1) (by omega)
  intro hz
  simp [hz] at h

theorem typeB_Q_natDegree (q : ℝ) (hq : 0 < q) (n : ℕ) (hn : 0 < n) :
    (typeB_Q q n).natDegree = if q = 1 then 2 * n - 1 else 2 * n := by
  have hdegree := typeB_Q_natDegree_le q n
  split_ifs with hq1
  · subst q
    have hlt : (typeB_Q 1 n).natDegree < 2 * n := by
      apply lt_of_le_of_ne hdegree
      intro heq
      have hz := typeB_Q_coeff_even_at_one n n hn le_rfl
      rw [← heq, coeff_natDegree] at hz
      exact (leadingCoeff_ne_zero.mpr (typeB_Q_ne_zero 1 zero_lt_one n hn)) hz
    apply natDegree_eq_of_le_of_coeff_ne_zero (by omega)
    apply sign_ne_zero.mp
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega,
      typeB_Q_sign_coeff_odd 1 zero_lt_one n (n - 1) (by omega)]
    simp
  · apply natDegree_eq_of_le_of_coeff_ne_zero hdegree
    apply sign_ne_zero.mp
    have hη : (q - 1) / (2 * q) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hq1) (by positivity)
    simpa [typeB_Q_sign_coeff_even q hq n n hn le_rfl] using sign_ne_zero.mpr hη

private def signRuns (l : List SignType) : ℕ :=
  ((l.filter (· ≠ 0)).destutter (· ≠ ·)).length

/-- Between opposite nonzero signs, a single intervening sign adds no extra change. -/
private theorem signRuns_step (l : List SignType) (a b c : SignType)
    (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c) :
    signRuns (a :: b :: c :: l) = signRuns (c :: l) + 1 := by
  have hb : b = 0 ∨ b = a ∨ b = c := by
    revert ha hc hac
    cases a <;> cases b <;> cases c <;> decide
  rcases hb with h | h | h <;>
    simp [signRuns, h, ha, hc, hac, List.destutter_cons']

private def signsDown (s : ℕ → SignType) (d : ℕ) : List SignType :=
  (List.range (d + 1)).reverse.map s

private theorem signsDown_succ (s : ℕ → SignType) (d : ℕ) :
    signsDown s (d + 1) = s (d + 1) :: signsDown s d := by
  simp only [signsDown, List.range_succ (n := d + 1), List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons]

private theorem signRuns_signsDown (s : ℕ → SignType) (d m : ℕ)
    (hbase : signRuns (signsDown s d) = 1)
    (hnz : ∀ k ≤ m, s (d + 2 * k) ≠ 0)
    (hflip : ∀ k < m, s (d + 2 * (k + 1)) ≠ s (d + 2 * k)) :
    signRuns (signsDown s (d + 2 * m)) = m + 1 := by
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    have hd : d + 2 * (m + 1) = (d + 2 * m) + 1 + 1 := by omega
    have ha := hnz (m + 1) (by omega)
    have hac := hflip m (by omega)
    have hprev := ih (fun k hk => hnz k (by omega)) (fun k hk => hflip k (by omega))
    rw [hd] at ha hac ⊢
    obtain ⟨l, hl⟩ : ∃ l, signsDown s (d + 2 * m) = s (d + 2 * m) :: l := by
      generalize d + 2 * m = i
      cases i with
      | zero => exact ⟨[], rfl⟩
      | succ i => exact ⟨signsDown s i, signsDown_succ s i⟩
    rw [signsDown_succ, signsDown_succ, hl,
      signRuns_step _ _ _ _ ha (hnz m (by omega)) hac, ← hl, hprev]

private theorem alternating_sign_ne {a : SignType} (ha : a ≠ 0) (m k : ℕ) (hk : k < m) :
    a * (-1) ^ (m - (k + 1)) ≠ a * (-1) ^ (m - k) := by
  rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ, ← mul_assoc, mul_neg_one]
  intro h
  exact (mul_ne_zero ha (pow_ne_zero _ (by decide))) (SignType.self_eq_neg_iff.mp h)

/-- The pole-cancelled polynomial has `n` sign changes, or `n - 1` at `q = 1`. -/
theorem typeB_Q_signVariations (q : ℝ) (hq : 0 < q) (n : ℕ) (hn : 0 < n) :
    (typeB_Q q n).signVariations = if q = 1 then n - 1 else n := by
  let s (j : ℕ) : SignType := SignType.sign ((typeB_Q q n).coeff j)
  have hsigns : (typeB_Q q n).signVariations =
      signRuns (signsDown s (typeB_Q q n).natDegree) - 1 := by
    simp only [signVariations, signRuns, signsDown, coeffList,
      withBotSucc_degree_eq_natDegree_add_one (typeB_Q_ne_zero q hq n hn), List.map_map]
    rfl
  rw [hsigns, typeB_Q_natDegree q hq n hn]
  split_ifs with hq1
  · subst q
    have hs (k : ℕ) (hk : k ≤ n - 1) : s (1 + 2 * k) = (-1) ^ (n - 1 - k) := by
      rw [show 1 + 2 * k = 2 * k + 1 by omega]
      exact typeB_Q_sign_coeff_odd 1 hq n k (by omega)
    have hs0 : s 0 = 0 := by
      change SignType.sign ((typeB_Q 1 n).coeff (2 * 0)) = 0
      rw [typeB_Q_coeff_even_at_one n 0 hn (by omega), sign_zero]
    have hs1 : s 1 ≠ 0 := by simp [hs 0 (by omega)]
    have hbase : signRuns (signsDown s 1) = 1 := by
      change signRuns [s 1, s 0] = 1
      simp [signRuns, hs0, hs1]
    have hr := signRuns_signsDown s 1 (n - 1) hbase
      (fun k hk => by rw [hs k hk]; exact pow_ne_zero _ (by decide))
      (fun k hk => by
        rw [hs (k + 1) (by omega), hs k (by omega)]
        simpa only [one_mul] using alternating_sign_ne (a := 1) (by decide) (n - 1) k hk)
    rw [show 2 * n - 1 = 1 + 2 * (n - 1) by omega, hr]
    omega
  · let a : SignType := SignType.sign ((q - 1) / (2 * q))
    have ha : a ≠ 0 := sign_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hq1) (by positivity))
    have hs (k : ℕ) (hk : k ≤ n) : s (0 + 2 * k) = a * (-1) ^ (n - k) := by
      simpa only [Nat.zero_add] using typeB_Q_sign_coeff_even q hq n k hn hk
    have hs0 : s 0 ≠ 0 := by
      rw [show s 0 = s (0 + 2 * 0) by rfl, hs 0 (by omega)]
      exact mul_ne_zero ha (pow_ne_zero _ (by decide))
    have hbase : signRuns (signsDown s 0) = 1 := by
      change signRuns [s 0] = 1
      simp [signRuns, hs0]
    have hr := signRuns_signsDown s 0 n hbase
      (fun k hk => by rw [hs k hk]; exact mul_ne_zero ha (pow_ne_zero _ (by decide)))
      (fun k hk => by rw [hs (k + 1) (by omega), hs k (by omega)]; exact alternating_sign_ne ha n k hk)
    rw [Nat.zero_add] at hr
    rw [hr]
    omega

/-- Descartes' bound on the number of positive roots, counted with multiplicity. -/
theorem typeB_Q_positive_roots_le (q : ℝ) (hq : 0 < q) (n : ℕ) (hn : 0 < n) :
    (typeB_Q q n).roots.countP (0 < ·) ≤ if q = 1 then n - 1 else n := by
  rw [← typeB_Q_signVariations q hq n hn]
  exact roots_countP_pos_le_signVariations (typeB_Q q n)

end Prove2MeTypeB

namespace Prove2MeTypeB

open Polynomial Filter Set
open scoped Topology

noncomputable section

abbrev positiveRootSet (p : Polynomial ℝ) : Finset ℝ :=
  p.roots.toFinset.filter (fun r => 0 < r)

theorem mem_positiveRootSet {p : Polynomial ℝ} (hp : p ≠ 0) {r : ℝ} :
    r ∈ positiveRootSet p ↔ 0 < r ∧ p.IsRoot r := by
  classical
  simp [positiveRootSet, Polynomial.mem_roots hp, and_comm]

private theorem extra_copy_le {p : Polynomial ℝ} (hp : p ≠ 0) {T : Finset ℝ} {r : ℝ}
    (hT : T.val ≤ p.roots.filter (0 < ·)) (hr : 0 < r) (hR : p.IsRoot r)
    (hadd : r ∉ T ∨ p.derivative.IsRoot r) : r ::ₘ T.val ≤ p.roots.filter (0 < ·) := by
  classical
  rw [Multiset.le_iff_count] at hT ⊢
  intro x
  by_cases hx : x = r
  · subst x
    rw [Multiset.count_cons_self, Multiset.count_filter_of_pos hr, Polynomial.count_roots]
    rcases hadd with hn | hder
    · have hz : T.val.count r = 0 := Multiset.count_eq_zero.mpr hn
      rw [hz]
      exact Nat.one_le_iff_ne_zero.mpr ((Polynomial.rootMultiplicity_pos hp).2 hR).ne'
    · have hl : 1 < p.rootMultiplicity r := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨hR, hder⟩
      have ht : T.val.count r ≤ 1 := Multiset.nodup_iff_count_le_one.mp T.nodup r
      omega
  · rw [Multiset.count_cons_of_ne hx]
    exact hT x

private theorem typeB_Q_shift (q : ℝ) (n : ℕ) : typeB_Q q (n+1+1) =
    deformQStep q (1+(n+1 : ℕ)*deformE q) (2*n+3) (typeB_Q q (n+1)) := by
  rw [typeB_Q_succ q (n+1) (by omega), deformQStep]
  push_cast
  ring_nf

private theorem typeB_Q_seed (q : ℝ) : typeB_Q q 1 = deformGSeed q := rfl

variable {q : ℝ} {P : ℕ → Polynomial ℝ}

private theorem upper_count (hq : 0 < q) (hP0 : P 0 = 1)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (hPn : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree = 3*n) (n : ℕ) :
    (positiveRootSet (P n)).card ≤ n ∧
    (∀ r, 0 < r → (P n).IsRoot r → (P n).derivative.IsRoot r → (positiveRootSet (P n)).card < n) := by
  classical
  let Q := fun k : ℕ => typeB_Q q (k+1)
  have hQn : Q n ≠ 0 := typeB_Q_ne_zero q hq _ (by omega)
  have hGH := deformGH_identity (Q := Q) hq hP0 (typeB_Q_seed q) hP (typeB_Q_shift q)
  let S := positiveRootSet (P n)
  let S' := insert q S
  let l := decide (1 < q)
  let r := decide (q < 1)
  let M := (Q n).roots.filter (fun x => 0 < x)
  have hm : M.card ≤ n + (if q = 1 then 0 else 1) := by
    have hb := typeB_Q_positive_roots_le q hq (n+1) (by omega)
    rw [Multiset.countP_eq_card_filter] at hb
    by_cases h : q = 1 <;> simpa [Q, M, h] using hb
  have hpos (y : ℝ) (hy : y ∈ S') : 0 < y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hq
    · exact ((mem_positiveRootSet (hPn n)).mp hy).1
  have hzero (y : ℝ) (hy : y ∈ S') : deformX q y ^ (n+2) * deformH P q n y = 0 := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [(deformX_eq_zero_iff hq hq).2 rfl, zero_pow (by omega : n+2 ≠ 0), zero_mul]
    · obtain ⟨hy', hR⟩ := (mem_positiveRootSet (hPn n)).mp hy
      rw [(deformH_eq_zero_iff hq hy' n).2 hR, mul_zero]
  obtain ⟨c, hc⟩ := exists_compactified_rolle_gaps S' l r
    (fun y hy => hasDerivAt_deformW hq hy n hP (hGH n y hy)) hpos hzero
    (fun hl => tendsto_deformW_zero P (of_decide_eq_true hl) n)
    (fun hr => tendsto_deformW_atTop hq (of_decide_eq_true hr) (hPn n) (hdeg n))
  let T' := Finset.univ.map c.toEmbedding
  let T := if q ∈ S then insert q T' else T'
  have hc_pos (i : Fin _) : 0 < c i := (hc i).1
  have hc_notmem (i : Fin _) : c i ∉ S' := (hc i).2.1
  have hqT' : q ∉ T' := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact hc_notmem i (hi.symm ▸ Finset.mem_insert_self _ _)
  have hT' (y : ℝ) (hy : y ∈ T') : y ∈ M := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    have hy := hc_pos i
    have hyq : c i ≠ q := fun h => hc_notmem i (h.symm ▸ Finset.mem_insert_self _ _)
    have hz := (hc i).2.2.1
    have hmul := mul_ne_zero (deformSlope_ne_zero hq hy)
      (pow_ne_zero (n+1) (fun h => hyq ((deformX_eq_zero_iff hq hy).1 h)))
    exact Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hQn).2
      ((deformG_eq_zero_iff hq hy n).1 ((mul_eq_zero.mp hz).resolve_left hmul)), hy⟩
  have hTmem (y : ℝ) (hy : y ∈ T) : y ∈ M := by
    by_cases hs : q ∈ S
    · have hy' : y ∈ insert q T' := by simpa only [T, if_pos hs] using hy
      rcases Finset.mem_insert.mp hy' with rfl | hy'
      · have hr := ((mem_positiveRootSet (hPn n)).mp hs).2
        have hz : deformG Q y n y = 0 := by
          rw [hGH n y hq, (deformH_eq_zero_iff hq hq n).2 hr, (deformX_eq_zero_iff hq hq).2 rfl]
          simp
        exact Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hQn).2
          ((deformG_eq_zero_iff hq hq n).1 hz), hq⟩
      · exact hT' y hy'
    · exact hT' y (by simpa only [T, if_neg hs] using hy)
  have hT : T.val ≤ M := Finset.val_le_iff_val_subset.mpr fun y hy => hTmem y (Finset.mem_def.mpr hy)
  have hcard : T.card = S.card + (if q = 1 then 0 else 1) := by
    have hT'card : T'.card = S'.card + (if l then 1 else 0) + (if r then 1 else 0) - 1 := by
      simp [T']
    have hsum : (if l then 1 else 0 : ℕ) + (if r then 1 else 0) = if q = 1 then 0 else 1 := by
      rcases lt_trichotomy q 1 with h | rfl | h
      · simp [l, r, h, h.not_gt, h.ne]
      · simp [l, r]
      · simp [l, r, h, h.not_gt, h.ne']
    have hs' : 0 < S'.card := Finset.card_pos.mpr ⟨q, Finset.mem_insert_self _ _⟩
    by_cases hs : q ∈ S
    · simp only [T, if_pos hs, Finset.card_insert_of_notMem hqT', hT'card,
        S', Finset.insert_eq_of_mem hs] at *
      omega
    · simp only [T, if_neg hs, hT'card, S', Finset.card_insert_of_notMem hs] at *
      omega
  constructor
  · have hle := Multiset.card_le_card hT
    change T.card ≤ M.card at hle
    change S.card ≤ n
    omega
  · intro y hy hyroot hyderiv
    have hroot := deformG_root_at_multiple_P hq hy n hP hGH hyroot hyderiv
    have hyS : y ∈ S := (mem_positiveRootSet (hPn n)).mpr ⟨hy, hyroot⟩
    have hadd : y ∉ T ∨ (Q n).derivative.IsRoot y := by
      by_cases hyq : y = q
      · exact Or.inr (hroot.2 hyq)
      · apply Or.inl
        intro ht
        have ht' : y ∈ T' := by
          by_cases hs : q ∈ S
          · exact (Finset.mem_insert.mp (by simpa only [T, if_pos hs] using ht)).resolve_left hyq
          · simpa only [T, if_neg hs] using ht
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ht'
        exact hc_notmem i (hi.symm ▸ Finset.mem_insert_of_mem hyS)
    have hle := Multiset.card_le_card (extra_copy_le hQn hT hy hroot.1 hadd)
    rw [Multiset.card_cons] at hle
    change T.card + 1 ≤ M.card at hle
    change S.card < n
    omega

private theorem lower_count (hq : 0 < q)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (hPn : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree = 3*n) :
    ∀ n, n ≤ (positiveRootSet (P n)).card := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    let S := positiveRootSet (P n)
    have hpos (y : ℝ) (hy : y ∈ S) := ((mem_positiveRootSet (hPn n)).mp hy).1
    have hroot (y : ℝ) (hy : y ∈ S) : deformH P q n y = 0 :=
      (deformH_eq_zero_iff hq (hpos y hy) n).2 ((mem_positiveRootSet (hPn n)).mp hy).2
    obtain ⟨c, hc⟩ := exists_compactified_rolle_gaps S true true
      (fun y hy => hasDerivAt_deformH hq hy hP n) hpos hroot
      (fun _ => tendsto_deformH_zero P hq n) (fun _ => tendsto_deformH_atTop hq (hPn n) (hdeg n))
    have hs : Finset.univ.map c.toEmbedding ⊆ positiveRootSet (P (n+1)) := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨hi, _, hz, _⟩ := hc i
      exact (mem_positiveRootSet (hPn (n+1))).2 ⟨hi, (deformH_eq_zero_iff hq hi (n+1)).1
        ((mul_eq_zero.mp hz).resolve_left (deformSlope_ne_zero hq hi))⟩
    have hl := Finset.card_le_card hs
    simp [S] at hl
    omega

theorem deform_positiveRootSet_card_and_simple (hq : 0 < q) (hP0 : P 0 = 1)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (hPn : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree = 3*n) (n : ℕ) :
    (positiveRootSet (P n)).card = n ∧
    ∀ y, 0 < y → (P n).IsRoot y → ¬(P n).derivative.IsRoot y := by
  have hl := lower_count hq hP hPn hdeg n
  obtain ⟨hu, hr⟩ := upper_count hq hP0 hP hPn hdeg n
  exact ⟨le_antisymm hu hl, fun y hy hyR hyD => Nat.not_lt_of_ge hl (hr y hy hyR hyD)⟩

end

end Prove2MeTypeB

namespace Prove2MeTypeB

open Filter Polynomial Set
open scoped BigOperators Topology

/-- An increasing enumeration of all positive roots, each of which is simple. -/
structure OrderedPositiveRoots {m : ℕ} (p : Polynomial ℝ) (r : Fin m → ℝ) : Prop where
  strictMono : StrictMono r
  positive : ∀ i, 0 < r i
  isRoot : ∀ i, p.eval (r i) = 0
  simple : ∀ i, p.derivative.eval (r i) ≠ 0
  complete : ∀ y, 0 < y → p.eval y = 0 → ∃ i, r i = y

/-- Exact cardinality and simplicity give an ordered enumeration. -/
theorem exists_orderedPositiveRoots {m : ℕ} {p : Polynomial ℝ}
    (hcard : {y : ℝ | 0 < y ∧ p.eval y = 0}.ncard = m)
    (hsimple : ∀ y, 0 < y → p.eval y = 0 → p.derivative.eval y ≠ 0) :
    ∃ r : Fin m → ℝ, OrderedPositiveRoots p r := by
  classical
  have hp : p ≠ 0 := by
    rintro rfl
    exact hsimple 1 one_pos (by simp) (by simp)
  let s : Set ℝ := {y | 0 < y ∧ p.eval y = 0}
  have hs : s.Finite := (finite_setOfPred_isRoot hp).subset (fun _ hy => hy.2)
  have hfin : hs.toFinset.card = m := (Set.ncard_eq_toFinset_card s hs).symm.trans hcard
  let r : Fin m → ℝ := hs.toFinset.orderEmbOfFin hfin
  have hrange : Set.range r = s := by
    change Set.range (⇑(hs.toFinset.orderEmbOfFin hfin)) = s
    rw [Finset.range_orderEmbOfFin]
    exact hs.coe_toFinset
  have hr (i : Fin m) : r i ∈ s := hrange ▸ Set.mem_range_self i
  refine ⟨r, (hs.toFinset.orderEmbOfFin hfin).strictMono, fun i => (hr i).1,
    fun i => (hr i).2, fun i => hsimple _ (hr i).1 (hr i).2, ?_⟩
  intro y hy hyroot
  have hymem : y ∈ s := ⟨hy, hyroot⟩
  rwa [← hrange] at hymem

/-- Choose the ordered positive roots at each positive rank and parameter. -/
theorem exists_orderedPositiveRootFamily (P : ℕ → ℝ → Polynomial ℝ)
    (hcard : ∀ n : ℕ, 1 ≤ n → ∀ q > 0, {y : ℝ | 0 < y ∧ (P n q).eval y = 0}.ncard = n - 1)
    (hsimple : ∀ n : ℕ, 1 ≤ n → ∀ q > 0, ∀ y, 0 < y → (P n q).eval y = 0 →
      (P n q).derivative.eval y ≠ 0) :
    ∃ r : (n : ℕ) → ℝ → Fin (n - 1) → ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ q > 0, OrderedPositiveRoots (P n q) (r n q) := by
  have hex (n : ℕ) (q : ℝ) :
      ∃ r : Fin (n - 1) → ℝ, 1 ≤ n → 0 < q → OrderedPositiveRoots (P n q) r := by
    by_cases h : 1 ≤ n ∧ 0 < q
    · obtain ⟨r, hr⟩ := exists_orderedPositiveRoots (hcard n h.1 q h.2) (hsimple n h.1 q h.2)
      exact ⟨r, fun _ _ => hr⟩
    · exact ⟨fun _ => 0, fun hn hq => (h ⟨hn, hq⟩).elim⟩
  choose r hr using hex
  exact ⟨r, fun n hn q hq => hr n q hn hq⟩

private theorem eventually_eval_mul_neg {p : Polynomial ℝ} {r : ℝ}
    (hr : p.eval r = 0) (hs : p.derivative.eval r ≠ 0) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), p.eval (r - d) * p.eval (r + d) < 0 := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show p.IsRoot r from hr)
  have hQ0 : Q.eval r ≠ 0 := by
    simpa [hQ, derivative_mul] using hs
  have hcont : ContinuousAt (fun d : ℝ => Q.eval (r - d) * Q.eval (r + d)) 0 :=
    (Q.continuous.continuousAt.comp (continuousAt_const.sub continuousAt_id)).mul
      (Q.continuous.continuousAt.comp (continuousAt_const.add continuousAt_id))
  have hpos : 0 < Q.eval (r - 0) * Q.eval (r + 0) := by
    simpa using mul_self_pos.mpr hQ0
  filter_upwards [(continuousAt_const.eventually_lt hcont hpos).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with d hd hδ
  have hd0 : 0 < d := hδ
  have hneg : 0 < d * d := mul_pos hd0 hd0
  rw [hQ, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C]
  calc
    (r - d - r) * Q.eval (r - d) * ((r + d - r) * Q.eval (r + d)) =
        -(d * d) * (Q.eval (r - d) * Q.eval (r + d)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hneg) hd

private theorem exists_root_Ioo {p : Polynomial ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : p.eval a * p.eval b < 0) : ∃ y ∈ Ioo a b, p.eval y = 0 := by
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' hab p.continuousOn
      (show (0 : ℝ) ∈ Ioo (p.eval b) (p.eval a) from ⟨hb, ha⟩)
  · exact intermediate_value_Ioo hab p.continuousOn
      (show (0 : ℝ) ∈ Ioo (p.eval a) (p.eval b) from ⟨ha, hb⟩)

/-- Simplicity gives opposite signs around every root. The roots obtained by IVT
for nearby parameters have the original ranks because their intervals are ordered. -/
theorem continuousOn_orderedPositiveRoots {m : ℕ} {P : ℝ → Polynomial ℝ}
    {r : ℝ → Fin m → ℝ}
    (hcont : ∀ y, ContinuousOn (fun q => (P q).eval y) (Ioi 0))
    (hr : ∀ q, 0 < q → OrderedPositiveRoots (P q) (r q)) (i : Fin m) :
    ContinuousOn (fun q => r q i) (Ioi 0) := by
  intro q₀ hq₀
  have h₀ := hr q₀ hq₀
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hsign : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j,
      (P q₀).eval (r q₀ j - d) * (P q₀).eval (r q₀ j + d) < 0 :=
    eventually_all.mpr (fun j => eventually_eval_mul_neg (h₀.isRoot j) (h₀.simple j))
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < ε :=
    (gt_mem_nhds hε).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j, d < r q₀ j :=
    eventually_all.mpr (fun j => (gt_mem_nhds (h₀.positive j)).filter_mono nhdsWithin_le_nhds)
  have hgap : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j k : Fin m,
      j < k → r q₀ j + d < r q₀ k - d := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hjk : j < k
    · have hg : r q₀ j + (0 : ℝ) < r q₀ k - 0 := by simpa using h₀.strictMono hjk
      have he := (continuousAt_const.add continuousAt_id).eventually_lt
        (continuousAt_const.sub continuousAt_id) hg
      exact (he.filter_mono nhdsWithin_le_nhds).mono (fun _ hd _ => hd)
    · exact Eventually.of_forall (fun _ hjk' => (hjk hjk').elim)
  obtain ⟨d, hd, hdε, hdpos, hdgap, hdsign⟩ :=
    (eventually_mem_nhdsWithin.and (hsmall.and (hpos.and (hgap.and hsign)))).exists
  have hd₀ : 0 < d := hd
  let a := fun j : Fin m => r q₀ j - d
  let b := fun j : Fin m => r q₀ j + d
  have hab (j) : a j ≤ b j := by dsimp [a, b]; linarith
  have ha (j) : 0 < a j := sub_pos.mpr (hdpos j)
  have hnear : ∀ᶠ q in 𝓝[Ioi 0] q₀, ∀ j,
      (P q).eval (a j) * (P q).eval (b j) < 0 := by
    refine eventually_all.mpr fun j => ?_
    exact ((hcont (a j) q₀ hq₀).mul (hcont (b j) q₀ hq₀)).eventually_lt
      continuousWithinAt_const (hdsign j)
  filter_upwards [hnear, eventually_mem_nhdsWithin] with q hqsign hq
  have he (j : Fin m) : ∃ k : Fin m, r q k ∈ Ioo (a j) (b j) := by
    obtain ⟨y, hy, hyroot⟩ := exists_root_Ioo (hab j) (hqsign j)
    obtain ⟨k, rfl⟩ := (hr q hq).complete y ((ha j).trans hy.1) hyroot
    exact ⟨k, hy⟩
  choose k hk using he
  have hkmono : StrictMono k := by
    intro j l hjl
    apply (hr q hq).strictMono.lt_iff_lt.mp
    exact (hk j).2.trans ((hdgap j l hjl).trans (hk l).1)
  -- An increasing self-map of a finite chain fixes every index.
  have hi := hk i
  rw [hkmono.apply_eq (x := i)] at hi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by have := hi.1; dsimp [a] at this; linarith,
    by have := hi.2; dsimp [b] at this; linarith⟩

private theorem exists_crossing_between {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hlo : f a < 1) (hhi : 1 < f b) : ∃ q ∈ Ioo a b, f q = 1 :=
  intermediate_value_Ioo hab.le (hf.mono fun _ hq => ha.trans_le hq.1)
    (show (1 : ℝ) ∈ Ioo (f a) (f b) from ⟨hlo, hhi⟩)

/-- Section 4 of the deformation argument. The evaluation at each fixed `y`
only needs to be continuous in the positive parameter `q`. -/
theorem negative_simple_roots_of_crossing
    (P : ℕ → ℝ → Polynomial ℝ) (r : (n : ℕ) → ℝ → Fin (n - 1) → ℝ)
    (hcont : ∀ n : ℕ, 1 ≤ n → ∀ y, ContinuousOn (fun q => (P n q).eval y) (Ioi 0))
    (hroots : ∀ n : ℕ, 1 ≤ n → ∀ q, 0 < q → OrderedPositiveRoots (P n q) (r n q))
    (hinterlace : ∀ (n : ℕ) (hn : 1 ≤ n) (q : ℝ), 0 < q → ∀ i : Fin (n - 1),
      r (n + 1) q ⟨i.val, by omega⟩ < r n q i ∧
        r n q i < r (n + 1) q ⟨i.val + 1, by omega⟩)
    (hsmall : ∀ n : ℕ, 1 ≤ n → ∃ a > 0, ∀ q ∈ Ioo 0 a, ∀ i, r n q i < 1)
    (hlarge : ∀ n : ℕ, 1 ≤ n → ∃ b, ∀ q > b, ∀ i, 1 < r n q i)
    (hslice : ∀ n : ℕ, 1 ≤ n → ∀ q > 0,
      (typeB n).eval (-q) = (P n q).eval 1 / (1 + q) ^ (n - 1))
    (hdegree : ∀ n : ℕ, 1 ≤ n → (typeB n).natDegree ≤ n - 1) :
    ∃ roots : (n : ℕ) → Fin (n - 1) → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        StrictMono (roots n) ∧ (∀ i, roots n i < 0) ∧ (typeB n).leadingCoeff ≠ 0 ∧
        typeB n = C (typeB n).leadingCoeff * ∏ i, (X - C (roots n i))) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)),
        roots (n + 1) ⟨i.val, by omega⟩ < roots n i ∧
          roots n i < roots (n + 1) ⟨i.val + 1, by omega⟩) := by
  classical
  have hbranch (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) :
      ContinuousOn (fun q => r n q i) (Ioi 0) :=
    continuousOn_orderedPositiveRoots (hcont n hn) (hroots n hn) i
  have hleft (n : ℕ) (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) :
      ∃ a, 0 < a ∧ a < q ∧ ∀ i, r n a i < 1 := by
    obtain ⟨A, hA, hsmall'⟩ := hsmall n hn
    obtain ⟨a, ha₀, ha⟩ := exists_between (lt_min hA hq)
    exact ⟨a, ha₀, ha.trans_le (min_le_right _ _),
      hsmall' a ⟨ha₀, ha.trans_le (min_le_left _ _)⟩⟩
  have hright (n : ℕ) (hn : 1 ≤ n) (q : ℝ) :
      ∃ b, q < b ∧ ∀ i, 1 < r n b i := by
    obtain ⟨B, hlarge'⟩ := hlarge n hn
    obtain ⟨b, hb⟩ := exists_gt (max q B)
    exact ⟨b, (le_max_left _ _).trans_lt hb, hlarge' b ((le_max_right _ _).trans_lt hb)⟩
  have hex (n : ℕ) (i : Fin (n - 1)) : ∃ q, 0 < q ∧ r n q i = 1 := by
    have hn : 1 ≤ n := by have := i.isLt; omega
    obtain ⟨a, ha₀, ha, hlo⟩ := hleft n hn (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨b, hb, hhi⟩ := hright n hn 1
    obtain ⟨q, hq, hcross⟩ := exists_crossing_between (hbranch n hn i) ha₀
      (ha.trans hb) (hlo i) (hhi i)
    exact ⟨q, ha₀.trans hq.1, hcross⟩
  choose c hc using hex
  have hzero (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) {q : ℝ}
      (hq : 0 < q) (hqi : r n q i = 1) : (typeB n).eval (-q) = 0 := by
    have h := (hroots n hn q hq).isRoot i
    rw [hqi] at h
    rw [hslice n hn q hq, h, zero_div]
  have hB (n : ℕ) (hn : 1 ≤ n) : typeB n ≠ 0 := by
    obtain ⟨a, ha₀, _, hlo⟩ := hleft n hn (show (0 : ℝ) < 1 by norm_num)
    intro hBzero
    have hs := hslice n hn a ha₀
    rw [hBzero, eval_zero] at hs
    have hdenom : (1 + a) ^ (n - 1) ≠ 0 := by positivity
    have heval : (P n a).eval 1 = 0 := by
      rwa [eq_comm, div_eq_zero_iff, or_iff_left hdenom] at hs
    obtain ⟨i, hi⟩ := (hroots n hn a ha₀).complete 1 one_pos heval
    exact (ne_of_lt (hlo i)) hi
  have hc_inj (n : ℕ) (hn : 1 ≤ n) : Function.Injective (c n) := by
    intro i j hij
    have hci := (hc n i).2
    rw [hij] at hci
    exact (hroots n hn _ (hc n j).1).strictMono.injective (hci.trans (hc n j).2.symm)
  -- The chosen crossings exhaust the degree bound with distinct roots.
  have hfactor (n : ℕ) (hn : 1 ≤ n) :
      typeB n = C (typeB n).leadingCoeff * ∏ i, (X - C (-(c n i))) := by
    let e : Fin (n - 1) ↪ ℝ := ⟨fun i => -(c n i), neg_injective.comp (hc_inj n hn)⟩
    let s := Finset.univ.map e
    have hs : s.card = n - 1 := by simp [s]
    have hz : (typeB n).roots = s.val := by
      apply roots_eq_of_natDegree_le_card_of_ne_zero _ (hs ▸ hdegree n hn) (hB n hn)
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
      exact hzero n hn i (hc n i).1 (hc n i).2
    have hcount : (typeB n).roots.card = (typeB n).natDegree := by
      apply le_antisymm (card_roots' _)
      simpa only [hz, Finset.card_val, hs] using hdegree n hn
    calc
      typeB n = C (typeB n).leadingCoeff * ((typeB n).roots.map fun x => X - C x).prod :=
        (C_leadingCoeff_mul_prod_multiset_X_sub_C hcount).symm
      _ = C (typeB n).leadingCoeff * ∏ i, (X - C (-(c n i))) := by
        rw [hz, Finset.prod_map_val, Finset.prod_map]
        rfl
  have hunique (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) {q : ℝ}
      (hq : 0 < q) (hi : r n q i = 1) : q = c n i := by
    have he := hzero n hn i hq hi
    rw [hfactor n hn, eval_mul, eval_C, eval_prod, mul_eq_zero] at he
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp
      (he.resolve_left (leadingCoeff_ne_zero.mpr (hB n hn)))
    have hqj : q = c n j := by
      simp only [eval_sub, eval_X, eval_C] at hj
      linarith
    subst q
    have hij := (hroots n hn _ (hc n j).1).strictMono.injective (hi.trans (hc n j).2.symm)
    rw [hij]
  have crossing_lt (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) {q : ℝ}
      (hq : 0 < q) (hi : 1 < r n q i) : c n i < q := by
    obtain ⟨a, ha₀, ha, hlo⟩ := hleft n hn hq
    obtain ⟨u, hu, hcross⟩ := exists_crossing_between (hbranch n hn i) ha₀ ha (hlo i) hi
    rw [← hunique n hn i (ha₀.trans hu.1) hcross]
    exact hu.2
  have lt_crossing (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) {q : ℝ}
      (hq : 0 < q) (hi : r n q i < 1) : q < c n i := by
    obtain ⟨b, hb, hhi⟩ := hright n hn q
    obtain ⟨u, hu, hcross⟩ := exists_crossing_between (hbranch n hn i) hq hb hi (hhi i)
    rw [← hunique n hn i (hq.trans hu.1) hcross]
    exact hu.1
  refine ⟨fun n i => -(c n i), ?_, ?_⟩
  · intro n hn
    refine ⟨?_, fun i => neg_lt_zero.mpr (hc n i).1,
      leadingCoeff_ne_zero.mpr (hB n hn), hfactor n hn⟩
    intro i j hij
    have h := (hroots n hn _ (hc n i).1).strictMono hij
    rw [(hc n i).2] at h
    exact neg_lt_neg (crossing_lt n hn j (hc n i).1 h)
  · intro n hn i
    obtain ⟨hlo, hhi⟩ := hinterlace n hn (c n i) (hc n i).1 i
    rw [(hc n i).2] at hlo hhi
    exact ⟨neg_lt_neg (lt_crossing (n + 1) (by omega) _ (hc n i).1 hlo),
      neg_lt_neg (crossing_lt (n + 1) (by omega) _ (hc n i).1 hhi)⟩

end Prove2MeTypeB

namespace Prove2MeTypeB

open Filter Polynomial Set
open scoped Topology

/-- Section 1's deformation numerators, indexed so that `0` corresponds to `P₁`. -/
noncomputable def typeB_P (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => deformStep q (1 + (n + 1 : ℕ) * deformE q) (2 * n + 1) (n + 2) (typeB_P q n)

@[simp] theorem typeB_P_zero (q : ℝ) : typeB_P q 0 = 1 := rfl

theorem typeB_P_succ (q : ℝ) (n : ℕ) :
    typeB_P q (n + 1) =
      deformStep q (1 + (n + 1 : ℕ) * deformE q) (2 * n + 1) (n + 2) (typeB_P q n) := rfl

private theorem coeff_euler (p : Polynomial ℝ) (j : ℕ) :
    (X * p.derivative).coeff j = (j : ℝ) * p.coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- The step in terms of its two denominator factors. With `r = q⁻¹` and both
factors divided by `q`, this is the original step divided by `q²`. -/
private noncomputable def typeBStep (t : ℝ) (m k : ℕ) (r : ℝ)
    (A B p : Polynomial ℝ) : Polynomial ℝ :=
  (C (2 * (m : ℝ) * r) * (X ^ 2 * B) + C ((k : ℝ) * r) * (X * A) -
    C t * (A * B)) * p - (A * B) * (X * p.derivative)

private theorem deformStep_eq_typeBStep (q t : ℝ) (m k : ℕ) (p : Polynomial ℝ) :
    deformStep q t m k p = typeBStep t m k 1 (X ^ 2 + C q) (X + C q) p := by
  simp only [deformStep, typeBStep, mul_one]
  ring

private theorem deformStep_degree (q t : ℝ) (m k d : ℕ) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ d) :
    (deformStep q t m k p).natDegree ≤ 3 + d ∧
      (deformStep q t m k p).coeff (3 + d) = (2 * (m : ℝ) + k - t - d) * p.coeff d := by
  rw [deformStep_eq_typeBStep, typeBStep, mul_one, mul_one]
  let A : Polynomial ℝ := X ^ 2 + C q
  let B : Polynomial ℝ := X + C q
  let L := C (2 * (m : ℝ)) * (X ^ 2 * B) + C (k : ℝ) * (X * A) - C t * (A * B)
  change (L * p - (A * B) * (X * p.derivative)).natDegree ≤ 3 + d ∧
    (L * p - (A * B) * (X * p.derivative)).coeff (3 + d) = _
  have hA : IsMonicOfDegree A 2 :=
    (isMonicOfDegree_X_pow ℝ 2).add_right (by simp)
  have hB : IsMonicOfDegree B 1 := isMonicOfDegree_X_add_one q
  have h₁ : IsMonicOfDegree (X ^ 2 * B) 3 := (isMonicOfDegree_X_pow ℝ 2).mul hB
  have h₂ : IsMonicOfDegree (X * A) 3 := (isMonicOfDegree_X ℝ).mul hA
  have h₃ : IsMonicOfDegree (A * B) 3 := hA.mul hB
  have hL : L.natDegree ≤ 3 := by
    simpa only [max_self] using natDegree_sub_le_of_le
      (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h₁.natDegree_eq.le)
        ((natDegree_C_mul_le _ _).trans h₂.natDegree_eq.le))
      ((natDegree_C_mul_le _ _).trans h₃.natDegree_eq.le)
  have hEuler : (X * p.derivative).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_euler, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj), mul_zero]
  refine ⟨?_, ?_⟩
  · simpa only [max_self] using natDegree_sub_le_of_le (natDegree_mul_le_of_le hL hp)
      (natDegree_mul_le_of_le h₃.natDegree_eq.le hEuler)
  · rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le hL hp,
      coeff_mul_add_eq_of_natDegree_le h₃.natDegree_eq.le hEuler, coeff_euler]
    simp only [L, coeff_sub, coeff_add, coeff_C_mul,
      ((isMonicOfDegree_iff _ _).mp h₁).2, ((isMonicOfDegree_iff _ _).mp h₂).2,
      ((isMonicOfDegree_iff _ _).mp h₃).2, mul_one, one_mul]
    ring

private theorem typeB_P_degree_and_leading (q : ℝ) (n : ℕ) :
    (typeB_P q n).natDegree ≤ 3 * n ∧ (0 ≤ q → 0 < (typeB_P q n).coeff (3 * n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [typeB_P_succ, show 3 * (n + 1) = 3 + 3 * n by omega]
    obtain ⟨hdeg, hcoeff⟩ := deformStep_degree q (1 + (n + 1 : ℕ) * deformE q)
      (2 * n + 1) (n + 2) (3 * n) ih.1
    refine ⟨hdeg, fun hq => ?_⟩
    rw [hcoeff]
    have he : deformE q ≤ 2 := by
      unfold deformE
      apply (div_le_iff₀ (by positivity)).2
      linarith
    have hfactor :
        2 * ((2 * n + 1 : ℕ) : ℝ) + (n + 2 : ℕ) -
            (1 + (n + 1 : ℕ) * deformE q) - (3 * n : ℕ) =
          1 + (n + 1 : ℕ) * (2 - deformE q) := by push_cast; ring
    rw [hfactor]
    exact mul_pos (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he))) (ih.2 hq)

theorem typeB_P_natDegree_le (q : ℝ) (n : ℕ) : (typeB_P q n).natDegree ≤ 3 * n :=
  (typeB_P_degree_and_leading q n).1

theorem typeB_P_natDegree {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    (typeB_P q n).natDegree = 3 * n :=
  natDegree_eq_of_le_of_coeff_ne_zero (typeB_P_natDegree_le q n)
    ((typeB_P_degree_and_leading q n).2 hq).ne'

private theorem euler_X_pow (d : ℕ) :
    (X : Polynomial ℝ) * derivative (X ^ d) = C (d : ℝ) * X ^ d := by
  cases d with
  | zero => simp
  | succ d => rw [derivative_X_pow_succ, pow_succ]; push_cast; ring

@[simp] theorem typeB_P_at_zero (n : ℕ) : typeB_P 0 n = X ^ (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [typeB_P_succ, deformStep_eq_typeBStep, ih, typeBStep, euler_X_pow]
    simp only [deformE, add_zero, div_one, map_zero, mul_one]
    rw [show 3 * (n + 1) = 3 + 3 * n by omega, pow_add]
    calc
      _ = C (2 * ((2 * n + 1 : ℕ) : ℝ) + (n + 2 : ℕ) -
          (1 + (n + 1 : ℕ) * 2) - (3 * n : ℕ)) * X ^ 3 * X ^ (3 * n) := by
        simp only [map_add, map_mul, map_sub]
        ring
      _ = _ := by
        rw [show (2 * ((2 * n + 1 : ℕ) : ℝ) + (n + 2 : ℕ) -
          (1 + (n + 1 : ℕ) * 2) - (3 * n : ℕ)) = 1 by push_cast; ring, map_one, one_mul]

/-- Coefficientwise limits commute with the polynomial operations in the recurrence. -/
private def CoeffTendsto (P : ℝ → Polynomial ℝ) (l : Filter ℝ) (p : Polynomial ℝ) : Prop :=
  ∀ j, Tendsto (fun q => (P q).coeff j) l (𝓝 (p.coeff j))

namespace CoeffTendsto

variable {l : Filter ℝ} {P Q : ℝ → Polynomial ℝ} {p u : Polynomial ℝ}

private theorem const (p : Polynomial ℝ) : CoeffTendsto (fun _ => p) l p :=
  fun _ => tendsto_const_nhds

private theorem C {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f l (𝓝 a)) :
    CoeffTendsto (fun q => Polynomial.C (f q)) l (Polynomial.C a) := by
  intro j
  by_cases hj : j = 0 <;> simp [coeff_C, hj, h, tendsto_const_nhds]

private theorem add (hP : CoeffTendsto P l p) (hQ : CoeffTendsto Q l u) :
    CoeffTendsto (fun q => P q + Q q) l (p + u) :=
  fun j => by simpa only [coeff_add] using (hP j).add (hQ j)

private theorem sub (hP : CoeffTendsto P l p) (hQ : CoeffTendsto Q l u) :
    CoeffTendsto (fun q => P q - Q q) l (p - u) :=
  fun j => by simpa only [coeff_sub] using (hP j).sub (hQ j)

private theorem mul (hP : CoeffTendsto P l p) (hQ : CoeffTendsto Q l u) :
    CoeffTendsto (fun q => P q * Q q) l (p * u) := by
  intro j
  simp only [coeff_mul]
  exact tendsto_finsetSum _ (fun ij _ => (hP ij.1).mul (hQ ij.2))

private theorem derivative (hP : CoeffTendsto P l p) :
    CoeffTendsto (fun q => (P q).derivative) l p.derivative :=
  fun j => by simpa only [coeff_derivative] using (hP (j + 1)).mul_const ((j : ℝ) + 1)

private theorem step {t r : ℝ → ℝ} {t₀ r₀ : ℝ} {A B : ℝ → Polynomial ℝ}
    {A₀ B₀ : Polynomial ℝ} (m k : ℕ)
    (ht : Tendsto t l (𝓝 t₀)) (hr : Tendsto r l (𝓝 r₀))
    (hA : CoeffTendsto A l A₀) (hB : CoeffTendsto B l B₀) (hP : CoeffTendsto P l p) :
    CoeffTendsto (fun q => typeBStep (t q) m k (r q) (A q) (B q) (P q)) l
      (typeBStep t₀ m k r₀ A₀ B₀ p) := by
  have h₁ := (C (hr.const_mul (2 * (m : ℝ)))).mul ((const (X ^ 2)).mul hB)
  have h₂ := (C (hr.const_mul (k : ℝ))).mul ((const X).mul hA)
  have hD := hA.mul hB
  exact (((h₁.add h₂).sub ((C ht).mul hD)).mul hP).sub
    (hD.mul ((const X).mul hP.derivative))

end CoeffTendsto

/-- The coefficients are continuous throughout the domain of the raw parameter `2/(1+q)`. -/
theorem continuousAt_typeB_P_coeff {q : ℝ} (hq : q ≠ -1) (n j : ℕ) :
    ContinuousAt (fun s => (typeB_P s n).coeff j) q := by
  suffices h : CoeffTendsto (fun s => typeB_P s n) (𝓝 q) (typeB_P q n) from h j
  have he : ContinuousAt deformE q :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by intro h; apply hq; linarith)
  induction n with
  | zero => simpa only [typeB_P_zero] using CoeffTendsto.const (l := 𝓝 q) (1 : Polynomial ℝ)
  | succ n ih =>
    simp only [typeB_P_succ, deformStep_eq_typeBStep]
    exact CoeffTendsto.step (2 * n + 1) (n + 2)
      ((he.tendsto.const_mul ((n + 1 : ℕ) : ℝ)).const_add 1) tendsto_const_nhds
      ((CoeffTendsto.const _).add (CoeffTendsto.C tendsto_id))
      ((CoeffTendsto.const _).add (CoeffTendsto.C tendsto_id)) ih

theorem continuousOn_typeB_P_eval (n : ℕ) (y : ℝ) :
    ContinuousOn (fun q => (typeB_P q n).eval y) (Ioi 0) := by
  intro q hq
  have hq' : q ≠ -1 := by have : 0 < q := hq; intro h; linarith
  have h (s : ℝ) := eval_eq_sum_range' (Nat.lt_succ_of_le (typeB_P_natDegree_le s n)) y
  simp only [h]
  apply ContinuousAt.continuousWithinAt
  exact tendsto_finsetSum _ (fun i _ => (continuousAt_typeB_P_coeff hq' n i).tendsto.mul_const (y ^ i))

theorem tendsto_typeB_P_coeff_zero (n j : ℕ) :
    Tendsto (fun q => (typeB_P q n).coeff j) (𝓝[>] (0 : ℝ))
      (𝓝 (((X : Polynomial ℝ) ^ (3 * n)).coeff j)) := by
  simpa only [typeB_P_at_zero] using
    (continuousAt_typeB_P_coeff (q := 0) (by norm_num) n j).tendsto.mono_left nhdsWithin_le_nhds

private theorem typeB_P_scaled_step {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    C (q⁻¹ ^ (2 * (n + 1))) * typeB_P q (n + 1) =
      typeBStep (1 + (n + 1 : ℕ) * deformE q) (2 * n + 1) (n + 2) q⁻¹
        (C q⁻¹ * X ^ 2 + 1) (C q⁻¹ * X + 1) (C (q⁻¹ ^ (2 * n)) * typeB_P q n) := by
  have hcancel : C q⁻¹ * C q = (1 : Polynomial ℝ) := by rw [← map_mul, inv_mul_cancel₀ hq, map_one]
  have hA : C q⁻¹ * (X ^ 2 + C q) = (C q⁻¹ * X ^ 2 + 1 : Polynomial ℝ) := by
    rw [mul_add, hcancel]
  have hB : C q⁻¹ * (X + C q) = (C q⁻¹ * X + 1 : Polynomial ℝ) := by
    rw [mul_add, hcancel]
  rw [typeB_P_succ, deformStep_eq_typeBStep, ← hA, ← hB, typeBStep, typeBStep,
    show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
  rw [derivative_C_mul]
  simp only [mul_one, map_mul, map_pow]
  ring

/-- After scaling by `q⁻²ⁿ`, the coefficientwise limit at infinity is `(-1)ⁿ`. -/
theorem tendsto_typeB_P_coeff_atTop (n j : ℕ) :
    Tendsto (fun q : ℝ => (C (q⁻¹ ^ (2 * n)) * typeB_P q n).coeff j) atTop
      (𝓝 ((C ((-1 : ℝ) ^ n)).coeff j)) := by
  suffices h : CoeffTendsto (fun q => C (q⁻¹ ^ (2 * n)) * typeB_P q n) atTop
      (C ((-1 : ℝ) ^ n)) from h j
  have hInv : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hE : Tendsto deformE atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  induction n with
  | zero =>
    simpa only [Nat.mul_zero, pow_zero, map_one, typeB_P_zero, one_mul] using
      CoeffTendsto.const (l := atTop) (1 : Polynomial ℝ)
  | succ n ih =>
    have hA (i : ℕ) : CoeffTendsto (fun q : ℝ => C q⁻¹ * X ^ i + 1) atTop 1 := by
      simpa only [map_zero, zero_mul, zero_add] using
        (((CoeffTendsto.C hInv).mul (CoeffTendsto.const (X ^ i))).add (CoeffTendsto.const 1))
    have ht : Tendsto (fun q => 1 + (n + 1 : ℕ) * deformE q) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using (hE.const_mul ((n + 1 : ℕ) : ℝ)).const_add 1
    have h := CoeffTendsto.step (2 * n + 1) (n + 2) ht hInv (hA 2)
      (by simpa only [pow_one] using hA 1) ih
    have h₀ : typeBStep 1 (2 * n + 1) (n + 2) 0 1 1 (C ((-1 : ℝ) ^ n)) =
        C ((-1 : ℝ) ^ (n + 1)) := by
      simp only [typeBStep, mul_zero, map_zero, zero_mul, zero_add, map_one, mul_one,
        derivative_C, sub_zero, zero_sub, pow_succ, mul_neg, neg_one_mul, ← map_neg]
    rw [h₀] at h
    intro i
    refine (h i).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    rw [typeB_P_scaled_step hq.ne']

private theorem eventually_eval_ne_zero {l : Filter ℝ} {P : ℝ → Polynomial ℝ}
    {L : Polynomial ℝ} {d : ℕ} (hdeg : ∀ q, (P q).natDegree ≤ d) (hL : L.natDegree ≤ d)
    (hlim : CoeffTendsto P l L) (hne : ∀ y ∈ Icc (0 : ℝ) 1, L.eval y ≠ 0) :
    ∀ᶠ q in l, ∀ y ∈ Icc (0 : ℝ) 1, (P q).eval y ≠ 0 := by
  let E (z : (ℕ → ℝ) × ℝ) : ℝ := ∑ i ∈ Finset.range (d + 1), z.1 i * z.2 ^ i
  have happ (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (y : ℝ) :
      E (p.coeff, y) = p.eval y := (eval_eq_sum_range' (Nat.lt_succ_of_le hp) y).symm
  have hcontinuous : Continuous E := by unfold E; fun_prop
  have h : ∀ᶠ b in 𝓝 L.coeff, ∀ y ∈ Icc (0 : ℝ) 1, E (b, y) ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y hy
    exact hcontinuous.continuousAt.eventually_ne (by simpa only [happ L hL] using hne y hy)
  filter_upwards [(tendsto_pi_nhds.mpr hlim).eventually h] with q hq
  intro y hy
  simpa only [happ (P q) (hdeg q)] using hq y hy

/-- All positive roots lie below the slice for sufficiently small positive `q`. -/
theorem eventually_typeB_P_roots_lt_one (n : ℕ) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ y : ℝ, 0 < y → (typeB_P q n).IsRoot y → y < 1 := by
  let d := 3 * n
  have hdeg (q : ℝ) : ((typeB_P q n).reflect d).natDegree ≤ d :=
    natDegree_reflect_le.trans_eq (max_eq_left (typeB_P_natDegree_le q n))
  have hlim : CoeffTendsto (fun q => (typeB_P q n).reflect d) (𝓝[>] (0 : ℝ))
      ((X ^ d : Polynomial ℝ).reflect d) := by
    intro i
    simpa only [coeff_reflect] using tendsto_typeB_P_coeff_zero n (revAt d i)
  have hL : (X ^ d : Polynomial ℝ).reflect d = C 1 := by simp
  rw [hL] at hlim
  filter_upwards [eventually_eval_ne_zero hdeg (by simp) hlim (by simp)] with q hq
  intro y hy hroot
  by_contra! hy₁
  let _ := invertibleOfNonzero hy.ne'
  have hz : ((typeB_P q n).reflect d).eval y⁻¹ = 0 ↔ (typeB_P q n).eval y = 0 := by
    simpa only [eval₂_id, invOf_eq_inv] using
      eval₂_reflect_eq_zero_iff (RingHom.id ℝ) y d (typeB_P q n) (typeB_P_natDegree_le q n)
  exact hq y⁻¹ ⟨inv_nonneg.mpr hy.le, inv_le_one_of_one_le₀ hy₁⟩ (hz.mpr hroot)

/-- All positive roots lie above the slice for sufficiently large `q`. -/
theorem eventually_one_lt_typeB_P_roots (n : ℕ) :
    ∀ᶠ q : ℝ in atTop, ∀ y : ℝ, 0 < y → (typeB_P q n).IsRoot y → 1 < y := by
  have hdeg (q : ℝ) : (C (q⁻¹ ^ (2 * n)) * typeB_P q n).natDegree ≤ 3 * n :=
    (natDegree_C_mul_le _ _).trans (typeB_P_natDegree_le q n)
  filter_upwards [eventually_eval_ne_zero hdeg (by simp) (tendsto_typeB_P_coeff_atTop n)
      (by simp)] with q hq
  intro y hy hroot
  by_contra! hy₁
  exact hq y ⟨hy.le, hy₁⟩ (by rw [eval_C_mul, show (typeB_P q n).eval y = 0 from hroot, mul_zero])

end Prove2MeTypeB

namespace Prove2MeTypeB.Slice

open PowerSeries

noncomputable section

/-- The series `(1 + X)^r` obeys the formal power rule. -/
theorem derivative_binomialSeries (r : ℝ) :
    derivative ℝ (PowerSeries.binomialSeries ℝ r) = C r * PowerSeries.binomialSeries ℝ (r - 1) := by
  ext n
  rw [coeff_derivative, coeff_C_mul]
  simp only [binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_eq_smul,
    Nat.factorial_succ, Nat.cast_mul]
  rw [descPochhammer_succ_left]
  simp only [Polynomial.smeval_X_mul, Polynomial.smeval_comp, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_one, pow_one, pow_zero, one_smul]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hs : (n : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp

def U : PowerSeries ℝ := 1 + X

def Y (q : ℝ) : PowerSeries ℝ := PowerSeries.binomialSeries ℝ (-(1 + q) / 2)

def V (q : ℝ) : PowerSeries ℝ := Y q ^ 2 + C q

def W (q : ℝ) : PowerSeries ℝ := Y q + C q

def F (q : ℝ) : PowerSeries ℝ :=
  X - C ((q * (1 + q))⁻¹) * (PowerSeries.binomialSeries ℝ (-q) - 1 + C q * X)

def E (q : ℝ) : PowerSeries ℝ := U - 1 - F q

def H (q : ℝ) : PowerSeries ℝ := (W q)⁻¹

def G (q : ℝ) : PowerSeries ℝ := C (1 + q) * H q

/-- The formal derivative with respect to `F q`. -/
def D (q : ℝ) : Derivation ℝ (PowerSeries ℝ) (PowerSeries ℝ) :=
  (C (1 + q) * (V q)⁻¹) • derivative ℝ

def T (q : ℝ) (n : ℕ) : PowerSeries ℝ := PowerSeries.binomialSeries ℝ (-(1 + q) / 2 - n)

@[simp] theorem constantCoeff_U : constantCoeff U = 1 := by simp [U]

@[simp] theorem constantCoeff_Y (q : ℝ) : constantCoeff (Y q) = 1 := by simp [Y]

@[simp] theorem constantCoeff_V (q : ℝ) : constantCoeff (V q) = 1 + q := by simp [V]

@[simp] theorem constantCoeff_W (q : ℝ) : constantCoeff (W q) = 1 + q := by simp [W]

@[simp] theorem constantCoeff_F (q : ℝ) : constantCoeff (F q) = 0 := by
  unfold F
  rw [map_sub, constantCoeff_X, map_mul, constantCoeff_C, map_add, map_sub,
    binomialSeries_constantCoeff, map_one, sub_self, map_mul, constantCoeff_X,
    mul_zero, add_zero, mul_zero, sub_zero]

@[simp] theorem constantCoeff_E (q : ℝ) : constantCoeff (E q) = 0 := by simp [E]

@[simp] theorem constantCoeff_H (q : ℝ) : constantCoeff (H q) = (1 + q)⁻¹ := by simp [H]

@[simp] theorem constantCoeff_G (q : ℝ) (hq : 0 < q) : constantCoeff (G q) = 1 := by
  simp [G, ne_of_gt (show 0 < 1 + q by linarith)]

@[simp] theorem constantCoeff_T (q : ℝ) (n : ℕ) : constantCoeff (T q n) = 1 := by simp [T]

theorem D_apply (q : ℝ) (f : PowerSeries ℝ) :
    D q f = C (1 + q) * (V q)⁻¹ * derivative ℝ f := by
  rfl

@[simp] theorem T_zero (q : ℝ) : T q 0 = Y q := by simp [T, Y]

private theorem Y_sq (q : ℝ) : Y q ^ 2 = PowerSeries.binomialSeries ℝ (-q - 1) := by
  rw [Y, pow_two, ← binomialSeries_add]
  congr 1
  ring

private theorem U_mul_binomialSeries (r : ℝ) :
    U * PowerSeries.binomialSeries ℝ (r - 1) = PowerSeries.binomialSeries ℝ r := by
  have hU : U = PowerSeries.binomialSeries ℝ (1 : ℝ) := by
    simpa [U] using (binomialSeries_nat (R := ℝ) (A := ℝ) 1).symm
  rw [hU, ← binomialSeries_add]
  congr 1
  ring

private theorem derivative_F (q : ℝ) (hq : 0 < q) :
    derivative ℝ (F q) = C ((1 + q)⁻¹) * V q := by
  have hL : 1 + q ≠ 0 := by linarith
  have hq'L : (q * (1 + q))⁻¹ * q = (1 + q)⁻¹ := by
    field_simp [ne_of_gt hq, hL]
  have hL' : (1 : ℝ) - (1 + q)⁻¹ = (1 + q)⁻¹ * q := by
    field_simp [hL]
    ring
  have hscale : C ((q * (1 + q))⁻¹) * C q = (C ((1 + q)⁻¹) : PowerSeries ℝ) := by
    rw [← map_mul, hq'L]
  have hshift : (1 : PowerSeries ℝ) - C ((1 + q)⁻¹) = C ((1 + q)⁻¹) * C q := by
    rw [← map_one C, ← map_sub, hL', map_mul]
  rw [F, V, Y_sq]
  simp only [map_sub (derivative ℝ), map_add (derivative ℝ), Derivation.leibniz,
    derivative_binomialSeries, derivative_C, derivative_one, derivative_X, smul_eq_mul,
    mul_zero, add_zero, sub_zero, mul_one]
  rw [map_neg C q, mul_add, neg_mul, mul_neg, ← mul_assoc, hscale, mul_add]
  calc
    _ = C ((1 + q)⁻¹) * PowerSeries.binomialSeries ℝ (-q - 1) + (1 - C ((1 + q)⁻¹)) := by ring
    _ = _ := by rw [hshift]

private theorem C_mul_one_add_E (q : ℝ) (hq : 0 < q) :
    C (1 + q) * (1 + C q * E q) = U * V q := by
  have hqL : (1 + q) * q * (q * (1 + q))⁻¹ = 1 := by
    rw [mul_comm (1 + q), mul_inv_cancel₀ (mul_ne_zero (ne_of_gt hq) (by linarith))]
  have hE : E q = C ((q * (1 + q))⁻¹) * (PowerSeries.binomialSeries ℝ (-q) - 1 + C q * X) := by
    unfold E U F
    ring
  rw [hE, mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hqL,
    map_one, one_mul, V, Y_sq, mul_add, U_mul_binomialSeries, U, add_mul, one_mul,
    map_add, map_one]
  ring

private theorem one_add_E_mul_D (q : ℝ) (hq : 0 < q) (f : PowerSeries ℝ) :
    (1 + C q * E q) * D q f = U * derivative ℝ f := by
  have hV : constantCoeff (V q) ≠ 0 := by simp [show 1 + q ≠ 0 by linarith]
  rw [D_apply, ← mul_assoc, ← mul_assoc, mul_comm (1 + C q * E q) (C (1 + q)),
    C_mul_one_add_E q hq, mul_assoc U, PowerSeries.mul_inv_cancel _ hV, mul_one]

theorem D_F (q : ℝ) (hq : 0 < q) : D q (F q) = 1 := by
  have hL : 1 + q ≠ 0 := by linarith
  have hV : constantCoeff (V q) ≠ 0 := by simp [hL]
  rw [D_apply, derivative_F q hq, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hL,
    map_one, PowerSeries.inv_mul_cancel _ hV, mul_one]

theorem D_U (q : ℝ) (hq : 0 < q) :
    D q U = U - C q * (E q * D q U) := by
  have hU : derivative ℝ U = 1 := by simp [U]
  have h := one_add_E_mul_D q hq U
  rw [hU, mul_one, add_mul, one_mul, mul_assoc] at h
  exact eq_sub_of_add_eq h

theorem D_G (q : ℝ) (hq : 0 < q) :
    2 * D q (G q) = G q - C q * ((G q - 1) * G q) - C q * (E q * (2 * D q (G q))) := by
  have hW : constantCoeff (W q) ≠ 0 := by simp [show 1 + q ≠ 0 by linarith]
  have hH : W q * H q = 1 := PowerSeries.mul_inv_cancel _ hW
  have hY : Y q * H q = 1 - C q * H q := by
    rw [W, add_mul] at hH
    exact eq_sub_of_add_eq hH
  have hdiff : U * derivative ℝ (G q) =
      C (1 + q) * (-(H q) ^ 2 * C (-(1 + q) / 2) * Y q) := by
    calc
      _ = U * (C (1 + q) * (-(H q) ^ 2 * derivative ℝ (Y q))) := by
        rw [G, H, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
          derivative_inv', show derivative ℝ (W q) = derivative ℝ (Y q) by simp [W]]
      _ = C (1 + q) * (-(H q) ^ 2 * (U * derivative ℝ (Y q))) := by ring
      _ = _ := by
        rw [Y, derivative_binomialSeries, mul_left_comm U, U_mul_binomialSeries, mul_assoc]
  have htwo : (2 : PowerSeries ℝ) * C (-(1 + q) / 2) = -C (1 + q) := by
    rw [← map_ofNat C 2, ← map_mul, ← map_neg]
    congr 1
    ring
  have hscaled : (1 + C q * E q) * (2 * D q (G q)) =
      G q - C q * ((G q - 1) * G q) := by
    rw [mul_left_comm, one_add_E_mul_D q hq, hdiff,
      show (2 : PowerSeries ℝ) *
          (C (1 + q) * (-(H q) ^ 2 * C (-(1 + q) / 2) * Y q)) =
          -(2 * C (-(1 + q) / 2)) * C (1 + q) * H q * (Y q * H q) by ring,
      htwo, neg_neg, hY, G, map_add, map_one]
    ring
  apply eq_sub_of_add_eq
  simpa only [add_mul, one_mul, mul_assoc] using hscaled

theorem D_T (q : ℝ) (hq : 0 < q) (n : ℕ) :
    D q (T q n) = C (-((1 + q) ^ 2 / 2) * (1 + (n : ℝ) * (2 / (1 + q)))) *
      T q (n + 1) * (V q)⁻¹ := by
  have hL : 1 + q ≠ 0 := by linarith
  have hscalar : (1 + q) * (-(1 + q) / 2 - n) =
      -((1 + q) ^ 2 / 2) * (1 + (n : ℝ) * (2 / (1 + q))) := by
    field_simp [hL]
    ring
  rw [D_apply, T, derivative_binomialSeries, T, Nat.cast_add, Nat.cast_one,
    ← sub_sub, ← hscalar, map_mul]
  ring

end

end Prove2MeTypeB.Slice

namespace Prove2MeTypeB

open Function
open scoped BigOperators

/-- The constant term after applying `D` exactly `n` times. -/
noncomputable def sliceJet (D : Derivation ℝ (PowerSeries ℝ) (PowerSeries ℝ))
    (n : ℕ) (f : PowerSeries ℝ) : ℝ :=
  PowerSeries.constantCoeff ((⇑D)^[n] f)

variable (D : Derivation ℝ (PowerSeries ℝ) (PowerSeries ℝ))

@[simp] theorem sliceJet_zero (f : PowerSeries ℝ) :
    sliceJet D 0 f = PowerSeries.constantCoeff f := rfl

theorem sliceJet_succ (n : ℕ) (f : PowerSeries ℝ) :
    sliceJet D (n + 1) f = sliceJet D n (D f) := rfl

private theorem sliceJet_eq_linear (n : ℕ) (f : PowerSeries ℝ) :
    sliceJet D n f = PowerSeries.constantCoeff ((D.toLinearMap ^ n) f) := by
  rw [sliceJet, Module.End.pow_apply]
  rfl

theorem sliceJet_sub (n : ℕ) (f g : PowerSeries ℝ) :
    sliceJet D n (f - g) = sliceJet D n f - sliceJet D n g := by
  simp only [sliceJet_eq_linear, map_sub]

theorem sliceJet_smul (n : ℕ) (c : ℝ) (f : PowerSeries ℝ) :
    sliceJet D n (c • f) = c * sliceJet D n f := by
  simp only [sliceJet_eq_linear, LinearMap.map_smul, PowerSeries.constantCoeff_smul, smul_eq_mul]

theorem sliceJet_succ_one (n : ℕ) : sliceJet D (n + 1) 1 = 0 := by
  rw [sliceJet_succ, D.map_one_eq_zero]
  simp [sliceJet_eq_linear]

private theorem iterate_derivation_mul (f g : PowerSeries ℝ) (n : ℕ) :
    (⇑D)^[n] (f * g) = ∑ j ∈ Finset.range (n + 1),
      n.choose j • ((⇑D)^[j] f * (⇑D)^[n - j] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih,
      Finset.sum_choose_succ_nsmul (fun j k => (⇑D)^[j] f * (⇑D)^[k] g)]
    simp only [map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul, nsmul_add,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : (n - j).succ = n + 1 - j := by
        have := Finset.mem_range.mp hj
        omega
      rw [← iterate_succ_apply' (f := ⇑D) (n - j) g, hj']
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← iterate_succ_apply' (f := ⇑D) j f, mul_comm]

/-- The iterated product rule for constant-term jets. -/
theorem sliceJet_mul (n : ℕ) (f g : PowerSeries ℝ) :
    sliceJet D n (f * g) = ∑ j : Fin (n + 1),
      (n.choose j.val : ℝ) * sliceJet D j.val f * sliceJet D (n - j.val) g := by
  rw [sliceJet, iterate_derivation_mul, Fin.sum_univ_eq_sum_range
    (fun j => (n.choose j : ℝ) * sliceJet D j f * sliceJet D (n - j) g), map_sum]
  simp only [nsmul_eq_mul, map_mul, map_natCast, sliceJet, mul_assoc]

private theorem sliceJet_E_mul {U E : PowerSeries ℝ}
    (hE0 : PowerSeries.constantCoeff E = 0) (hE1 : sliceJet D 1 E = 0)
    (hE : ∀ n : ℕ, sliceJet D (n + 2) E = sliceJet D (n + 2) U)
    (n : ℕ) (f : PowerSeries ℝ) :
    sliceJet D n (E * f) = ∑ j : Fin (n - 1),
      (n.choose (j.val + 2) : ℝ) * sliceJet D (j.val + 2) U *
        sliceJet D (n - (j.val + 2)) f := by
  cases n with
  | zero => simp [map_mul, hE0]
  | succ n =>
    rw [sliceJet_mul, Fin.sum_univ_succ]
    cases n with
    | zero => simp [hE0, hE1]
    | succ n =>
      rw [Fin.sum_univ_succ]
      simp [Fin.val_succ, hE0, hE1, hE]

private theorem sliceJet_G_sub_one_mul {G : PowerSeries ℝ}
    (hG0 : PowerSeries.constantCoeff G = 1) (n : ℕ) :
    sliceJet D n ((G - 1) * G) = ∑ j : Fin n,
      (n.choose (j.val + 1) : ℝ) * sliceJet D (j.val + 1) G *
        sliceJet D (n - (j.val + 1)) G := by
  rw [sliceJet_mul, Fin.sum_univ_succ]
  simp [Fin.val_succ, sliceJet_sub, sliceJet_succ_one, hG0]

private theorem two_pow_split {j n : ℕ} (hj : j ≤ n) :
    (2 : ℝ) ^ n = 2 ^ j * 2 ^ (n - j) := by
  rw [← pow_add, Nat.add_sub_of_le hj]

/-- The two differential equations determine the evaluated Type A and Type B sequences. -/
theorem sliceJet_typeA_typeB (q : ℝ) (U G E : PowerSeries ℝ)
    (hU : D U = U - PowerSeries.C q * (E * D U))
    (hG : 2 * D G = G - PowerSeries.C q * ((G - 1) * G) -
      PowerSeries.C q * (E * (2 * D G)))
    (hU0 : PowerSeries.constantCoeff U = 1) (hG0 : PowerSeries.constantCoeff G = 1)
    (hE0 : PowerSeries.constantCoeff E = 0) (hE1 : sliceJet D 1 E = 0)
    (hE : ∀ n : ℕ, sliceJet D (n + 2) E = sliceJet D (n + 2) U) (n : ℕ) :
    sliceJet D n U = (typeA n).eval (-q) ∧
      (2 : ℝ) ^ n * sliceJet D n G = (typeB n).eval (-q) := by
  have hU' : D U = U - q • (E * D U) := by
    simpa only [PowerSeries.smul_eq_C_mul] using hU
  have two_smul_eq (f : PowerSeries ℝ) : (2 : ℝ) • f = 2 * f := by
    rw [PowerSeries.smul_eq_C_mul, map_ofNat]
  have hG' : (2 : ℝ) • D G = G - q • ((G - 1) * G) - q • (E * ((2 : ℝ) • D G)) := by
    simpa only [two_smul_eq, PowerSeries.smul_eq_C_mul] using hG
  have hArec (m : ℕ) : sliceJet D (m + 1) U = sliceJet D m U - q *
      ∑ j : Fin (m - 1), (m.choose (j.val + 2) : ℝ) * sliceJet D (j.val + 2) U *
        sliceJet D (m - (j.val + 2) + 1) U := by
    calc
      sliceJet D (m + 1) U = sliceJet D m (U - q • (E * D U)) := by
        exact congrArg (sliceJet D m) hU'
      _ = _ := by
        simp only [sliceJet_sub, sliceJet_smul, sliceJet_E_mul D hE0 hE1 hE, sliceJet_succ]
  have hBrec (m : ℕ) : (2 : ℝ) ^ (m + 1) * sliceJet D (m + 1) G =
      2 ^ m * sliceJet D m G - q *
        (∑ j : Fin m, (m.choose (j.val + 1) : ℝ) *
          (2 ^ (j.val + 1) * sliceJet D (j.val + 1) G) *
          (2 ^ (m - (j.val + 1)) * sliceJet D (m - (j.val + 1)) G)) - q *
        (∑ j : Fin (m - 1), ((m.choose (j.val + 2) : ℝ) * 2 ^ (j.val + 2)) *
          sliceJet D (j.val + 2) U *
          (2 ^ (m - (j.val + 2) + 1) * sliceJet D (m - (j.val + 2) + 1) G)) := by
    have h : sliceJet D m ((2 : ℝ) • D G) =
        sliceJet D m (G - q • ((G - 1) * G) - q • (E * ((2 : ℝ) • D G))) :=
      congrArg (sliceJet D m) hG'
    simp only [sliceJet_smul, ← sliceJet_succ, sliceJet_sub,
      sliceJet_G_sub_one_mul D hG0, sliceJet_E_mul D hE0 hE1 hE] at h
    rw [pow_succ, mul_assoc, h, mul_sub, mul_sub]
    simp only [← mul_assoc (2 ^ m : ℝ) q, mul_comm (2 ^ m : ℝ) q, mul_assoc q]
    congr 1
    · congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [two_pow_split (j := j.val + 1) (n := m) (by omega)]
      ring
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ, two_pow_split (j := j.val + 2) (n := m) (by omega)]
      ring
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [typeA.eq_1, typeB.eq_1, hU0, hG0]
    | succ m =>
      constructor
      · cases m with
        | zero =>
          rw [hArec 0]
          simp [typeA.eq_2, hU0]
        | succ k =>
          rw [hArec, typeA.eq_3]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_finsetSum, Polynomial.eval_C]
          rw [(ih (k + 1) (by omega)).1, neg_mul, ← sub_eq_add_neg]
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(ih (j.val + 2) (by omega)).1, (ih (k + 1 - (j.val + 2) + 1) (by omega)).1]
          rw [show k + 1 - (j.val + 2) + 1 = k - j.val by omega]
      · rw [hBrec, typeB.eq_2]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_C, neg_mul, ← sub_eq_add_neg]
        rw [(ih m (by omega)).2]
        congr 2
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(ih (j.val + 1) (by omega)).2, (ih (m - (j.val + 1)) (by omega)).2]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [(ih (j.val + 2) (by omega)).1, (ih (m - (j.val + 2) + 1) (by omega)).2]
          rw [show m - (j.val + 2) + 1 = m + 1 - (j.val + 2) by omega]

end Prove2MeTypeB

namespace Prove2MeTypeB.Slice

open PowerSeries

noncomputable section

private theorem D_C (q c : ℝ) : D q (C c) = 0 := by simp [D_apply]

private theorem T_mul_seed (q : ℝ) (n : ℕ) : T q n * T q 1 = T q (n+1) * Y q := by
  rw [T, T, T, Y, ← binomialSeries_add, ← binomialSeries_add]
  congr 1
  push_cast
  ring

private theorem D_Y (q : ℝ) (hq : 0 < q) :
    D q (Y q) = -(C (deformK q) * T q 1 * (V q)⁻¹) := by
  simpa [T_zero, deformK] using D_T q hq 0

private theorem D_invV (q : ℝ) (hq : 0 < q) :
    D q (V q)⁻¹ = 2 * C (deformK q) * Y q * T q 1 * (V q)⁻¹ ^ 3 := by
  have hV : constantCoeff (V q) ≠ 0 := by simp [show 1+q ≠ 0 by positivity]
  rw [(D q).leibniz_of_mul_eq_one (PowerSeries.inv_mul_cancel _ hV), V, map_add, D_C,
    add_zero, (D q).leibniz_pow, D_Y q hq]
  simp only [smul_eq_mul, two_nsmul, Nat.reduceSub, pow_one]
  unfold V
  ring

private theorem D_invW (q : ℝ) (hq : 0 < q) :
    D q (W q)⁻¹ = C (deformK q) * T q 1 * (V q)⁻¹ * (W q)⁻¹ ^ 2 := by
  have hW : constantCoeff (W q) ≠ 0 := by simp [show 1+q ≠ 0 by positivity]
  rw [(D q).leibniz_of_mul_eq_one (PowerSeries.inv_mul_cancel _ hW), W, map_add, D_C,
    add_zero, D_Y q hq]
  simp only [smul_eq_mul]
  ring

private theorem aeval_deformStep (q t : ℝ) (a b : ℕ) (p : Polynomial ℝ) :
    Polynomial.aeval (Y q) (deformStep q t a b p) =
      (2 * C (a : ℝ) * Y q ^ 2 * W q + C (b : ℝ) * Y q * V q - C t * V q * W q) *
        Polynomial.aeval (Y q) p - Y q * V q * W q * Polynomial.aeval (Y q) p.derivative := by
  simp [deformStep, V, W, map_mul, map_ofNat]

private theorem derivative_shape (q : ℝ) (hq : 0 < q) (n a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (p : Polynomial ℝ) :
    D q (T q n * Polynomial.aeval (Y q) p * ((V q)⁻¹)^a * ((W q)⁻¹)^b) =
      C (deformK q) * T q (n+1) * Polynomial.aeval (Y q)
        (deformStep q (1+(n : ℝ)*deformE q) a b p) * ((V q)⁻¹)^(a+2) * ((W q)⁻¹)^(b+1) := by
  have hV : constantCoeff (V q) ≠ 0 := by simp [show 1+q ≠ 0 by positivity]
  have hW : constantCoeff (W q) ≠ 0 := by simp [show 1+q ≠ 0 by positivity]
  have hV' := PowerSeries.inv_mul_cancel (V q) hV
  have hW' := PowerSeries.inv_mul_cancel (W q) hW
  have hpowV : ((V q)⁻¹)^(a+1) = ((V q)⁻¹)^(a+2) * V q := by
    rw [pow_succ _ (a+1), mul_assoc, hV', mul_one]
  have hpowW : ((W q)⁻¹)^b = ((W q)⁻¹)^(b+1) * W q := by
    rw [pow_succ _ b, mul_assoc, hW', mul_one]
  have hVexp : ((V q)⁻¹)^(a-1) * ((V q)⁻¹)^3 = ((V q)⁻¹)^(a+2) := by
    rw [← pow_add, show a-1+3 = a+2 by omega]
  have hWexp : ((W q)⁻¹)^(b-1) * ((W q)⁻¹)^2 = ((W q)⁻¹)^(b+1) := by
    rw [← pow_add, show b-1+2 = b+1 by omega]
  have hVT : ((V q)⁻¹)^a * (V q)⁻¹ = ((V q)⁻¹)^(a+1) := (pow_succ _ _).symm
  have hT := T_mul_seed q n
  simp only [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval,
    smul_eq_mul, nsmul_eq_mul, aeval_deformStep, D_T q hq n, D_Y q hq,
    D_invV q hq, D_invW q hq, map_neg, map_mul, neg_mul]
  rw [← map_natCast C a, ← map_natCast C b]
  generalize (V q)⁻¹ = A at hpowV hVexp hVT ⊢
  generalize (W q)⁻¹ = B at hpowW hWexp ⊢
  generalize C (deformK q) = K at ⊢
  generalize T q n = t at hT ⊢
  generalize T q (n+1) = u at hT ⊢
  generalize T q 1 = v at hT ⊢
  generalize Polynomial.aeval (Y q) p = f
  generalize Polynomial.aeval (Y q) p.derivative = fp
  calc
    _ = K * u * (-(C (1 + (n : ℝ) * deformE q) * f)) * (A^a*A) * B^b
      - K * (t*v) * fp * (A^a*A) * B^b
      + 2 * K * (t*v) * C (a : ℝ) * Y q * f * (A^(a-1)*A^3) * B^b
      + K * (t*v) * C (b : ℝ) * f * (A^a*A) * (B^(b-1)*B^2) := by ring
    _ = _ := by rw [hT, hVT, hVexp, hWexp, hpowV, hpowW]; ring

theorem iterate_D_H (q : ℝ) (hq : 0 < q) (P : ℕ → Polynomial ℝ)
    (h0 : P 0 = 1)
    (hrec : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n)) :
    ∀ n, (D q)^[n+1] (H q) =
      C (deformK q ^ (n+1)) * (T q (n+1) * Polynomial.aeval (Y q) (P n) *
        ((V q)⁻¹)^(2*n+1) * ((W q)⁻¹)^(n+2)) := by
  intro n
  induction n with
  | zero =>
    rw [Function.iterate_one, H, D_invW q hq, h0]
    simp
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, D_C, smul_zero, add_zero, smul_eq_mul,
      derivative_shape q hq (n+1) (2*n+1) (n+2) (by omega) (by omega), ← hrec n,
      pow_succ (deformK q) (n+1), map_mul, show 2*(n+1)+1 = 2*n+1+2 by omega,
      show n+2+1 = n+1+2 by omega]
    ring

private theorem constantCoeff_aeval_Y (q : ℝ) (p : Polynomial ℝ) :
    constantCoeff (Polynomial.aeval (Y q) p) = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial n a => simp [Polynomial.aeval_monomial]

theorem typeB_eval_eq_slice (q : ℝ) (hq : 0 < q) (P : ℕ → Polynomial ℝ)
    (h0 : P 0 = 1)
    (hrec : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (n : ℕ) : (typeB (n+1)).eval (-q) = (P n).eval 1 / (1+q)^n := by
  have hE₁ : sliceJet (D q) 1 (E q) = 0 := by
    rw [E, sliceJet_sub, sliceJet_sub, sliceJet_succ (D q) 0 (F q), D_F q hq,
      sliceJet_succ (D q) 0 U, D_U q hq]
    simp [sliceJet_succ_one]
  have hE (k : ℕ) : sliceJet (D q) (k+2) (E q) = sliceJet (D q) (k+2) U := by
    rw [E, sliceJet_sub, sliceJet_sub, sliceJet_succ (D q) (k+1) (F q), D_F q hq]
    simp [sliceJet_succ_one]
  have h := (sliceJet_typeA_typeB (D q) q U (G q) (E q) (D_U q hq) (D_G q hq)
    constantCoeff_U (constantCoeff_G q hq) (constantCoeff_E q) hE₁ hE (n+1)).2
  rw [← h, G, ← PowerSeries.smul_eq_C_mul, sliceJet_smul, sliceJet, iterate_D_H q hq P h0 hrec]
  simp only [map_mul, constantCoeff_C, constantCoeff_T, one_mul,
    constantCoeff_aeval_Y, map_pow, constantCoeff_inv, constantCoeff_V, constantCoeff_W]
  have hL : 1 + q ≠ 0 := by positivity
  unfold deformK
  let L := 1+q
  change 2^(n+1) * (L * ((L^2/2)^(n+1) * ((P n).eval 1 * L⁻¹^(2*n+1) * L⁻¹^(n+2)))) = _
  have hL' : L ≠ 0 := hL
  rw [div_pow, ← pow_mul, inv_pow, inv_pow]
  calc
    _ = (L^(2*(n+1)+1) * (P n).eval 1) / (L^(2*n+1) * L^(n+2)) := by
      rw [pow_succ L (2*(n+1))]
      field_simp
    _ = _ := by
      rw [← pow_add, show (2*n+1)+(n+2) = (2*(n+1)+1)+n by omega, pow_add]
      change _ = (P n).eval 1 / L^n
      field_simp
      rw [pow_add, pow_succ L (2*(n+1))]
      ring

end

end Prove2MeTypeB.Slice

namespace Prove2MeTypeB

open Polynomial Set Filter
open scoped Topology

noncomputable section

private theorem compactPsi_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    compactPsi x < compactPsi y := by
  unfold compactPsi
  have h := inv_lt_inv₀ (by linarith : (0 : ℝ) < 1 + y) (by linarith : (0 : ℝ) < 1 + x)
  linarith [h.mpr (show 1+x < 1+y by linarith)]

private theorem compactPsi_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    compactPsi x < compactPsi y ↔ x < y := by
  refine ⟨fun h => lt_of_not_ge fun h' => ?_, compactPsi_strict hx⟩
  rcases h'.eq_or_lt with h' | h'
  · exact (ne_of_lt h) (congrArg compactPsi h').symm
  · exact (compactPsi_strict hy h').not_gt h

private theorem ordered_endpoints {S : Finset ℝ} {n : ℕ} (a : Fin n → ℝ)
    (hcard : S.card = n) (hinc : StrictMono a) (ha : ∀ i, a i ∈ S) (hpos : ∀ y ∈ S, 0 < y) :
    ∀ i : Fin n, (rolleEndpoints S true true).orderEmbOfFin
      ((rolleEndpoints_card hpos true true).trans (by simp [hcard])) i.castSucc.succ = compactPsi (a i) := by
  let t : Fin (n+1) → ℝ := Fin.snoc (compactPsi ∘ a) 1
  have ht : StrictMono t := by
    intro i j hij
    refine Fin.lastCases ?_ (fun j => ?_) j hij
    · intro hij
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt hij)
      simpa [t] using (compactPsi_mem_Ioo (hpos _ (ha i))).2
    · intro hij
      have hi : i ≠ Fin.last n := fun he => (Fin.le_last j.castSucc).not_gt (he ▸ hij)
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      have hi' : i < j := by simpa using hij
      simpa [t] using compactPsi_strict (hpos _ (ha i)) (hinc hi')
  let b := Fin.cons (α := fun _ : Fin (n+2) => ℝ) 0 t
  have hmono : StrictMono b := by
    apply Fin.strictMono_cons.mpr
    refine ⟨?_, ht⟩
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [t]
    · simpa [t] using (compactPsi_mem_Ioo (hpos _ (ha i))).1
  have hb (i : Fin (n+2)) : b i ∈ rolleEndpoints S true true := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact mem_rolleEndpoints.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · apply mem_rolleEndpoints.mpr
        left
        simp [b, t]
      · apply mem_rolleEndpoints.mpr
        right; right
        exact ⟨a i, ha i, by simp [b, t]⟩
  have hE : (rolleEndpoints S true true).card = n+2 :=
    (rolleEndpoints_card hpos true true).trans (by simp [hcard])
  have he := Finset.orderEmbOfFin_unique hE hb hmono
  intro i
  have hi := congrFun he i.castSucc.succ
  simpa [b, t] using hi.symm

private theorem deform_interlace {P : ℕ → Polynomial ℝ} {q : ℝ} (hq : 0 < q)
    (hP : ∀ n, P (n+1) = deformStep q (1+(n+1 : ℕ)*deformE q) (2*n+1) (n+2) (P n))
    (hPn : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree = 3*n)
    (n : ℕ) {a : Fin n → ℝ} {b : Fin (n+1) → ℝ}
    (hc : (positiveRootSet (P n)).card = n) (hc' : (positiveRootSet (P (n+1))).card = n+1)
    (ha : OrderedPositiveRoots (P n) a) (hb : OrderedPositiveRoots (P (n+1)) b) :
    ∀ i : Fin n, b i.castSucc < a i ∧ a i < b i.succ := by
  classical
  let S := positiveRootSet (P n)
  have hpos (y : ℝ) (hy : y ∈ S) : 0 < y := ((mem_positiveRootSet (hPn n)).mp hy).1
  have hroot (y : ℝ) (hy : y ∈ S) : deformH P q n y = 0 :=
    (deformH_eq_zero_iff hq (hpos y hy) n).2 ((mem_positiveRootSet (hPn n)).mp hy).2
  obtain ⟨c, h⟩ := exists_compactified_rolle_gaps S true true
    (fun y hy => hasDerivAt_deformH hq hy hP n) hpos hroot
    (fun _ => tendsto_deformH_zero P hq n) (fun _ => tendsto_deformH_atTop hq (hPn n) (hdeg n))
  have hcard : S.card + (if true then 1 else 0) + (if true then 1 else 0) - 1 = n+1 := by
    change (positiveRootSet (P n)).card + 1 + 1 - 1 = n+1
    omega
  let c' : Fin (n+1) → ℝ := fun i => c (Fin.cast hcard.symm i)
  have hcmem (i : Fin (n+1)) : c' i ∈ positiveRootSet (P (n+1)) := by
    obtain ⟨hi, _, hz, _⟩ := h (Fin.cast hcard.symm i)
    exact (mem_positiveRootSet (hPn (n+1))).2 ⟨hi, (deformH_eq_zero_iff hq hi (n+1)).1
      ((mul_eq_zero.mp hz).resolve_left (deformSlope_ne_zero hq hi))⟩
  have hcb : c' = b :=
    (Finset.orderEmbOfFin_unique hc' hcmem (c.strictMono.comp (Fin.cast_strictMono _))).trans
      (Finset.orderEmbOfFin_unique hc'
        (fun i => (mem_positiveRootSet (hPn (n+1))).2 ⟨hb.positive i, hb.isRoot i⟩) hb.strictMono).symm
  have he := ordered_endpoints a hc ha.strictMono
    (fun i => (mem_positiveRootSet (hPn n)).2 ⟨ha.positive i, ha.isRoot i⟩) hpos
  intro i
  have h₁ := (h (Fin.cast hcard.symm i.castSucc)).2.2.2.2
  have h₂ := (h (Fin.cast hcard.symm i.succ)).2.2.2.1
  change compactPsi (c' i.castSucc) < _ at h₁
  change _ < compactPsi (c' i.succ) at h₂
  rw [hcb] at h₁ h₂
  have he' : (rolleEndpoints S true true).orderEmbOfFin (rolleEndpoints_card hpos true true)
      ⟨i.val+1, by simp [S, hc]⟩ = compactPsi (a i) := by
    rw [← he i]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  exact ⟨(compactPsi_lt_iff (hb.positive _) (ha.positive _)).1 (h₁.trans_eq he'),
    (compactPsi_lt_iff (ha.positive _) (hb.positive _)).1 (he'.symm.trans_lt h₂)⟩

private theorem typeB_P_nonzero {q : ℝ} (hq : 0 < q) (n : ℕ) : typeB_P q n ≠ 0 := by
  cases n with
  | zero => simp
  | succ n =>
    intro h
    have hdeg := typeB_P_natDegree hq.le (n+1)
    rw [h, natDegree_zero] at hdeg
    omega

private theorem typeB_P_positive_roots {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (positiveRootSet (typeB_P q n)).card = n ∧
      ∀ y, 0 < y → (typeB_P q n).IsRoot y → ¬(typeB_P q n).derivative.IsRoot y :=
  deform_positiveRootSet_card_and_simple hq (typeB_P_zero q) (typeB_P_succ q)
    (typeB_P_nonzero hq) (typeB_P_natDegree hq.le) n

end

end Prove2MeTypeB

open Polynomial Prove2MeTypeB Set Filter
open scoped Topology

theorem solution :
    ∃ roots : (n : ℕ) → Fin (n-1) → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        StrictMono (roots n) ∧ (∀ i, roots n i < 0) ∧ (typeB n).leadingCoeff ≠ 0 ∧
        typeB n = Polynomial.C (typeB n).leadingCoeff *
          ∏ i, (Polynomial.X - Polynomial.C (roots n i))) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n) (i : Fin (n-1)),
        roots (n+1) ⟨i.val, by omega⟩ < roots n i ∧
        roots n i < roots (n+1) ⟨i.val+1, by omega⟩) := by
  let P (n : ℕ) (q : ℝ) := typeB_P q (n-1)
  have hcard (n : ℕ) (_ : 1 ≤ n) (q : ℝ) (hq : 0 < q) :
      {y : ℝ | 0 < y ∧ (P n q).eval y = 0}.ncard = n-1 := by
    have he : {y : ℝ | 0 < y ∧ (P n q).eval y = 0} = (positiveRootSet (P n q) : Set ℝ) := by
      ext y
      exact (mem_positiveRootSet (typeB_P_nonzero hq (n-1))).symm
    rw [he, Set.ncard_coe_finset]
    exact (typeB_P_positive_roots hq (n-1)).1
  have hsimple (n : ℕ) (_ : 1 ≤ n) (q : ℝ) (hq : 0 < q) (y : ℝ)
      (hy : 0 < y) (hroot : (P n q).eval y = 0) : (P n q).derivative.eval y ≠ 0 :=
    (typeB_P_positive_roots hq (n-1)).2 y hy hroot
  obtain ⟨r, hr⟩ := exists_orderedPositiveRootFamily P hcard hsimple
  refine negative_simple_roots_of_crossing P r (fun n _ => continuousOn_typeB_P_eval (n-1)) hr ?_ ?_ ?_ ?_ ?_
  · intro n hn q hq i
    cases n with
    | zero => omega
    | succ n =>
      have h0 := (typeB_P_positive_roots hq n).1
      have h1 := (typeB_P_positive_roots hq (n+1)).1
      exact deform_interlace hq (typeB_P_succ q) (typeB_P_nonzero hq) (typeB_P_natDegree hq.le) n
        h0 h1 (hr (n+1) hn q hq) (hr (n+1+1) (by omega) q hq) i
  · intro n hn
    obtain ⟨a, ha, hlow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_typeB_P_roots_lt_one (n-1))
    exact ⟨a, ha, fun q hq i => hlow hq _ ((hr n hn q hq.1).positive i) ((hr n hn q hq.1).isRoot i)⟩
  · intro n hn
    obtain ⟨b, hlarge⟩ := eventually_atTop.mp (eventually_one_lt_typeB_P_roots (n-1))
    refine ⟨max b 0, fun q hq i => ?_⟩
    have hq0 : 0 < q := (le_max_right b 0).trans_lt hq
    exact hlarge q ((le_max_left b 0).trans hq.le) _ ((hr n hn q hq0).positive i) ((hr n hn q hq0).isRoot i)
  · intro n hn q hq
    cases n with
    | zero => omega
    | succ n => exact Slice.typeB_eval_eq_slice q hq (typeB_P q) (typeB_P_zero q) (typeB_P_succ q) n
  · intro n hn
    exact (typeB_natDegree n hn).le

#print axioms solution
