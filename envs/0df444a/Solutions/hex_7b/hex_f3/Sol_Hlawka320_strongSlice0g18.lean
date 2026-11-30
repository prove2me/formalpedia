-- Prove2me | solution 1 for Hlawka320.strongSlice0g18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:27:53.245859+00:00
-- url     : https://prove2.me/submissions/e8a11427-53af-4d4b-a0e9-f43d2456b46c

import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

section

open scoped BigOperators

namespace HlawkaSchatten.MatrixCertificate

noncomputable def quadratic {n : ℕ} (H : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * x i * x j

def scaledSchur {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℤ) (i j : Fin n) : ℤ :=
  A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ

def check : (n : ℕ) → (Fin n → Fin n → ℤ) → Bool
  | 0, _ => true
  | n+1, A => decide (0 < A 0 0) && check n (scaledSchur A)

private theorem completeSquare {n : ℕ} (H : Fin (n+1) → Fin (n+1) → ℝ)
    (hH : ∀ i j, H i j = H j i) (x : Fin (n+1) → ℝ) :
    H 0 0 * quadratic H x =
      (H 0 0 * x 0 + ∑ i : Fin n, H 0 i.succ * x i.succ)^2 +
      quadratic (fun i j : Fin n => H 0 0 * H i.succ j.succ - H 0 i.succ * H 0 j.succ)
        (fun i : Fin n => x i.succ) := by
  let C := ∑ i : Fin n, H 0 i.succ*x i.succ
  let D := ∑ i : Fin n, ∑ j : Fin n, H i.succ j.succ*x i.succ*x j.succ
  have hr : (∑ j : Fin n, H 0 j.succ*x 0*x j.succ) = x 0*C := by
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc : (∑ i : Fin n, H i.succ 0*x i.succ*x 0) = x 0*C := by
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hH i.succ 0]
    ring
  have hsplit : quadratic H x = H 0 0*x 0*x 0+x 0*C+x 0*C+D := by
    unfold quadratic
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ,Finset.sum_add_distrib]
    rw [hr,hc]
    simp [D,add_assoc]
  have hd' : (∑ i : Fin n, ∑ j : Fin n, H 0 0*H i.succ j.succ*x i.succ*x j.succ) = H 0 0*D := by
    simp only [D,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc' : (∑ i : Fin n, ∑ j : Fin n, H 0 i.succ*H 0 j.succ*x i.succ*x j.succ) = C*C := by
    simp only [C,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hS : quadratic (fun i j : Fin n => H 0 0*H i.succ j.succ-H 0 i.succ*H 0 j.succ)
      (fun i : Fin n => x i.succ) = H 0 0*D-C*C := by
    simp only [quadratic,sub_mul,Finset.sum_sub_distrib,hd',hc']
  rw [hsplit,hS]
  change H 0 0*(H 0 0*x 0*x 0+x 0*C+x 0*C+D) = (H 0 0*x 0+C)^2+(H 0 0*D-C*C)
  ring

theorem sound (n : ℕ) (A : Fin n → Fin n → ℤ) (hA : ∀ i j, A i j = A j i)
    (hcheck : check n A = true) (x : Fin n → ℝ) :
    0 ≤ quadratic (fun i j => (A i j : ℝ)) x := by
  induction n with
  | zero => simp [quadratic]
  | succ n ih =>
      have recorded : (decide (0 < A 0 0) && check n (scaledSchur A)) = true := hcheck
      have h := Bool.and_eq_true_iff.mp recorded
      have ha : (0:ℝ) < (A 0 0 : ℝ) := by exact_mod_cast of_decide_eq_true h.1
      have hS (i j : Fin n) : scaledSchur A i j = scaledSchur A j i := by
        unfold scaledSchur
        rw [hA i.succ j.succ,mul_comm (A 0 i.succ) (A 0 j.succ)]
      have hq := ih (scaledSchur A) hS h.2 (fun i : Fin n => x i.succ)
      simpa only [scaledSchur,Int.cast_sub,Int.cast_mul] using (show 0 ≤ quadratic _ x from by
        refine nonneg_of_mul_nonneg_left ?_ ha
        rw [mul_comm,completeSquare (fun i j => (A i j : ℝ)) (fun i j => by rw [hA i j]) x]
        exact add_nonneg (sq_nonneg _) (by simpa only [scaledSchur,Int.cast_sub,Int.cast_mul] using hq))


end HlawkaSchatten.MatrixCertificate
end

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

end HlawkaSchatten.DiagonalCutoff4
end

section


/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl

/-- The power sum is strictly positive for nonzero `v`. -/
theorem powerSum_pos {p : ℝ} (hp : 0 < p) {v : ι → ℝ} (hv : v ≠ 0) : 0 < powerSum p v := by
  rw [powerSum_eq_lpNorm_rpow hp]
  exact Real.rpow_pos_of_pos (lpNorm_pos hp hv) p

omit [Fintype ι] in
private theorem abs_rpow_mul_sq {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q * x ^ 2 = |x| ^ (q + 2) := by
  by_cases hx : x = 0
  · simp [hx, hq.ne', show q + 2 ≠ 0 by linarith]
  · rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx)]

/-- The quadratic form at `h = v` equals the power sum. -/
theorem powerQuad_self {p : ℝ} (hp : 2 < p) (v : ι → ℝ) :
    powerQuad p v v = powerSum p v := by
  unfold powerQuad powerSum
  apply Finset.sum_congr rfl
  intro i _
  simpa only [sub_add_cancel] using abs_rpow_mul_sq (by linarith : 0 < p - 2) (v i)

/-- The power residual decomposes into radial and tangential parts. -/
theorem powerResidual_eq {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerResidual p v h a = powerQuad p v h - 2 * a * powerPair p v h + a ^ 2 * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerResidual, powerQuad, powerPair, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The optimal radial coefficient minimizes the residual. -/
theorem powerResidual_radial {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) :
    powerResidual p v h (radialCoefficient p v h) =
      powerQuad p v h - powerPair p v h ^ 2 / powerSum p v := by
  rw [powerResidual_eq hp, radialCoefficient]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The residual at the optimal coefficient is minimal. -/
theorem powerResidual_min {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    powerResidual p v h (radialCoefficient p v h) ≤ powerResidual p v h a := by
  have hS := powerSum_pos (by linarith : 0 < p) hv
  rw [powerResidual_radial hp v h hv, powerResidual_eq hp]
  have hn := mul_nonneg hS.le (sq_nonneg (a - powerPair p v h / powerSum p v))
  have hmul : powerSum p v * (powerPair p v h / powerSum p v) = powerPair p v h :=
    mul_div_cancel₀ _ hS.ne'
  have hmul2 : powerSum p v * (powerPair p v h / powerSum p v) ^ 2 =
      powerPair p v h ^ 2 / powerSum p v := by field_simp
  nlinarith [congrArg (fun x : ℝ ↦ a * x) hmul]

/-- The power residual is nonneg. -/
theorem powerResidual_nonneg (p : ℝ) (v h : ι → ℝ) (a : ℝ) : 0 ≤ powerResidual p v h a :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg (v i)) (p - 2)) (sq_nonneg (h i - a * v i))

/-- The norm Hessian is nonneg for `p ≥ 1`. -/
theorem normHessian_nonneg {p : ℝ} (hp : 1 ≤ p) (v h : ι → ℝ) : 0 ≤ normHessian p v h :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (Real.rpow_nonneg (powerSum_nonneg p v) _))
    (powerResidual_nonneg p v h _)

/-- The norm Hessian is bounded by the power residual. -/
theorem normHessian_le_residual {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v h ≤ (p - 1) * powerSum p v ^ (1 / p - 1) * powerResidual p v h a := by
  exact mul_le_mul_of_nonneg_left (powerResidual_min hp v h hv a)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (powerSum_nonneg p v) _))

omit [Fintype ι] in
private theorem hasDerivAt_abs_power_slope {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |x| ^ (p - 2)) x := by
  have hq : 0 < p-2 := by linarith
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ ↦ t⁻¹ • (|0+t|^(p-2)*(0+t)-|0|^(p-2)*0)) =
        (fun t : ℝ ↦ |t|^(p-2)) := by
      funext t
      by_cases ht : t = 0
      · simp [ht,Real.zero_rpow hq.ne']
      · simp only [zero_add,mul_zero,sub_zero,smul_eq_mul]
        field_simp
    rw [he]
    have hc : ContinuousAt (fun t : ℝ ↦ |t|^(p-2)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have h := ((hasDerivAt_abs hx).rpow_const (p := p-2)
      (Or.inl (abs_pos.mpr hx).ne')).mul (hasDerivAt_id x)
    have he : |x|^(p-2-1)*|x| = |x|^(p-2) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx).ne']
      congr 1
      ring
    have hsign : (SignType.sign x : ℝ)*x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [hn, abs_of_neg hn]
      · simp [hp, abs_of_pos hp]
    have hd : ((SignType.sign x : ℝ)*(p-2)*|x|^(p-2-1))*x+|x|^(p-2)*1 =
        (p-1)*|x|^(p-2) := by
      calc
        _ = (p-2)*(|x|^(p-2-1)*((SignType.sign x : ℝ)*x))+|x|^(p-2) := by ring
        _ = (p-1)*|x|^(p-2) := by rw [hsign,he]; ring
    convert! h using 1
    simpa only [id_eq] using hd.symm


/-- Differentiability of the power sum along a line. -/
theorem hasDerivAt_powerSum_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerSum p (v + s • h))
      (p * powerPair p (v + t • h) h) t := by
  have hi (i : ι) : HasDerivAt (fun s : ℝ ↦ |v i + s * h i| ^ p)
      (p * |v i + t * h i| ^ (p - 2) * (v i + t * h i) * h i) t := by
    simpa only [one_mul, id_eq, Function.comp_def] using
      (hasDerivAt_abs_rpow _ hp).comp t (((hasDerivAt_id t).mul_const (h i)).const_add (v i))
  simpa only [powerSum, powerPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the first-order form along a line. -/
theorem hasDerivAt_powerPair_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerPair p (v + s • h) h)
      ((p - 1) * powerQuad p (v + t • h) h) t := by
  have hi (i : ι) := ((hasDerivAt_abs_power_slope hp (v i + t * h i)).comp t
    (((hasDerivAt_id t).mul_const (h i)).const_add (v i))).mul_const (h i)
  simpa only [powerPair, powerQuad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    pow_two, mul_assoc, Function.comp_def, id_eq, one_mul] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the `p`-norm along a line. -/
theorem hasDerivAt_lpNorm_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ lpNorm p (v + s • h)) (normSlope p (v + t • h) h) t := by
  have hp0 := zero_lt_one.trans hp
  have hh := (hasDerivAt_powerSum_line hp v h t).rpow_const (p := 1 / p)
    (Or.inl (powerSum_pos hp0 hv).ne')
  have he : p * powerPair p (v + t • h) h * (1 / p) * powerSum p (v + t • h) ^ (1 / p - 1) =
      normSlope p (v + t • h) h := by
    unfold normSlope
    field_simp
  convert hh using 1
  · rfl
  · exact he.symm

/-- Differentiability of the norm slope along a line. -/
theorem hasDerivAt_normSlope_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ normSlope p (v + s • h) h) (normHessian p (v + t • h) h) t := by
  have hp0 : 0 < p := by linarith
  have hS := powerSum_pos hp0 hv
  have hh := ((hasDerivAt_powerSum_line (by linarith) v h t).rpow_const (p := 1 / p - 1)
    (Or.inl hS.ne')).mul (hasDerivAt_powerPair_line hp v h t)
  have hpow : powerSum p (v + t • h) ^ (1 / p - 1 - 1) =
      powerSum p (v + t • h) ^ (1 / p - 1) / powerSum p (v + t • h) := by
    rw [Real.rpow_sub hS, Real.rpow_one]
  have he : (p * powerPair p (v + t • h) h * (1 / p - 1) *
      powerSum p (v + t • h) ^ (1 / p - 1 - 1)) * powerPair p (v + t • h) h +
      powerSum p (v + t • h) ^ (1 / p - 1) * ((p - 1) * powerQuad p (v + t • h) h) =
        normHessian p (v + t • h) h := by
    rw [normHessian, powerResidual_radial (by linarith) _ _ hv, hpow]
    field_simp
    ring
  rwa [he] at hh

/-- The first-order form with a radial correction. -/
theorem powerPair_sub_smul {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerPair p v (h - a • v) = powerPair p v h - a * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerPair, powerQuad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The norm Hessian with a radial correction. -/
theorem normHessian_sub_smul {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v (h - a • v) = normHessian p v h := by
  simp only [normHessian, powerResidual_radial hp v _ hv, powerPair_sub_smul hp]
  congr 1
  have hquad : powerQuad p v (h - a • v) = powerResidual p v h a := rfl
  rw [hquad, powerResidual_eq hp]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The `(p-1)/p`-th power of the power sum root. -/
theorem powerSum_root_pred {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v ^ (1 / p - 1) = (lpNorm p v ^ (p - 1))⁻¹ := by
  rw [powerSum_eq_lpNorm_rpow hp, ← Real.rpow_mul (lpNorm_nonneg p v),
    show p * (1 / p - 1) = -(p - 1) by field_simp; ring,
    Real.rpow_neg (lpNorm_nonneg p v)]

/-- The norm Hessian as a ratio of quadratic form to power sum. -/
theorem normHessian_eq_div {p : ℝ} (hp : 0 < p) (v h : ι → ℝ) :
    normHessian p v h = (p - 1) / lpNorm p v ^ (p - 1) *
      powerResidual p v h (radialCoefficient p v h) := by
  rw [normHessian, powerSum_root_pred hp]
  rfl

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction
theorem totalTriple_eq (X : Triple) : totalTriple X = X 0 + X 1 + X 2 := by
  simp [totalTriple, Fin.sum_univ_three]
/-- The deficit expressed in terms of power sums. -/
theorem tripleDeficit_eq_sums (p K : ℝ) (X : Triple) :
    tripleDeficit p K X = (2 * K - 1) * (∑ j, lpNorm p (X j)) +
      lpNorm p (totalTriple X) - K * (∑ j, lpNorm p (pairTriple X j)) := by
  simp only [tripleDeficit, hlawkaDeficit, totalTriple_eq, pairTriple, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The total of a linearly perturbed triple. -/
theorem totalTriple_add_smul (X Z : Triple) (t : ℝ) :
    totalTriple (X + t • Z) = totalTriple X + t • totalTriple Z := by
  simp [totalTriple, Finset.sum_add_distrib, Finset.smul_sum]

/-- The pairs of a linearly perturbed triple. -/
theorem pairTriple_add_smul (X Z : Triple) (t : ℝ) :
    pairTriple (X + t • Z) = pairTriple X + t • pairTriple Z := by
  ext j i
  fin_cases j <;> simp [pairTriple] <;> ring

/-- Differentiability of the deficit along a line. -/
theorem hasDerivAt_tripleDeficit_line {p : ℝ} (hp : 1 < p) (K : ℝ) (X Z : Triple) (t : ℝ)
    (hcol0 : ∀ j, (X + t • Z) j ≠ 0)
    (htotal0 : totalTriple (X + t • Z) ≠ 0)
    (hpair0 : ∀ j, pairTriple (X + t • Z) j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ tripleDeficit p K (X + s • Z))
      (deficitSlope p K (X + t • Z) Z) t := by
  have hcol (j : Fin 3) := hasDerivAt_lpNorm_line hp (X j) (Z j) t
    (hcol0 j)
  have htotal := hasDerivAt_lpNorm_line hp (totalTriple X) (totalTriple Z) t
    (by rw [← totalTriple_add_smul]; exact htotal0)
  have hpair (j : Fin 3) := hasDerivAt_lpNorm_line hp (pairTriple X j) (pairTriple Z j) t
    (by change (pairTriple X + t • pairTriple Z) j ≠ 0
        rw [← pairTriple_add_smul]; exact hpair0 j)
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcol j)).const_mul (2 * K - 1)).add
    htotal).sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hpair j)).const_mul K)
  convert! h using 1 <;>
    simp only [tripleDeficit_eq_sums, deficitSlope, totalTriple_add_smul, pairTriple_add_smul,
      Pi.add_apply, Pi.smul_apply]
  rfl

/-- Differentiability of the deficit slope along a line. -/
theorem hasDerivAt_deficitSlope_line {p : ℝ} (hp : 2 < p) (K : ℝ) (X Z : Triple) (t : ℝ)
    (hcol0 : ∀ j, (X + t • Z) j ≠ 0)
    (htotal0 : totalTriple (X + t • Z) ≠ 0)
    (hpair0 : ∀ j, pairTriple (X + t • Z) j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ deficitSlope p K (X + s • Z) Z)
      (deficitHessian p K (X + t • Z) Z) t := by
  have hcol (j : Fin 3) := hasDerivAt_normSlope_line hp (X j) (Z j) t
    (hcol0 j)
  have htotal := hasDerivAt_normSlope_line hp (totalTriple X) (totalTriple Z) t
    (by rw [← totalTriple_add_smul]; exact htotal0)
  have hpair (j : Fin 3) := hasDerivAt_normSlope_line hp (pairTriple X j) (pairTriple Z j) t
    (by change (pairTriple X + t • pairTriple Z) j ≠ 0
        rw [← pairTriple_add_smul]; exact hpair0 j)
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcol j)).const_mul (2 * K - 1)).add
    htotal).sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hpair j)).const_mul K)
  convert! h using 1 <;>
    simp only [deficitSlope, deficitHessian, totalTriple_add_smul, pairTriple_add_smul,
      Pi.add_apply, Pi.smul_apply]
  rfl

/-- Continuity of the deficit functional. -/
theorem continuous_tripleDeficit {p : ℝ} (hp : 0 < p) (K : ℝ) :
    Continuous (tripleDeficit p K) := by
  have hc (j : Fin 3) : Continuous (fun X : Triple ↦ lpNorm p (X j)) :=
    (continuous_lpNorm hp).comp (continuous_apply j)
  have ht : Continuous (fun X : Triple ↦ lpNorm p (X 0 + X 1 + X 2)) :=
    (continuous_lpNorm hp).comp
      (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
  have hpairs (j k : Fin 3) : Continuous (fun X : Triple ↦ lpNorm p (X j + X k)) :=
    (continuous_lpNorm hp).comp ((continuous_apply j).add (continuous_apply k))
  exact ((continuous_const.mul (((hc 0).add (hc 1)).add (hc 2))).add ht).sub
    (continuous_const.mul (((hpairs 0 1).add (hpairs 0 2)).add (hpairs 1 2)))
end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate

noncomputable def crossSquare (p : ℝ) (v z : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  |v i|^(p-2)*|v j|^(p-2)*(v i*z j-v j*z i)^2

noncomputable def crossSum (p : ℝ) (v z : Fin 3 → ℝ) : ℝ :=
  crossSquare p v z 0 1+crossSquare p v z 0 2+crossSquare p v z 1 2

theorem crossSum_eq {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) :
    crossSum p v z = powerSum p v*powerQuad p v z-powerPair p v z^2 := by
  rw [← powerQuad_self hp v]
  simp only [crossSum,crossSquare,powerQuad,powerPair,Fin.sum_univ_three]
  ring

theorem normHessian_cross {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) (hv : v ≠ 0) :
    normHessian p v z = (p-1)*(crossSum p v z / powerSum p v^(2-1/p)) := by
  have hs := powerSum_pos (by linarith only [hp] : 0 < p) hv
  have hres : powerResidual p v z (radialCoefficient p v z) = crossSum p v z/powerSum p v := by
    rw [powerResidual_radial hp v z hv,crossSum_eq hp]
    field_simp [hs.ne']
  rw [normHessian,hres]
  have hpow : powerSum p v^(1/p-1) / powerSum p v = 1 / powerSum p v^(2-1/p) := by
    calc
      _ = powerSum p v^(1/p-1-1) := by rw [Real.rpow_sub hs (1/p-1) 1,Real.rpow_one]
      _ = powerSum p v^(-(2-1/p)) := by congr 1; ring
      _ = _ := by simp only [Real.rpow_neg hs.le,one_div]
  calc
    _ = (p-1)*(crossSum p v z*(powerSum p v^(1/p-1)/powerSum p v)) := by ring
    _ = _ := by rw [hpow]; ring

theorem square_lower {e a b : ℝ} (he : 0 < e) :
    (1-e)*a^2 - (1/e-1)*b^2 ≤ (a+b)^2 := by
  refine le_of_sub_nonneg ?_
  apply nonneg_of_mul_nonneg_left _ he
  calc
    _ = (e*a+b)^2 := by field_simp [he.ne']; ring
    _ ≥ 0 := sq_nonneg _

theorem square_upper {e a b : ℝ} (he : 0 < e) :
    (a+b)^2 ≤ (1+e)*a^2+(1+1/e)*b^2 := by
  refine le_of_sub_nonneg ?_
  apply nonneg_of_mul_nonneg_left _ he
  calc
    _ = (e*a-b)^2 := by field_simp [he.ne']; ring
    _ ≥ 0 := sq_nonneg _

theorem square_center_error {x y u v rx ry : ℝ}
    (hx : |x| ≤ rx) (hy : |y| ≤ ry) :
    (x*u-y*v)^2 ≤ (rx+ry)*(rx*u^2+ry*v^2) := by
  have hrx : 0 ≤ rx := (abs_nonneg _).trans hx
  have hry : 0 ≤ ry := (abs_nonneg _).trans hy
  have habs : |x*u-y*v| ≤ rx*|u|+ry*|v| := by
    apply (abs_sub_le (x*u) 0 (y*v)).trans
    simp only [sub_zero,zero_sub,abs_neg,abs_mul]
    gcongr
  have hsq := (sq_le_sq₀ (abs_nonneg (x*u-y*v)) (by positivity)).mpr habs
  rw [sq_abs] at hsq
  apply hsq.trans
  apply le_of_sub_nonneg
  calc
    _ = rx*ry*(|u|-|v|)^2 := by
      rw [← sq_abs u,← sq_abs v]
      ring
    _ ≥ 0 := by positivity

end HlawkaSchatten.HessianCertificate
end

section

open scoped BigOperators
open HlawkaSchatten.MatrixCertificate HlawkaSchatten.HessianCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem quadratic_rank_one {n : ℕ} (c : ℝ) (v x : Fin n → ℝ) :
    quadratic (fun i j => c*v i*v j) x=c*(∑ i,v i*x i)^2 := by
  simp only [pow_two,quadratic,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quadratic_rounding_error {n : ℕ} (E : Fin n → Fin n → ℝ)
    (hE : ∀ i j, |E i j|≤1) (x : Fin n → ℝ) :
    -((n:ℝ)*(∑ i,(x i)^2))≤quadratic E x := by
  have point (i j : Fin n) : -(|x i| * |x j|)≤E i j*x i*x j := by
    have e : |E i j*x i*x j|≤|x i| * |x j| := by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg (x i)))
        (abs_nonneg (x j))
    exact (neg_le_neg e).trans (neg_abs_le _)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ) =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j∈Finset.univ) => point i j))
  have G := Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ)
    (fun _ : Fin n => (1:ℝ)) (fun i => |x i|)
  have G' : (∑ i,|x i|)^2≤(n:ℝ)*(∑ i,(x i)^2) := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sq_abs] using G
  calc
    _ ≤ -((∑ i,|x i|)^2) := neg_le_neg G'
    _ = ∑ i,∑ j,-(|x i| * |x j|) := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    _ ≤ quadratic E x := H

theorem integer_padded_quadratic_nonneg {n : ℕ} {scale : ℝ} (hs : 0<scale)
    (M : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℤ)
    (hA : ∀ i j,A i j=A j i) (hRound : ∀ i j,|scale*M i j-(A i j : ℝ)|≤1)
    (hCheck : check n (fun i j => A i j-(if i=j then (n:ℤ) else 0))=true)
    (x : Fin n → ℝ) : 0≤quadratic M x := by
  let B (i j : Fin n) := A i j-(if i=j then (n:ℤ) else 0)
  have hB (i j : Fin n) : B i j=B j i := by
    simp only [B,hA i j]
    by_cases h : i=j
    · subst j; rfl
    · simp only [if_neg h,if_neg (Ne.symm h)]
  have SPD := sound n B hB hCheck x
  have Error := quadratic_rounding_error (fun i j => scale*M i j-(A i j : ℝ)) hRound x
  have hDiag : (∑ i,∑ j, (if i=j then (n:ℝ) else 0)*x i*x j)=(n:ℝ)*(∑ i,(x i)^2) := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSPD : 0≤quadratic (fun i j => (A i j : ℝ)) x-(n:ℝ)*(∑ i,(x i)^2) := by
    unfold quadratic at SPD ⊢
    simp only [B,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,sub_mul,
      Finset.sum_sub_distrib,hDiag] at SPD
    exact SPD
  have hError : -((n:ℝ)*(∑ i,(x i)^2))≤scale*quadratic M x-quadratic (fun i j => (A i j : ℝ)) x := by
    unfold quadratic at Error ⊢
    simp only [sub_mul,Finset.sum_sub_distrib] at Error
    simp only [Finset.mul_sum,mul_assoc] at Error ⊢
    exact Error
  exact nonneg_of_mul_nonneg_right (by linarith only [hSPD,hError]) hs

private theorem split_cross_error {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) :
    ((v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀))^2≤(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2) := by
  have H := square_center_error (u:=z₁) (v:=z₀) h₀ h₁
  rw [show (v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)=(v₀-c₀)*z₁-(v₁-c₁)*z₀ by ring]
  exact H

theorem cross_square_interval_lower {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ ε gain bound : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε) (hε₁ : ε≤1)
    (hb : 0≤bound) (hg : bound≤gain) :
    bound*((1-ε)*(c₀*z₁-c₁*z₀)^2-(1/ε-1)*(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2))≤
      gain*(v₀*z₁-v₁*z₀)^2 := by
  have E := split_cross_error (z₀:=z₀) (z₁:=z₁) h₀ h₁
  have hLoss : 0≤1/ε-1 := sub_nonneg.mpr ((le_div_iff₀ hε).mpr (by simpa using hε₁))
  have Q := square_lower (a:=c₀*z₁-c₁*z₀) (b:=(v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)) hε
  rw [add_sub_cancel] at Q
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ hb
  linarith only [Q,mul_le_mul_of_nonneg_left E hLoss]

theorem cross_square_interval_upper {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ ε gain bound : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε)
    (hg : 0≤gain) (hb : gain≤bound) :
    gain*(v₀*z₁-v₁*z₀)^2≤
      bound*((1+ε)*(c₀*z₁-c₁*z₀)^2+(1+1/ε)*(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2)) := by
  have E := split_cross_error (z₀:=z₀) (z₁:=z₁) h₀ h₁
  have hLoss : 0≤1+1/ε := by positivity
  have Q := square_upper (a:=c₀*z₁-c₁*z₀) (b:=(v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)) hε
  rw [add_sub_cancel] at Q
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hg.trans hb)
  linarith only [Q,mul_le_mul_of_nonneg_left E hLoss]


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (F : ι → RatInterval) : RatInterval :=
  ⟨∑ i,(F i).lo,∑ i,(F i).hi⟩

def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩

end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.mulNonneg (a b : RatInterval) : RatInterval := ⟨a.lo*b.lo,a.hi*b.hi⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

def RatInterval.maximum (a b : RatInterval) : RatInterval :=
  ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

def RatInterval.divPos (a b : RatInterval) : RatInterval :=
  a.mul b.reciprocal

theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MatrixCertificate
  HlawkaSchatten.HessianCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def crossFirst : Fin 3 → Fin 3 := ![0,0,1]
def crossSecond : Fin 3 → Fin 3 := ![1,2,2]

noncomputable def crossGain (p : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  |v (crossFirst i)|^(p-2)*|v (crossSecond i)|^(p-2)/powerSum p v^(2-1/p)

theorem normHessian_crossGain {p : ℝ} {v : Fin 3 → ℝ} (hp : 2<p) (hv : v≠0)
    (z : Fin 3 → ℝ) : normHessian p v z=(p-1)*∑ i,
      crossGain p v i*(v (crossFirst i)*z (crossSecond i)-v (crossSecond i)*z (crossFirst i))^2 := by
  rw [normHessian_cross hp v z hv]
  congr 1
  simp only [crossGain,crossSum,crossSquare,Fin.sum_univ_three,
    show crossFirst 0=0 from rfl,show crossFirst 1=0 from rfl,show crossFirst 2=1 from rfl,
    show crossSecond 0=1 from rfl,show crossSecond 1=2 from rfl,show crossSecond 2=2 from rfl]
  ring

theorem crossGain_in_interval {p : ℝ} {v : Fin 3 → ℝ} (i : Fin 3)
    {weights : Fin 3 → RatInterval} {D : RatInterval}
    (hw : ∀ j,(weights j).Contains (|v j|^(p-2)))
    (hD : D.Contains (powerSum p v^(2-1/p)))
    (hw₀ : ∀ j,0≤(weights j).lo) (hD₀ : 0<D.lo) (hD₁ : 0≤D.reciprocal.lo) :
    (((weights (crossFirst i)).mulNonneg (weights (crossSecond i))).mulNonneg D.reciprocal).Contains
      (crossGain p v i) := by
  unfold crossGain
  apply RatInterval.contains_divNonneg
  · exact RatInterval.contains_mulNonneg (hw _) (hw _) (hw₀ _) (hw₀ _)
  · exact hD
  · exact mul_nonneg (hw₀ _) (hw₀ _)
  · exact hD₀
  · exact hD₁

def rankOne {n : ℕ} (c : ℚ) (f : Fin n → ℚ) (i j : Fin n) : ℚ := c*f i*f j

def crossMatrix {n : ℕ} (negative : Bool) (c₀ c₁ r₀ r₁ ε gain : ℚ)
    (f₀ f₁ : Fin n → ℚ) (i j : Fin n) : ℚ :=
  let phi (k : Fin n) := c₀*f₁ k-c₁*f₀ k
  let nominal := if negative then -gain*(1+ε) else gain*(1-ε)
  let error := if negative then -gain*(1+1/ε)*(r₀+r₁) else -gain*(1/ε-1)*(r₀+r₁)
  rankOne nominal phi i j + rankOne (error*r₀) f₁ i j + rankOne (error*r₁) f₀ i j

theorem quadratic_add {n : ℕ} (A B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadratic (fun i j => A i j+B i j) x=quadratic A x+quadratic B x := by
  simp only [quadratic,add_mul,Finset.sum_add_distrib]

theorem quadratic_rankOne {n : ℕ} (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℝ) :
    quadratic (fun i j => (rankOne a f i j : ℝ)) x=(a:ℝ)*(∑ i,(f i:ℝ)*x i)^2 := by
  simp only [rankOne,Rat.cast_mul]
  exact quadratic_rank_one (a:ℝ) _ x

theorem crossMatrix_eval {n : ℕ} (negative : Bool) (c₀ c₁ r₀ r₁ ε gain : ℚ)
    (f₀ f₁ : Fin n → ℚ) (x : Fin n → ℝ) :
    let z₀ := ∑ k,(f₀ k:ℝ)*x k
    let z₁ := ∑ k,(f₁ k:ℝ)*x k
    quadratic (fun i j => (crossMatrix negative c₀ c₁ r₀ r₁ ε gain f₀ f₁ i j:ℝ)) x =
      if negative then
        -(gain:ℝ)*((1+(ε:ℝ))*((c₀:ℝ)*z₁-(c₁:ℝ)*z₀)^2+
          (1+1/(ε:ℝ))*((r₀:ℝ)+(r₁:ℝ))*((r₀:ℝ)*z₁^2+(r₁:ℝ)*z₀^2))
      else
        (gain:ℝ)*((1-(ε:ℝ))*((c₀:ℝ)*z₁-(c₁:ℝ)*z₀)^2-
          (1/(ε:ℝ)-1)*((r₀:ℝ)+(r₁:ℝ))*((r₀:ℝ)*z₁^2+(r₁:ℝ)*z₀^2)) := by
  dsimp only
  have H : (∑ k, (↑(c₀*f₁ k-c₁*f₀ k):ℝ)*x k)=
      (c₀:ℝ)*(∑ k,(f₁ k:ℝ)*x k)-(c₁:ℝ)*(∑ k,(f₀ k:ℝ)*x k) := by
    simp only [Rat.cast_sub,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  simp only [Rat.cast_sub,Rat.cast_mul] at H
  cases negative <;> simp only [crossMatrix,Rat.cast_add,quadratic_add,quadratic_rankOne,H,
    Bool.false_eq_true,if_false,if_true,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_neg] <;> ring

theorem crossMatrix_lower_bound {n : ℕ} {negative : Bool} {c₀ c₁ r₀ r₁ ε bound : ℚ}
    {v₀ v₁ gain : ℝ} (f₀ f₁ : Fin n → ℚ) (x : Fin n → ℝ)
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε) (hε₁ : ε≤1)
    (hgain : 0≤gain) (hbound : 0≤bound)
    (hg : if negative then gain≤bound else (bound:ℝ)≤gain) :
    quadratic (fun i j => (crossMatrix negative c₀ c₁ r₀ r₁ ε bound f₀ f₁ i j : ℝ)) x ≤
      (if negative then -gain else gain)*
        (v₀*(∑ k,(f₁ k:ℝ)*x k)-v₁*(∑ k,(f₀ k:ℝ)*x k))^2 := by
  have hε' : (0:ℝ)<ε := by exact_mod_cast hε
  have hε₁' : (ε:ℝ)≤1 := by exact_mod_cast hε₁
  have hb' : (0:ℝ)≤bound := by exact_mod_cast hbound
  rw [crossMatrix_eval]
  cases negative
  · exact cross_square_interval_lower h₀ h₁ hε' hε₁' hb' hg
  · simpa only [neg_mul,if_true] using neg_le_neg (cross_square_interval_upper h₀ h₁ hε' hgain hg
       (z₀:=∑ k,(f₀ k:ℝ)*x k) (z₁:=∑ k,(f₁ k:ℝ)*x k))


end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure EndpointPowers where
  lower : ℕ × ℕ
  upper : ℕ × ℕ

def EndpointPowers.range (e : EndpointPowers) (a : RatInterval) : RatInterval :=
  ⟨(powerIntervalFromScaled a.lo e.lower).values.lo,(powerIntervalFromScaled a.hi e.upper).values.hi⟩

def EndpointPowers.Valid (e : EndpointPowers) (a ex : RatInterval) : Prop :=
  0≤a.lo ∧ 0<ex.lo ∧ (powerIntervalFromScaled a.lo e.lower).Valid a.lo ex.lo ex.hi ∧
    (powerIntervalFromScaled a.hi e.upper).Valid a.hi ex.lo ex.hi

instance endpointPowersValidDecidable (e : EndpointPowers) (a ex : RatInterval) : Decidable (e.Valid a ex) := by
  unfold EndpointPowers.Valid
  infer_instance

theorem EndpointPowers.sound {e : EndpointPowers} {a ex : RatInterval} {x q : ℝ}
    (h : e.Valid a ex) (hx : a.Contains x) (hq : ex.Contains q) :
    (e.range a).Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq h.1 h.2.1 h.2.2.1 h.2.2.2

structure BlockPowers where
  momentPowers : Fin 3 → EndpointPowers
  weightPowers : Fin 3 → EndpointPowers
  denominatorPower : EndpointPowers

def BlockPowers.momentRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  (b.momentPowers j).range (x j).absolute

def BlockPowers.weightRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  (b.weightPowers j).range (x j).absolute

def BlockPowers.massRange (b : BlockPowers) (x : Fin 3 → RatInterval) : RatInterval :=
  ((b.momentRange x 0).add (b.momentRange x 1)).add (b.momentRange x 2)

def BlockPowers.denominatorRange (b : BlockPowers) (x : Fin 3 → RatInterval) : RatInterval :=
  b.denominatorPower.range (b.massRange x)

def weightExponent (p : RatInterval) : RatInterval := p.sub (RatInterval.point 2)
def denExponent (p : RatInterval) : RatInterval := (RatInterval.point 2).sub p.reciprocal

def BlockPowers.Valid (b : BlockPowers) (x : Fin 3 → RatInterval) (p : RatInterval) : Prop :=
  (∀ j, (b.momentPowers j).Valid (x j).absolute p ∧
    (b.weightPowers j).Valid (x j).absolute (weightExponent p)) ∧
  b.denominatorPower.Valid (b.massRange x) (denExponent p) ∧
  0 < (b.denominatorRange x).lo ∧ 0 ≤ (b.denominatorRange x).reciprocal.lo

instance blockPowersValidDecidable (b : BlockPowers) (x : Fin 3 → RatInterval) (p : RatInterval) : Decidable (b.Valid x p) := by
  unfold BlockPowers.Valid
  infer_instance

theorem BlockPowers.weight_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (j : Fin 3) : (b.weightRange x j).Contains (|v j|^(p-2)) := by
  apply EndpointPowers.sound (hb.1 j).2 (RatInterval.contains_absolute (hx j))
  exact RatInterval.contains_sub hp (RatInterval.point_contains 2)

theorem BlockPowers.denominator_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (hP : 0<P.lo) : (b.denominatorRange x).Contains (powerSum p v^(2-1/p)) := by
  have H (j : Fin 3) : (b.momentRange x j).Contains (|v j|^p) :=
    EndpointPowers.sound (hb.1 j).1 (RatInterval.contains_absolute (hx j)) hp
  have hm : (b.massRange x).Contains (powerSum p v) := by
    simp only [powerSum,Fin.sum_univ_three]
    exact RatInterval.contains_add (RatInterval.contains_add (H 0) (H 1)) (H 2)
  exact EndpointPowers.sound hb.2.1 hm
    (RatInterval.contains_sub (RatInterval.point_contains 2) (RatInterval.contains_reciprocal hp hP))

def BlockPowers.gainRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  ((b.weightRange x (crossFirst j)).mulNonneg (b.weightRange x (crossSecond j))).mulNonneg
    (b.denominatorRange x).reciprocal

theorem BlockPowers.gain_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (hP : 0<P.lo) (j : Fin 3) :
    (b.gainRange x j).Contains (crossGain p v j) := by
  apply crossGain_in_interval j (b.weight_contains hb hx hp) (b.denominator_contains hb hx hp hP)
  · intro i
    change 0≤((powerIntervalFromScaled (x i).absolute.lo (b.weightPowers i).lower).values.lo)
    change 0≤((b.weightPowers i).lower.1:ℚ)/packedPowerScale
    positivity
  · exact hb.2.2.1
  · exact hb.2.2.2

theorem BlockPowers.gain_lo_nonneg {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    (hb : b.Valid x P) (j : Fin 3) : 0≤(b.gainRange x j).lo := by
  have h (i : Fin 3) : 0≤(b.weightRange x i).lo := by
    change 0≤((b.weightPowers i).lower.1:ℚ)/packedPowerScale
    positivity
  exact mul_nonneg (mul_nonneg (h _) (h _)) hb.2.2.2


end HlawkaSchatten.MiddlePrimal
end

section

/- The cyclic-vector norm identities and permutation average are adapted from
   Ezzeri Esa, bwdaugherty and Yuxuan Xu's Apache-2.0 Hlawka-Schatten proofs. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set
open scoped BigOperators

set_option autoImplicit false

namespace HlawkaSchatten.MiddlePrimal

/-- Permute both row and column indices of a triple. -/
def conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) : Triple :=
  fun j i ↦ X (e j) (e i)

private def permutations : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

private theorem tripleDeficit_conjugate_six (p K : ℝ) (X : Triple) (k : Fin 6) :
    tripleDeficit p K (conjugate (permutations k) X) = tripleDeficit p K X := by
  have he (e : Equiv.Perm (Fin 3)) :
      tripleDeficit p K (conjugate e X) = hlawkaDeficit p K (X (e 0)) (X (e 1)) (X (e 2)) := by
    have hsum (u v : Fin 3 → ℝ) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
    change hlawkaDeficit p K (X (e 0) ∘ e) (X (e 1) ∘ e) (X (e 2) ∘ e) = _
    simp only [hlawkaDeficit, hsum, lpNorm_comp_equiv]
  rw [he]
  fin_cases k <;> simp [permutations, tripleDeficit, hlawkaDeficit, Equiv.swap_apply_def,
    add_comm, add_left_comm, add_assoc]

/-- The orbit average over the six simultaneous row-and-column permutations. -/
noncomputable def orbitAverage (X : Triple) : Triple :=
  ∑ k : Fin 6, (1 / 6 : ℝ) • conjugate (permutations k) X

/-- The average diagonal entry of a triple. -/
noncomputable def averageDiagonal (X : Triple) : ℝ := (X 0 0 + X 1 1 + X 2 2) / 3

/-- The average off-diagonal entry of a triple. -/
noncomputable def averageOffDiagonal (X : Triple) : ℝ :=
  (X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) / 6

/-- The orbit average is constant on diagonal and off-diagonal entries. -/
theorem orbitAverage_apply (X : Triple) (j i : Fin 3) :
    orbitAverage X j i = if i = j then averageDiagonal X else averageOffDiagonal X := by
  fin_cases j <;> fin_cases i <;>
    norm_num [orbitAverage, permutations, conjugate, Fin.sum_univ_succ, Equiv.swap_apply_def,
      averageDiagonal, averageOffDiagonal, Fin.ext_iff] <;> ring!

def ClosedCyclicBox (ell u v w : ℝ) (X : Triple) : Prop :=
  ∀ i j, if i=j then -u≤X i j ∧ X i j≤ -ell else v≤X i j ∧ X i j≤w

def TransverseDirection (Z : Triple) : Prop :=
  averageDiagonal Z=0 ∧ averageOffDiagonal Z=0

private theorem average_mem_box {ell u v w : ℝ} {X : Triple} (h : ClosedCyclicBox ell u v w X) :
    ClosedCyclicBox ell u v w (orbitAverage X) := by
  have d0 := h 0 0; have d1 := h 1 1; have d2 := h 2 2
  have a01 := h 0 1; have a02 := h 0 2; have a10 := h 1 0
  have a12 := h 1 2; have a20 := h 2 0; have a21 := h 2 1
  norm_num [Fin.ext_iff] at d0 d1 d2 a01 a02 a10 a12 a20 a21
  intro i j
  by_cases H : i=j
  · simp only [orbitAverage_apply,if_pos H,if_pos H.symm,averageDiagonal]
    constructor <;> linarith only [d0.1,d0.2,d1.1,d1.2,d2.1,d2.2]
  · simp only [orbitAverage_apply,if_neg H,if_neg (Ne.symm H),averageOffDiagonal]
    constructor <;> linarith only [a01.1,a02.1,a10.1,a12.1,a20.1,a21.1,
      a01.2,a02.2,a10.2,a12.2,a20.2,a21.2]

private theorem direction_from_average (X : Triple) : TransverseDirection (X-orbitAverage X) := by
  have off (i j : Fin 3) (h : j≠i) : orbitAverage X i j=averageOffDiagonal X := by
    rw [orbitAverage_apply,if_neg h]
  have diag (i : Fin 3) : orbitAverage X i i=averageDiagonal X := by
    rw [orbitAverage_apply,if_pos rfl]
  constructor
  · simp only [averageDiagonal,Pi.sub_apply,diag]; ring
  · simp only [averageOffDiagonal,Pi.sub_apply,off 0 1 (by decide),
      off 0 2 (by decide),off 1 0 (by decide),off 1 2 (by decide),off 2 0 (by decide),
      off 2 1 (by decide)]
    ring

private theorem box_nonzero {ell u v w : ℝ} (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {Y : Triple} (hY : ClosedCyclicBox ell u v w Y) :
    (∀ j,Y j≠0) ∧ totalTriple Y≠0 ∧ (∀ j,pairTriple Y j≠0) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have H : -u≤Y i i ∧ Y i i≤ -ell := by
      simpa only [if_pos (show i=i from rfl),if_true] using hY i i
    have hi' : Y i i=0 := congrFun hi i
    linarith only [hi',H.2,hEll]
  · intro h
    have H := congrFun h 0
    have h0 := hY 0 0; have h1 := hY 1 0; have h2 := hY 2 0
    norm_num [Fin.ext_iff] at h0 h1 h2
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] at H
    change Y 0 0+Y 1 0+Y 2 0=0 at H
    linarith only [H,h0.1,h1.1,h2.1,hu]
  · intro i hi
    have H := congrFun hi i
    have h01 := hY 0 1; have h02 := hY 0 2; have h10 := hY 1 0
    have h12 := hY 1 2; have h20 := hY 2 0; have h21 := hY 2 1
    norm_num [Fin.ext_iff] at h01 h02 h10 h12 h20 h21
    fin_cases i
    · change Y 1 0+Y 2 0=0 at H; linarith only [H,h10.1,h20.1,hv]
    · change Y 0 1+Y 2 1=0 at H; linarith only [H,h01.1,h21.1,hv]
    · change Y 0 2+Y 1 2=0 at H; linarith only [H,h02.1,h12.1,hv]

private theorem box_line {ell u v w : ℝ} {Y X : Triple}
    (hY : ClosedCyclicBox ell u v w Y) (hX : ClosedCyclicBox ell u v w X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ClosedCyclicBox ell u v w (Y+t • (X-Y)) := by
  intro i j
  have HY := hY i j
  have HX := hX i j
  have comb : (Y+t • (X-Y)) i j=(1-t)*Y i j+t*X i j := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]; ring
  rw [comb]
  have aux {b c : ℝ} (hy : b≤Y i j ∧ Y i j≤c) (hx : b≤X i j ∧ X i j≤c) :
      b≤(1-t)*Y i j+t*X i j ∧ (1-t)*Y i j+t*X i j≤c := by
    have h := sub_nonneg.mpr ht.2
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hy.1 h,mul_le_mul_of_nonneg_left hx.1 ht.1],
      by linarith only [mul_le_mul_of_nonneg_left hy.2 h,mul_le_mul_of_nonneg_left hx.2 ht.1]⟩
  split_ifs at HY HX ⊢ <;> exact aux HY HX

private theorem normSlope_add (p : ℝ) (v x y : Fin 3 → ℝ) :
    normSlope p v (x+y)=normSlope p v x+normSlope p v y := by
  simp only [normSlope,powerPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem normSlope_smul (p t : ℝ) (v x : Fin 3 → ℝ) :
    normSlope p v (t • x)=t*normSlope p v x := by
  unfold normSlope powerPair
  have H : (∑ i, |v i|^(p-2)*v i*(t • x) i)=t*(∑ i, |v i|^(p-2)*v i*x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [H]
  ring

private noncomputable def slopeLinear (p K : ℝ) (Y : Triple) : Triple →ₗ[ℝ] ℝ where
  toFun := deficitSlope p K Y
  map_add' Z W := by
    have pair : pairTriple (Z+W)=pairTriple Z+pairTriple W := by
      simpa only [one_smul] using HlawkaSchatten.DiagonalRealBundle.pairTriple_add_smul Z W 1
    have total : totalTriple (Z+W)=totalTriple Z+totalTriple W := by
      simpa only [one_smul] using HlawkaSchatten.DiagonalRealBundle.totalTriple_add_smul Z W 1
    simp only [deficitSlope,pair,total,Pi.add_apply,normSlope_add,Finset.sum_add_distrib]
    ring
  map_smul' t Z := by
    have pair : pairTriple (t • Z)=t • pairTriple Z := by
      ext i j
      fin_cases i <;> simp [pairTriple,mul_add]
    have total : totalTriple (t • Z)=t • totalTriple Z := by
      simp only [totalTriple,Pi.smul_apply,Finset.smul_sum]
    simp only [deficitSlope,pair,total,Pi.smul_apply,normSlope_smul,←Finset.mul_sum,
      RingHom.id_apply,smul_eq_mul]
    ring

private theorem stationary_average {p K ell u v w : ℝ} (hp : 1<p) (hEll : 0<ell)
    (hv : 0<v) (hu : u<2*v) {X Z : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hZ : TransverseDirection Z) : deficitSlope p K (orbitAverage X) Z=0 := by
  let Y := orbitAverage X
  have hNon := box_nonzero hEll hv hu (average_mem_box hX)
  have derivative (W : Triple) : HasDerivAt (fun s : ℝ => tripleDeficit p K (Y+s • W))
      (deficitSlope p K Y W) 0 := by
    have H := HlawkaSchatten.DiagonalRealBundle.hasDerivAt_tripleDeficit_line hp K Y W 0
    simpa using H (by simpa using hNon.1) (by simpa using hNon.2.1) (by simpa using hNon.2.2)
  have hSym (k : Fin 6) : deficitSlope p K Y (conjugate (permutations k) Z)=deficitSlope p K Y Z := by
    let e := permutations k
    have hY : conjugate e Y=Y := by
      ext i j
      change orbitAverage X (e i) (e j)=orbitAverage X i j
      simp only [orbitAverage_apply,e.injective.eq_iff]
    have hF : (fun t : ℝ => tripleDeficit p K (Y+t • conjugate e Z))=
        (fun t : ℝ => tripleDeficit p K (Y+t • Z)) := by
      funext t
      have eq : conjugate e (Y+t • Z)=Y+t • conjugate e Z := by
        have R : conjugate e (Y+t • Z)=conjugate e Y+t • conjugate e Z := rfl
        simpa only [hY] using R
      rw [←eq]
      exact tripleDeficit_conjugate_six p K (Y+t • Z) k
    have H := derivative (conjugate e Z)
    rw [hF] at H
    exact H.unique (derivative Z)
  have hAvg : orbitAverage Z=0 := by
    ext i j
    rw [orbitAverage_apply,hZ.1,hZ.2]
    simp
  have hF (k : Fin 6) : slopeLinear p K Y (conjugate (permutations k) Z)=slopeLinear p K Y Z := hSym k
  have h := congrArg (slopeLinear p K Y) hAvg
  simp only [orbitAverage,map_sum,LinearMap.map_smul,hF,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,map_zero,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat] at h
  change deficitSlope p K Y Z=0
  change 6*(1/6*deficitSlope p K Y Z)=0 at h
  linarith only [h]

/-- The deficit and its slope along the segment from the cyclic orbit average. -/
theorem orbit_line_derivatives {p K ell u v w : ℝ} (hp : 2<p)
    (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X) :
    let Y := orbitAverage X
    let Z := X-Y
    let f := fun t : ℝ ↦ tripleDeficit p K (Y+t • Z)
    let g := fun t : ℝ ↦ deficitSlope p K (Y+t • Z) Z
    f 0=tripleDeficit p K Y ∧ g 0=0 ∧ f 1=tripleDeficit p K X ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧
      HasDerivAt g (deficitHessian p K (Y+t • Z) Z) t := by
  dsimp only
  have hp1 : 1<p := by linarith only [hp]
  have hX' : orbitAverage X+(X-orbitAverage X)=X := by abel
  refine ⟨?_,?_,by simpa only [one_smul,hX'],?_⟩
  · simp only [zero_smul,add_zero]
  · simpa only [zero_smul,add_zero] using stationary_average (K:=K) hp1
      hEll hv hu hX (direction_from_average X)
  · intro t ht
    have htBox := box_line (average_mem_box hX) hX ht
    obtain ⟨a,b,c⟩ := box_nonzero hEll hv hu htBox
    exact ⟨HlawkaSchatten.DiagonalRealBundle.hasDerivAt_tripleDeficit_line
      hp1 K (orbitAverage X) (X-orbitAverage X) t a b c,
      HlawkaSchatten.DiagonalRealBundle.hasDerivAt_deficitSlope_line
      hp K (orbitAverage X) (X-orbitAverage X) t a b c⟩

theorem transverse_orbit_difference (X : Triple) : TransverseDirection (X-orbitAverage X) :=
  direction_from_average X

theorem orbit_line_mem_box {ell u v w : ℝ} {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ClosedCyclicBox ell u v w (orbitAverage X+t • (X-orbitAverage X)) :=
  box_line (average_mem_box hX) hX ht


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def transverseCoordinates (Z : Triple) : Fin 7 → ℝ :=
  ![Z 0 0,Z 1 1,Z 0 1,Z 0 2,Z 1 0,Z 1 2,Z 2 0]

private def entryForm (i j : Fin 3) (k : Fin 7) : ℚ :=
  let e (l : Fin 7) := if k.val=l.val then (1:ℚ) else 0
  let off := -e 2-e 3-e 4-e 5-e 6
  ![![e 0,e 2,e 3],![e 4,e 1,e 5],![e 6,off,-e 0-e 1]] i j

theorem transverse_entry_eq {Z : Triple} (hZ : TransverseDirection Z) (i j : Fin 3) :
    Z i j=∑ k,(entryForm i j k : ℝ)*transverseCoordinates Z k := by
  have hd := hZ.1
  have ho := hZ.2
  unfold averageDiagonal at hd
  unfold averageOffDiagonal at ho
  simp only [Fin.sum_univ_succ,Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> norm_num [entryForm,transverseCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Matrix.head_cons,Matrix.tail_cons] <;>
    first | rfl | change Z 2 1 = _; linarith only [ho] | change Z 2 2 = _; linarith only [hd]

def blockRows (X : Triple) : Fin 7 → Fin 3 → ℝ :=
  ![X 0,X 1,X 0+X 1,X 2,X 0+X 2,X 1+X 2,totalTriple X]

def blockRowForm (r : Fin 7) (j : Fin 3) (k : Fin 7) : ℚ :=
   let a := entryForm 0 j k
   let b := entryForm 1 j k
   let c := entryForm 2 j k
   ![a,b,a+b,c,a+c,b+c,a+b+c] r

theorem transverse_block_eq {Z : Triple} (hZ : TransverseDirection Z) (r : Fin 7) (j : Fin 3) :
    blockRows Z r j=∑ k,(blockRowForm r j k : ℝ)*transverseCoordinates Z k := by
  have H (i : Fin 3) := transverse_entry_eq hZ i j
  fin_cases r <;> simp [blockRows,blockRowForm,Matrix.vecHead,Matrix.vecTail,
    HlawkaSchatten.DiagonalRealBundle.totalTriple_eq,Pi.add_apply,Rat.cast_add,add_mul,
    Finset.sum_add_distrib,←H]

theorem block_rows_not_zero {ell u v w : ℝ} (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {Y : Triple} (hY : ClosedCyclicBox ell u v w Y) (r : Fin 7) : blockRows Y r≠0 := by
  have d (i : Fin 3) : Y i i≤ -ell := by
    have H : -u≤Y i i ∧ Y i i≤ -ell := by simpa only [if_pos (show i=i from rfl),if_true] using hY i i
    exact H.2
  have off (i j : Fin 3) (hn : i≠j) : v≤Y i j := by
    have H : v≤Y i j ∧ Y i j≤w := by simpa only [if_neg hn] using hY i j
    exact H.1
  have diag : -u≤Y 0 0 := by
    have H : -u≤Y 0 0 ∧ Y 0 0≤ -ell := by simpa using hY 0 0
    exact H.1
  intro h
  have H (i : Fin 3) : blockRows Y r i=0 := congrFun h i
  fin_cases r
  · have m : Y 0 0=0 := H 0; linarith only [m,d 0,hEll]
  · have m : Y 1 1=0 := H 1; linarith only [m,d 1,hEll]
  · have m : Y 0 2+Y 1 2=0 := H 2; linarith only [m,off 0 2 (by decide),off 1 2 (by decide),hv]
  · have m : Y 2 2=0 := H 2; linarith only [m,d 2,hEll]
  · have m : Y 0 1+Y 2 1=0 := H 1; linarith only [m,off 0 1 (by decide),off 2 1 (by decide),hv]
  · have m : Y 1 0+Y 2 0=0 := H 0; linarith only [m,off 1 0 (by decide),off 2 0 (by decide),hv]
  · have m : totalTriple Y 0=0 := H 0
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] at m
    change Y 0 0+Y 1 0+Y 2 0=0 at m
    linarith only [m,diag,off 1 0 (by decide),off 2 0 (by decide),hu]

def signedBlockCoefficient (K : ℝ) : Fin 7 → ℝ :=
  ![2*K-1,2*K-1,-K,2*K-1,-K,-K,1]

theorem deficitHessian_eq_block_sum (p K : ℝ) (Y Z : Triple) :
    deficitHessian p K Y Z=∑ r,signedBlockCoefficient K r*normHessian p (blockRows Y r) (blockRows Z r) := by
  simp only [deficitHessian,Fin.sum_univ_succ,signedBlockCoefficient,blockRows,pairTriple,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [show (0:Fin 2).succ=(1:Fin 3) by decide,
    show (0:Fin 1).succ.succ=(2:Fin 3) by decide]
  try simp only [add_comm (Y 2) (Y 0),add_comm (Y 1) (Y 0),
    add_comm (Z 2) (Z 0),add_comm (Z 1) (Z 0)]
  ring


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def blockIntervals (X : Fin 3 → Fin 3 → RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let a := X 0 j
  let b := X 1 j
  let c := X 2 j
  ![a,b,a.add b,c,a.add c,b.add c,(a.add b).add c] r

theorem blockIntervals_contains {X : Fin 3 → Fin 3 → RatInterval} {Y : Triple}
    (hX : ∀ i j,(X i j).Contains (Y i j)) (r : Fin 7) (j : Fin 3) :
    (blockIntervals X r j).Contains (blockRows Y r j) := by
  fin_cases r
  · exact hX _ _
  · exact hX _ _
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · exact hX _ _
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · change (blockIntervals X 6 j).Contains (totalTriple Y j)
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq]
    exact RatInterval.contains_add (RatInterval.contains_add (hX _ _) (hX _ _)) (hX _ _)

def negativeBlock (r : Fin 7) : Bool := decide (r=2 ∨ r=4 ∨ r=5)

noncomputable def blockGain (K : ℝ) (r : Fin 7) : ℝ :=
  if negativeBlock r then K else if r=6 then 1 else 2*K-1

def blockGainLit (K : RatInterval) (r : Fin 7) : RatInterval :=
  if negativeBlock r then K else if r=6 then RatInterval.point 1 else
    ⟨2*K.lo-1,2*K.hi-1⟩

theorem blockGain_positive {K : RatInterval} (hK : 1≤K.lo) (r : Fin 7) :
    0≤(blockGainLit K r).lo := by
  unfold blockGainLit
  split_ifs <;> change _ ≤ _ <;> norm_num [RatInterval.point] <;> linarith only [hK]

theorem blockGain_contains {L : RatInterval} {K : ℝ} (hK : L.Contains K) (r : Fin 7) :
    (blockGainLit L r).Contains (blockGain K r) := by
  unfold blockGainLit blockGain
  split_ifs
  · exact hK
  · simpa only [Rat.cast_one] using RatInterval.point_contains 1
  · change (↑(2*L.lo-1):ℝ)≤2*K-1 ∧ 2*K-1≤(↑(2*L.hi-1):ℝ)
    push_cast
    exact ⟨by linarith only [hK.1],by linarith only [hK.2]⟩

theorem signedBlockCoefficient_gain (K : ℝ) (r : Fin 7) :
    signedBlockCoefficient K r=if negativeBlock r then -blockGain K r else blockGain K r := by
  fin_cases r <;> rfl

def midpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2
def radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2

theorem in_radius {r : RatInterval} {x : ℝ} (h : r.Contains x) : |x-midpoint r|≤radius r := by
  apply abs_le.mpr
  unfold midpoint radius
  push_cast
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

structure TransverseCell where
  bounds : Fin 3 → Fin 3 → RatInterval
  powers : Fin 7 → BlockPowers
  eps : Fin 7 → Fin 3 → ℚ
  rounded : Fin 7 → Fin 7 → ℤ

structure TransverseBlockModel where
  bounds : Fin 7 → Fin 3 → RatInterval
  powers : Fin 7 → BlockPowers
  eps : Fin 7 → Fin 3 → ℚ

def TransverseCell.block (c : TransverseCell) (r : Fin 7) := blockIntervals c.bounds r

def TransverseCell.toBlocks (c : TransverseCell) : TransverseBlockModel := ⟨c.block,c.powers,c.eps⟩

def TransverseBlockModel.crossGainRange (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7)
    (j : Fin 3) : RatInterval := (blockGainLit K r).mulNonneg ((c.powers r).gainRange (c.bounds r) j)

def TransverseBlockModel.rationalGain (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7) (j : Fin 3) : ℚ :=
  let W := c.crossGainRange K r j
  if negativeBlock r then W.hi else W.lo

def TransverseBlockModel.part (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7) (j : Fin 3) :
    Fin 7 → Fin 7 → ℚ :=
  let l := c.bounds r (crossFirst j)
  let h := c.bounds r (crossSecond j)
  crossMatrix (negativeBlock r) (midpoint l) (midpoint h) (radius l) (radius h)
    (c.eps r j) (c.rationalGain K r j) (blockRowForm r (crossFirst j)) (blockRowForm r (crossSecond j))

def TransverseBlockModel.matrix (c : TransverseBlockModel) (K : RatInterval) (i j : Fin 7) : ℚ :=
  ∑ r,∑ l,c.part K r l i j

abbrev TransverseCell.crossGainRange (c : TransverseCell) := c.toBlocks.crossGainRange
abbrev TransverseCell.rationalGain (c : TransverseCell) := c.toBlocks.rationalGain
abbrev TransverseCell.part (c : TransverseCell) := c.toBlocks.part
abbrev TransverseCell.matrix (c : TransverseCell) := c.toBlocks.matrix

def TransverseBlockModel.Valid (c : TransverseBlockModel) (P K : RatInterval) : Prop :=
  2<P.lo ∧ 1≤K.lo ∧ (∀ r,(c.powers r).Valid (c.bounds r) P) ∧
    (∀ r j,0<c.eps r j ∧ c.eps r j≤1)

instance transverseBlockModelValidDecidable (c : TransverseBlockModel) (P K : RatInterval) :
    Decidable (c.Valid P K) := by
  unfold TransverseBlockModel.Valid
  infer_instance

def transverseScale : ℚ := 10^10

def TransverseCell.Valid (c : TransverseCell) (P K : RatInterval) : Prop :=
  2<P.lo ∧ 1≤K.lo ∧
  (∀ r,(c.powers r).Valid (c.block r) P) ∧
  (∀ r j,0<c.eps r j ∧ c.eps r j≤1) ∧
  (∀ i j,c.rounded i j=c.rounded j i) ∧
  (∀ i j,|transverseScale*c.matrix K i j-(c.rounded i j:ℚ)|≤1) ∧
  check 7 (fun i j => c.rounded i j-(if i=j then (7:ℤ) else 0))=true

instance transverseCellValidDecidable (c : TransverseCell) (P K : RatInterval) : Decidable (c.Valid P K) := by
  unfold TransverseCell.Valid
  infer_instance

private theorem quadratic_sum {α : Type*} [Fintype α] {n : ℕ}
    (M : α → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadratic (fun i j => ∑ r,M r i j) x=∑ r,quadratic (M r) x := by
  unfold quadratic
  simp only [Finset.sum_mul]
  calc
    _ = ∑ i,∑ r,∑ j,M r i j*x i*x j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem TransverseBlockModel.lower_bound {c : TransverseBlockModel} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ r j,(c.bounds r j).Contains (blockRows Y r j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    (p-1)*quadratic (fun i j => (c.matrix K i j:ℝ)) (transverseCoordinates Z)≤
      deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hP₀ : 0<P.lo := (by norm_num : (0:ℚ)<2).trans hc.1
  let x := transverseCoordinates Z
  have E (r : Fin 7) (j : Fin 3) : quadratic (fun a b => (c.part K r j a b:ℝ)) x ≤
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    let v := blockRows Y r
    have hV (i : Fin 3) : (c.bounds r i).Contains (v i) := hY r i
    have hMag := blockGain_contains hk r
    have hMag₀ := blockGain_positive hc.2.1 r
    have hG := BlockPowers.gain_contains (b:=c.powers r) (hc.2.2.1 r) hV hp hP₀ j
    have hG₀ := BlockPowers.gain_lo_nonneg (hc.2.2.1 r) j
    have hW : (c.crossGainRange K r j).Contains (blockGain k r * crossGain p v j) :=
      RatInterval.contains_mulNonneg hMag hG hMag₀ hG₀
    have hW₀ : (0:ℚ) ≤ (c.crossGainRange K r j).lo := mul_nonneg hMag₀ hG₀
    have hWlo : (0:ℝ) ≤ (c.crossGainRange K r j).lo := by exact_mod_cast hW₀
    have hB₀ : 0≤c.rationalGain K r j := by
      unfold TransverseBlockModel.rationalGain
      split_ifs
      · have : (0:ℝ)≤(c.crossGainRange K r j).hi := hWlo.trans (hW.1.trans hW.2)
        exact_mod_cast this
      · exact hW₀
    have step := crossMatrix_lower_bound
      (negative:=negativeBlock r) (ε:=c.eps r j) (bound:=c.rationalGain K r j)
      (gain:=blockGain k r*crossGain p v j) (blockRowForm r (crossFirst j))
      (blockRowForm r (crossSecond j)) x (in_radius (hV (crossFirst j))) (in_radius (hV (crossSecond j)))
      (hc.2.2.2 r j).1 (hc.2.2.2 r j).2 (hWlo.trans hW.1) hB₀ (by
        unfold TransverseBlockModel.rationalGain
        split_ifs <;> [exact hW.2; exact hW.1])
    change quadratic (fun a b => (c.part K r j a b:ℝ)) x≤_ at step
    rw [← transverse_block_eq hZ r (crossFirst j),← transverse_block_eq hZ r (crossSecond j)] at step
    rw [signedBlockCoefficient_gain]
    change _ ≤ _ * (crossGain p v j * _)
    split_ifs with hn <;> simp only [hn,Bool.false_eq_true,if_true,if_false] at step <;>
      simpa only [v,neg_mul,mul_assoc] using step
  have hDef : deficitHessian p k Y Z=(p-1)*∑ r,∑ j,
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    rw [deficitHessian_eq_block_sum]
    have H (r : Fin 7) := normHessian_crossGain hp₂ (hne r) (blockRows Z r)
    simp only [H]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hMatrix : quadratic (fun i j => (c.matrix K i j:ℝ)) x=
      ∑ r,∑ j,quadratic (fun a b => (c.part K r j a b:ℝ)) x := by
    unfold TransverseBlockModel.matrix
    push_cast
    rw [quadratic_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [quadratic_sum]
  rw [hDef,hMatrix]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => E r j) (by linarith only [hp₂])

theorem TransverseCell.sound {c : TransverseCell} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ i j,(c.bounds i j).Contains (Y i j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    0≤deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hcoeff : c.toBlocks.Valid P K := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
  have hLower := c.toBlocks.lower_bound hcoeff hp hk (blockIntervals_contains hY) hne hZ
  have hRounded := integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
    (M:=fun i j => (c.matrix K i j:ℝ)) (by norm_num [transverseScale]) c.rounded
    hc.2.2.2.2.1 (fun i j => by exact_mod_cast hc.2.2.2.2.2.1 i j) hc.2.2.2.2.2.2
      (transverseCoordinates Z)
  exact (mul_nonneg (by linarith only [hp₂]) hRounded).trans hLower


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000

def middleP : RatInterval := ⟨349/100,351/100⟩
def middleK : RatInterval := ⟨25389/20000,27/20⟩

abbrev MiddleBox (X : Triple) := ClosedCyclicBox (113/200) (131/200) (727/1000) (823/1000) X

def middleEntry (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-131/200,-113/200⟩ else ⟨727/1000,823/1000⟩

def halfInterval (r : RatInterval) (b : Bool) : RatInterval :=
  if b then ⟨midpoint r,r.hi⟩ else ⟨r.lo,midpoint r⟩

def middleCellBounds (bits : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : RatInterval :=
  halfInterval (middleEntry i j) (bits i j)

def decodedMiddleCell (code : Fin 512) (i j : Fin 3) : Bool :=
  code.val.testBit (8-(i.val*3+j.val))

end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 14000
set_option maxHeartbeats 20000000
set_option Elab.async false

def middleHessianRepresentative (i : Fin 104) : Fin 512 := Fin.ofNat _ (580581790142969355867696060617024666105321758836200633529120165279791740179083809650578022126274554095666769342602387262139343377268221138595379394381357582311415818216908602884791076542388845924142631391951380681319873752315493687641706464366195842148636532456400294734614676111872 >>> (9*i.val))

end HlawkaSchatten.MiddlePrimal
end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

private noncomputable def weightPrimitive (t : ℝ) : ℝ := t - t^2/2

private theorem weighted_second_derivative_segment {f g h : ℝ → ℝ} {a b L : ℝ}
    (hab : a≤b) (hb : b≤1)
    (hDeriv : ∀ t ∈ Icc a b, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ t ∈ Icc a b, L≤h t) :
    L*(weightPrimitive b-weightPrimitive a) ≤
      (f b+(1-b)*g b)-(f a+(1-a)*g a) := by
  let F (t : ℝ) := f t+(1-t)*g t-L*weightPrimitive t
  have hF (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F ((1-t)*(h t-L)) t := by
    have hi := hasDerivAt_id t
    have hW : HasDerivAt weightPrimitive (1-t) t := by
      apply (hi.sub ((hi.pow 2).div_const 2)).congr_deriv
      simp [id_eq]
    obtain ⟨hd₁,hd₂⟩ := hDeriv t ht
    apply ((hd₁.add ((hi.const_sub 1).mul hd₂)).sub (hW.const_mul L)).congr_deriv
    simp only [id_eq]
    ring
  have hMono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hT : t ∈ Icc a b := interior_subset ht
      rw [(hF t hT).deriv]
      exact mul_nonneg (sub_nonneg.mpr (hT.2.trans hb)) (sub_nonneg.mpr (hBound t hT))
  have h := hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp only [F] at h
  linarith only [h]

/-- Integrate piecewise constant lower bounds on the second derivative with weight `1-t`. -/
theorem weighted_second_derivative_mesh {f g h : ℝ → ℝ} {n : ℕ} (knot L : ℕ → ℝ)
    (hStart : knot 0=0) (hEnd : knot n=1)
    (hMesh : ∀ i<n, 0≤knot i ∧ knot i≤knot (i+1) ∧ knot (i+1)≤1)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i<n, ∀ t ∈ Icc (knot i) (knot (i+1)), L i≤h t) :
    (∑ i ∈ Finset.range n, L i*(weightPrimitive (knot (i+1))-weightPrimitive (knot i))) ≤
      f 1-f 0-g 0 := by
  let P (t : ℝ) := f t+(1-t)*g t
  have hSum := Finset.sum_le_sum (s:=Finset.range n) (fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hM := hMesh i hi'
    exact weighted_second_derivative_segment hM.2.1 hM.2.2
      (fun t ht ↦ hDeriv t ⟨hM.1.trans ht.1,ht.2.trans hM.2.2⟩) (hBound i hi'))
  change _ ≤ (∑ i ∈ Finset.range n, (P (knot (i+1))-P (knot i))) at hSum
  rw [Finset.sum_range_sub (fun i ↦ P (knot i)),hStart,hEnd] at hSum
  dsimp only [P] at hSum
  linarith only [hSum]

/-- The exact weight of an equal subinterval of `[0,1]` in the Taylor bound. -/
noncomputable def uniformTaylorWeight (n i : ℕ) : ℝ := (2*((n:ℝ)-i)-1)/(2*(n:ℝ)^2)

theorem weighted_second_derivative_uniform {f g h : ℝ → ℝ} {n : ℕ} (hn : 0<n) (L : ℕ → ℝ)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i<n, ∀ t ∈ Icc (i/(n:ℝ)) ((i+1:ℕ)/(n:ℝ)), L i≤h t) :
    (∑ i ∈ Finset.range n, L i*uniformTaylorWeight n i) ≤ f 1-f 0-g 0 := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  let knot (i : ℕ) : ℝ := i/(n:ℝ)
  have hMesh (i : ℕ) (hi : i<n) : 0≤knot i ∧ knot i≤knot (i+1) ∧ knot (i+1)≤1 := by
    refine ⟨by dsimp [knot]; positivity, ?_, (div_le_one hN).2 ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN.le
    · exact_mod_cast Nat.succ_le_of_lt hi
  have hSum := weighted_second_derivative_mesh knot L (by simp [knot])
    (by simp [knot,hN.ne']) hMesh hDeriv hBound
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hSum
  intro i _
  congr 1
  unfold uniformTaylorWeight knot weightPrimitive
  push_cast
  field_simp
  ring

theorem weighted_second_derivative_uniform_fin {f g h : ℝ → ℝ} {n : ℕ} (hn : 0<n)
    (L : Fin n → ℝ)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), L i≤h t) :
    (∑ i : Fin n, L i*uniformTaylorWeight n i.val) ≤ f 1-f 0-g 0 := by
  let L' (i : ℕ) := if hi : i<n then L ⟨i,hi⟩ else 0
  have H := weighted_second_derivative_uniform hn L' hDeriv
    (fun i hi t ht ↦ by simpa only [L', dif_pos hi] using hBound ⟨i,hi⟩ t ht)
  rw [← Fin.sum_univ_eq_sum_range] at H
  simpa only [L', dif_pos (Fin.isLt _), Fin.eta] using H


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure TransverseTaylorCell (n : ℕ) where
  path : Fin n → TransverseBlockModel
  rounded : Fin 7 → Fin 7 → ℤ

def TransverseTaylorCell.weightNumerator {n : ℕ} (i : Fin n) : ℚ := 2*((n:ℚ)-i.val)-1

def TransverseTaylorCell.matrix {n : ℕ} (c : TransverseTaylorCell n) (K : RatInterval)
    (a b : Fin 7) : ℚ :=
  ∑ i : Fin n, weightNumerator i * (c.path i).matrix K a b

def TransverseTaylorCell.Valid {n : ℕ} (c : TransverseTaylorCell n) (P K : RatInterval) : Prop :=
  (∀ i, (c.path i).Valid P K) ∧
  (∀ a b, c.rounded a b=c.rounded b a) ∧
  (∀ a b, |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1) ∧
  check 7 (fun a b => c.rounded a b-(if a=b then (7:ℤ) else 0))=true

instance transverseTaylorCellValidDecidable {n : ℕ} (c : TransverseTaylorCell n) (P K : RatInterval) :
    Decidable (c.Valid P K) := by
  unfold TransverseTaylorCell.Valid
  infer_instance

private theorem quadratic_weighted_sum {n : ℕ} (w : Fin n → ℝ) (M : Fin n → Fin 7 → Fin 7 → ℝ)
    (x : Fin 7 → ℝ) :
    quadratic (fun a b ↦ ∑ i, w i * M i a b) x = ∑ i, w i * quadratic (M i) x := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ i, ∑ b, (w i * M i a b) * x a * x b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ b, (w i * M i a b) * x a * x b := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem TransverseTaylorCell.sound {n : ℕ} {c : TransverseTaylorCell n} {P K : RatInterval}
    (hn : 0<n) (hc : c.Valid P K) {p k ell u v w : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    (hp₂ : 2<p) (hell : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ r,
      blockRows (orbitAverage X+t • (X-orbitAverage X)) r≠0)
    (hPath : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), ∀ r j,
      ((c.path i).bounds r j).Contains (blockRows (orbitAverage X+t • (X-orbitAverage X)) r j)) :
    tripleDeficit p k (orbitAverage X)≤tripleDeficit p k X := by
  let Z := X-orbitAverage X
  let x := transverseCoordinates Z
  let L (i : Fin n) := (p-1)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x
  have hQ : 0≤quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x :=
    integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
      (M:=fun a b ↦ (c.matrix K a b:ℝ)) (by norm_num [transverseScale]) c.rounded
      hc.2.1 (fun a b ↦ by exact_mod_cast hc.2.2.1 a b) hc.2.2.2 x
  have hMatrix : quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x =
      ∑ i, (weightNumerator i:ℝ)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x := by
    unfold TransverseTaylorCell.matrix
    push_cast
    exact quadratic_weighted_sum _ _ x
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hWeighted : 0≤∑ i : Fin n, L i*uniformTaylorWeight n i.val := by
    have he : (∑ i : Fin n, L i*uniformTaylorWeight n i.val) =
        ((p-1)/(2*(n:ℝ)^2))*quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x := by
      rw [hMatrix,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      unfold L uniformTaylorWeight TransverseTaylorCell.weightNumerator
      push_cast
      ring
    rw [he]
    exact mul_nonneg (div_nonneg (by linarith only [hp₂]) (by positivity)) hQ
  have hD := orbit_line_derivatives (K:=k) hp₂ hell hv hu hX
  dsimp only at hD
  have hBound (i : Fin n) (t : ℝ) (ht : t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ))) :
      L i ≤ deficitHessian p k (orbitAverage X+t • Z) Z := by
    have ht₀ : (0:ℝ)≤(i.val:ℝ)/n := by positivity
    have ht₁ : ((i.val+1:ℕ):ℝ)/n≤1 := (div_le_one hN).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact (c.path i).lower_bound (hc.1 i) hp hk (hPath i t ht)
      (hne t ⟨ht₀.trans ht.1,ht.2.trans ht₁⟩) (transverse_orbit_difference X)
  have H := hWeighted.trans (weighted_second_derivative_uniform_fin hn L hD.2.2.2 hBound)
  rw [hD.1,hD.2.1,hD.2.2.1,sub_zero] at H
  exact sub_nonneg.mp H

end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def seamTransverseEntry (ell u v w : ℚ) (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-u,-ell⟩ else ⟨v,w⟩

def seamTransverseGridCell (ell u v w : ℚ) (code : Fin 512) (i j : Fin 3) : RatInterval :=
  halfInterval (seamTransverseEntry ell u v w i j) (decodedMiddleCell code i j)

def SeamIntegratedGrowthOn (ell u v w : ℚ) (P M : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

def SeamIntegratedDiagGrowthOn (ell u v w : ℚ) (P M D : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    D.Contains (averageDiagonal Y) → ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def seamTransverseGram (i j : Fin 7) : ℤ :=
  (if i.val=j.val then 1 else 0) + (if i.val<2 ↔ j.val<2 then 1 else 0)

def seamTransverseSquares (Z : Triple) : ℝ := ∑ i, ∑ j, (Z i j)^2

theorem seamTransverseGram_eq {Z : Triple} (hZ : TransverseDirection Z) :
    quadratic (fun i j ↦ (seamTransverseGram i j:ℝ)) (transverseCoordinates Z) =
      seamTransverseSquares Z := by
  have hd := hZ.1
  have ho := hZ.2
  unfold averageDiagonal at hd
  unfold averageOffDiagonal at ho
  have hdiag : Z 2 2 = -Z 0 0-Z 1 1 := by linarith only [hd]
  have hoff : Z 2 1 = -Z 0 1-Z 0 2-Z 1 0-Z 1 2-Z 2 0 := by linarith only [ho]
  norm_num [quadratic,seamTransverseGram,seamTransverseSquares,transverseCoordinates,
    Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
  rw [hdiag,hoff]
  ring

def TransverseTaylorCell.ShiftValid {n : ℕ} (c : TransverseTaylorCell n)
    (P K : RatInterval) (g : ℤ) : Prop :=
  (∀ i, (c.path i).Valid P K) ∧ 0≤g ∧
  (∀ a b, c.rounded a b=c.rounded b a) ∧
  (∀ a b, |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1) ∧
  check 7 (fun a b => c.rounded a b+g*seamTransverseGram a b-(if a=b then (7:ℤ) else 0))=true

instance transverseTaylorCellShiftValidDecidable {n : ℕ} (c : TransverseTaylorCell n)
    (P K : RatInterval) (g : ℤ) : Decidable (c.ShiftValid P K g) := by
  unfold TransverseTaylorCell.ShiftValid
  infer_instance

private theorem seam_weighted_quadratic {n : ℕ} (w : Fin n → ℝ)
    (M : Fin n → Fin 7 → Fin 7 → ℝ) (x : Fin 7 → ℝ) :
    quadratic (fun a b ↦ ∑ i, w i * M i a b) x = ∑ i, w i * quadratic (M i) x := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ i, ∑ b, (w i * M i a b) * x a * x b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ b, (w i * M i a b) * x a * x b := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem TransverseTaylorCell.sound_shifted {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} {g : ℤ} (hn : 0<n) (hc : c.ShiftValid P K g)
    {p k ell u v w budget V : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    (hp₂ : 2<p) (hell : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hV : seamTransverseSquares (X-orbitAverage X) ≤ V)
    (hCost : ((P.hi:ℝ)-1)*(g:ℝ)*V ≤ budget*(2*(n:ℝ)^2*(transverseScale:ℝ)))
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ r,
      blockRows (orbitAverage X+t • (X-orbitAverage X)) r≠0)
    (hPath : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), ∀ r j,
      ((c.path i).bounds r j).Contains (blockRows (orbitAverage X+t • (X-orbitAverage X)) r j)) :
    tripleDeficit p k (orbitAverage X)-budget ≤ tripleDeficit p k X := by
  let Z := X-orbitAverage X
  let x := transverseCoordinates Z
  let S := (transverseScale:ℝ)
  let A (i j : Fin 7) : ℤ := c.rounded i j+g*seamTransverseGram i j
  let M (i j : Fin 7) : ℝ := (c.matrix K i j:ℝ)
  let G (i j : Fin 7) : ℝ := (seamTransverseGram i j:ℝ)
  let L (i : Fin n) := (p-1)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x
  have hSym (i j) : A i j=A j i := by
    simp only [A,hc.2.2.1 i j]
    have h : seamTransverseGram i j = seamTransverseGram j i := by
      simp only [seamTransverseGram,eq_comm,iff_comm]
    rw [h]
  have hRound (i j) : |1*(S*M i j+(g:ℝ)*G i j)-(A i j:ℝ)|≤1 := by
    simp only [one_mul,A,G,Int.cast_add,Int.cast_mul,add_sub_add_right_eq_sub]
    have H : |S*M i j-(c.rounded i j:ℝ)|≤1 := by
      dsimp [S,M]
      exact_mod_cast hc.2.2.2.1 i j
    exact H
  have hQ := integer_padded_quadratic_nonneg (scale:=(1:ℝ)) (by norm_num)
    (fun i j ↦ S*M i j+(g:ℝ)*G i j) A hSym hRound hc.2.2.2.2 x
  have hForm : quadratic (fun i j ↦ S*M i j+(g:ℝ)*G i j) x =
      S*quadratic M x+(g:ℝ)*quadratic G x := by
    simp only [quadratic,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hGram : quadratic G x = seamTransverseSquares Z :=
    seamTransverseGram_eq (transverse_orbit_difference X)
  rw [hForm,hGram] at hQ
  have hQ' : -((g:ℝ)*seamTransverseSquares Z) ≤ S*quadratic M x := by linarith only [hQ]
  have hNonneg : (0:ℝ)≤g := by exact_mod_cast hc.2.1
  have hSquares0 : 0≤seamTransverseSquares Z :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV0 : 0≤V := hSquares0.trans hV
  have hLoss : (p-1)*((g:ℝ)*seamTransverseSquares Z) ≤ budget*(2*(n:ℝ)^2*S) := by
    have hpp : p-1≤(P.hi:ℝ)-1 := sub_le_sub_right hp.2 1
    calc
      _ ≤ (p-1)*((g:ℝ)*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hV hNonneg) (by linarith only [hp₂])
      _ ≤ ((P.hi:ℝ)-1)*((g:ℝ)*V) := mul_le_mul_of_nonneg_right hpp (mul_nonneg hNonneg hV0)
      _ ≤ _ := by simpa only [S,mul_assoc] using hCost
  have hMatrix : quadratic M x =
      ∑ i, (TransverseTaylorCell.weightNumerator i:ℝ)*
        quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x := by
    dsimp [M,TransverseTaylorCell.matrix]
    push_cast
    exact seam_weighted_quadratic _ _ x
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hS : 0<S := by norm_num [S,transverseScale]
  have hWeightedEq : (∑ i : Fin n, L i*uniformTaylorWeight n i.val) =
      (p-1)/(2*(n:ℝ)^2)*quadratic M x := by
    rw [hMatrix,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    unfold L uniformTaylorWeight TransverseTaylorCell.weightNumerator
    push_cast
    ring
  have hWeighted : -budget≤∑ i : Fin n, L i*uniformTaylorWeight n i.val := by
    rw [hWeightedEq,show (p-1)/(2*(n:ℝ)^2)*quadratic M x =
      ((p-1)*(S*quadratic M x))/(2*(n:ℝ)^2*S) by field_simp [hN.ne',hS.ne']]
    apply (le_div_iff₀ (by positivity)).2
    have H := mul_le_mul_of_nonneg_left hQ' (show 0≤p-1 by linarith only [hp₂])
    linarith only [hLoss,H]
  have hD := orbit_line_derivatives (K:=k) hp₂ hell hv hu hX
  dsimp only at hD
  have hBound (i : Fin n) (t : ℝ) (ht : t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ))) :
      L i ≤ deficitHessian p k (orbitAverage X+t • Z) Z := by
    have ht₀ : (0:ℝ)≤(i.val:ℝ)/n := by positivity
    have ht₁ : ((i.val+1:ℕ):ℝ)/n≤1 := (div_le_one hN).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact (c.path i).lower_bound (hc.1 i) hp hk (hPath i t ht)
      (hne t ⟨ht₀.trans ht.1,ht.2.trans ht₁⟩) (transverse_orbit_difference X)
  have H := hWeighted.trans (weighted_second_derivative_uniform_fin hn L hD.2.2.2 hBound)
  rw [hD.1,hD.2.1,hD.2.2.1,sub_zero] at H
  linarith only [H]

theorem seam_cyclic_deficit_nonneg_of_slack {p lo hi budget : ℝ} {X : Triple}
    (hlo : lo≤cyclicConstant p) (hhi : cyclicConstant p≤hi)
    (hAvg : budget≤tripleDeficit p (cyclicConstant p) (orbitAverage X))
    (hL : tripleDeficit p lo (orbitAverage X)-budget≤tripleDeficit p lo X)
    (hU : tripleDeficit p hi (orbitAverage X)-budget≤tripleDeficit p hi X) :
    0≤tripleDeficit p (cyclicConstant p) X := by
  let K := cyclicConstant p
  let gap (k : ℝ) := tripleDeficit p k X-tripleDeficit p k (orbitAverage X)+budget
  have hL' : 0≤gap lo := by unfold gap; linarith only [hL]
  have hU' : 0≤gap hi := by unfold gap; linarith only [hU]
  have H : 0≤gap K := by
    rcases lt_or_eq_of_le (hlo.trans hhi) with h | h
    · have hMix : (hi-lo)*gap K=(hi-K)*gap lo+(K-lo)*gap hi := by
        unfold gap tripleDeficit hlawkaDeficit
        ring
      have hG : 0≤(hi-lo)*gap K := by
        rw [hMix]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hL') (mul_nonneg (sub_nonneg.mpr hlo) hU')
      exact nonneg_of_mul_nonneg_right hG (sub_pos.mpr h)
    · have he : K=lo := le_antisymm (hhi.trans h.ge) hlo
      rwa [he]
  unfold gap at H
  exact le_trans (sub_nonneg.mpr hAvg) (by linarith only [H])

private theorem seam_variance_le {n : ℕ} (z : Fin n → ℝ) {μ a b : ℝ}
    (hsum : ∑ i, z i = (n:ℝ)*μ) (hz : ∀ i, a≤z i ∧ z i≤b) :
    (∑ i,(z i-μ)^2)≤(n:ℝ)*(b-a)^2/4 := by
  let mid := (a+b)/2
  have hzero : ∑ i, (z i-μ) = 0 := by
    simp [Finset.sum_sub_distrib,hsum,nsmul_eq_mul]
  have hpoint (i : Fin n) : (z i-mid)^2 = (z i-μ)^2+2*(μ-mid)*(z i-μ)+(μ-mid)^2 := by ring
  have hsumMid : (∑ i,(z i-mid)^2) = (∑ i,(z i-μ)^2)+(n:ℝ)*(μ-mid)^2 := by
    simp only [hpoint,Finset.sum_add_distrib,←Finset.mul_sum,hzero,mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmax (i : Fin n) : (z i-mid)^2 ≤ (b-a)^2/4 := by
    dsimp [mid]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hz i).1) (sub_nonneg.mpr (hz i).2)]
  have htotal := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hmax i)
  rw [hsumMid] at htotal
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
  nlinarith only [htotal,mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (μ-mid))]

theorem seamTransverseSquares_le_box {ell u v w : ℝ} {X : Triple}
    (hX : ClosedCyclicBox ell u v w X) :
    seamTransverseSquares (X-orbitAverage X) ≤ (3*(u-ell)^2+6*(w-v)^2)/4 := by
  let d (i : Fin 3) := X i i
  let o : Fin 6 → ℝ := ![X 0 1,X 0 2,X 1 0,X 1 2,X 2 0,X 2 1]
  have hdsum : ∑ i, d i = (3:ℝ)*averageDiagonal X := by
    simp [d,averageDiagonal,Fin.sum_univ_succ]
    ring
  have hosum : ∑ i, o i = (6:ℝ)*averageOffDiagonal X := by
    simp [o,averageOffDiagonal,Fin.sum_univ_succ]
    ring
  have hd (i : Fin 3) : -u≤d i ∧ d i≤ -ell := by simpa [d] using hX i i
  have ho (i : Fin 6) : v≤o i ∧ o i≤w := by
    fin_cases i
    · simpa [o] using hX 0 1
    · simpa [o] using hX 0 2
    · simpa [o] using hX 1 0
    · simpa [o] using hX 1 2
    · simpa [o] using hX 2 0
    · simpa [o] using hX 2 1
  have hdVar := seam_variance_le d hdsum hd
  have hoVar := seam_variance_le o hosum ho
  have hSquares : seamTransverseSquares (X-orbitAverage X) =
      (∑ i, (d i-averageDiagonal X)^2)+(∑ i, (o i-averageOffDiagonal X)^2) := by
    simp [seamTransverseSquares,Pi.sub_apply,orbitAverage_apply,Fin.sum_univ_succ,d,o]
    ring
  rw [hSquares]
  nlinarith only [hdVar,hoVar]


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SeamIntegratedDiagSlackOn (ell u v w : ℚ) (P M D K : RatInterval) (budget : ℝ)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p k : ℝ}, P.Contains p → K.Contains k → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    D.Contains (averageDiagonal Y) → ClosedCyclicBox ell u v w Y →
    tripleDeficit p k (orbitAverage Y)-budget≤tripleDeficit p k Y

private theorem seamTaylorMatrix_swap {n : ℕ} (c : TransverseTaylorCell n)
    (K : RatInterval) (a b : Fin 7) : c.matrix K a b=c.matrix K b a := by
  unfold TransverseTaylorCell.matrix
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold TransverseBlockModel.matrix
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  unfold TransverseBlockModel.part crossMatrix rankOne
  ring

theorem TransverseTaylorCell.shiftValid_of_upper_rounding {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} {g : ℤ} (hPath : ∀ i, (c.path i).Valid P K) (hg : 0≤g)
    (hSymm : ∀ a b,c.rounded a b=c.rounded b a)
    (hRound : ∀ a b,a≤b → |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1)
    (hCheck : check 7 (fun a b => c.rounded a b+g*seamTransverseGram a b-
      (if a=b then (7:ℤ) else 0))=true) : c.ShiftValid P K g := by
  refine ⟨hPath,hg,hSymm,?_,hCheck⟩
  intro a b
  rcases le_total a b with hab | hba
  · exact hRound a b hab
  · rw [seamTaylorMatrix_swap c K a b,hSymm a b]
    exact hRound b a hba


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000

def transverseOrbitBox (B : Fin 3 → Fin 3 → RatInterval) (M : RatInterval) :
    Fin 3 → Fin 3 → RatInterval :=
  fun i j => if i=j then (((B 0 0).add (B 1 1)).add (B 2 2)).scale (1/3) else M

theorem transverseOrbitBox_contains {B : Fin 3 → Fin 3 → RatInterval} {M : RatInterval}
    {Y : Triple} (hY : ∀ i j,(B i j).Contains (Y i j))
    (hM : M.Contains (averageOffDiagonal Y)) :
    ∀ i j,(transverseOrbitBox B M i j).Contains (orbitAverage Y i j) := by
  intro i j
  rw [transverseOrbitBox,orbitAverage_apply]
  by_cases h : i=j
  · rw [if_pos h,if_pos h.symm]
    have H := RatInterval.contains_scale
      (RatInterval.contains_add (RatInterval.contains_add (hY 0 0) (hY 1 1)) (hY 2 2)) (1/3)
    convert H using 1
    unfold averageDiagonal
    push_cast
    ring
  · simp only [if_neg h,if_neg (Ne.symm h)]
    exact hM

private theorem transverse_affine_interval {c d t a b : ℝ} (ha : a≤t) (hb : t≤b) :
    min (c+a*d) (c+b*d)≤c+t*d ∧ c+t*d≤max (c+a*d) (c+b*d) := by
  rcases le_total (0:ℝ) d with h | h
  · exact ⟨(min_le_left _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha h)),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb h)).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hb h)),
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right ha h)).trans (le_max_left _ _)⟩

def transverseChordHull (A B T : RatInterval) : RatInterval :=
  let low (t : ℚ) := (1-t)*A.lo+t*B.lo
  let high (t : ℚ) := (1-t)*A.hi+t*B.hi
  ⟨min (low T.lo) (low T.hi),max (high T.lo) (high T.hi)⟩

theorem transverseChordHull_contains {A B T : RatInterval} {x y t : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) :
    (transverseChordHull A B T).Contains ((1-t)*x+t*y) := by
  have hC := sub_nonneg.mpr h1
  have lower := add_le_add (mul_le_mul_of_nonneg_left hx.1 hC) (mul_le_mul_of_nonneg_left hy.1 h0)
  have upper := add_le_add (mul_le_mul_of_nonneg_left hx.2 hC) (mul_le_mul_of_nonneg_left hy.2 h0)
  have L := (transverse_affine_interval (c:=(A.lo:ℝ)) (d:=(B.lo:ℝ)-A.lo) ht.1 ht.2).1
  have U := (transverse_affine_interval (c:=(A.hi:ℝ)) (d:=(B.hi:ℝ)-A.hi) ht.1 ht.2).2
  have E (u v s : ℝ) : u+s*(v-u)=(1-s)*u+s*v := by ring
  simp only [E] at L U
  unfold RatInterval.Contains transverseChordHull
  push_cast
  exact ⟨L.trans lower,upper.trans U⟩

def transversePathBlockIntervals (B : Fin 3 → Fin 3 → RatInterval) (M T : RatInterval)
    (r : Fin 7) (j : Fin 3) : RatInterval :=
  transverseChordHull (blockIntervals (transverseOrbitBox B M) r j) (blockIntervals B r j) T

theorem transverse_blockRows_orbit_line (Y : Triple) (t : ℝ) (r : Fin 7) (j : Fin 3) :
    blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j =
      (1-t)*blockRows (orbitAverage Y) r j+t*blockRows Y r j := by
  fin_cases r <;>
    simp [blockRows,HlawkaSchatten.DiagonalRealBundle.totalTriple_eq,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem transversePathBlockIntervals_contains
    {B : Fin 3 → Fin 3 → RatInterval} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transversePathBlockIntervals B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  rw [transverse_blockRows_orbit_line]
  exact transverseChordHull_contains (blockIntervals_contains (transverseOrbitBox_contains hY hM) r j)
    (blockIntervals_contains hY r j) ht h0 h1

def transverseMeshInterval {n : ℕ} (i : Fin n) : RatInterval :=
  ⟨(i.val:ℚ)/n,((i.val:ℚ)+1)/n⟩

def transverseEntrySplit (B : Fin 3 → Fin 3 → RatInterval) (i j : Fin 3)
    (right : Bool) : Fin 3 → Fin 3 → RatInterval :=
  let c := ((B i j).lo+(B i j).hi)/2
  fun a b => if a=i ∧ b=j then
    if right then ⟨c,(B i j).hi⟩ else ⟨(B i j).lo,c⟩
  else B a b

theorem transverseEntrySplit_covers {B : Fin 3 → Fin 3 → RatInterval} {Y : Triple}
    (hY : ∀ a b,(B a b).Contains (Y a b)) (i j : Fin 3) :
    ∃ right,∀ a b,(transverseEntrySplit B i j right a b).Contains (Y a b) := by
  let c : ℚ := ((B i j).lo+(B i j).hi)/2
  rcases le_total (Y i j) (c:ℝ) with h | h
  · refine ⟨false,fun a b => ?_⟩
    by_cases e : a=i ∧ b=j
    · rcases e with ⟨rfl,rfl⟩
      simpa [transverseEntrySplit,RatInterval.Contains,c] using And.intro (hY a b).1 h
    · simpa only [transverseEntrySplit,if_neg e] using hY a b
  · refine ⟨true,fun a b => ?_⟩
    by_cases e : a=i ∧ b=j
    · rcases e with ⟨rfl,rfl⟩
      simpa [transverseEntrySplit,RatInterval.Contains,c] using And.intro h (hY a b).2
    · simpa only [transverseEntrySplit,if_neg e] using hY a b


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

private abbrev Entry := Fin 3 × Fin 3
private abbrev Box := Fin 3 → Fin 3 → RatInterval

private def offPositions : Finset Entry := Finset.univ.filter (fun ij => ij.1≠ij.2)

private def maskRows (r : Fin 7) : Finset (Fin 3) :=
  ![{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}] r

private def selected (r : Fin 7) (j : Fin 3) : Finset Entry :=
  (((maskRows r).erase j).map ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩)

private theorem selected_off (r : Fin 7) (j : Fin 3) : selected r j ⊆ offPositions := by
  intro i hi
  rcases Finset.mem_map.mp hi with ⟨k,hk,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_erase.mp hk).1⟩

private def entriesSum (Y : Triple) (S : Finset Entry) : ℝ :=
  ∑ i ∈ S, Y i.1 i.2

private def entriesRange (B : Box) (S : Finset Entry) : RatInterval :=
  ⟨∑ i ∈ S,(B i.1 i.2).lo, ∑ i ∈ S,(B i.1 i.2).hi⟩

private theorem entriesRange_contains {B : Box} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (S : Finset Entry) :
    (entriesRange B S).Contains (entriesSum Y S) := by
  unfold entriesRange entriesSum RatInterval.Contains
  push_cast
  exact ⟨Finset.sum_le_sum (fun i _ => (hY i.1 i.2).1),
    Finset.sum_le_sum (fun i _ => (hY i.1 i.2).2)⟩

private theorem offSum_eq (Y : Triple) : entriesSum Y offPositions=6*averageOffDiagonal Y := by
  unfold entriesSum offPositions averageOffDiagonal
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three]
  simp only [if_neg (by decide : (0:Fin 3)≠2),if_neg (by decide : (1:Fin 3)≠2),
    if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
  ring

private def totalOffRange (B : Box) (M : RatInterval) : RatInterval :=
  let all := entriesRange B offPositions
  ⟨max (6*M.lo) all.lo,min (6*M.hi) all.hi⟩

private theorem totalOff_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    (totalOffRange B M).Contains (entriesSum Y offPositions) := by
  have H := entriesRange_contains hY offPositions
  have L : (6:ℝ)*M.lo≤entriesSum Y offPositions := by
    rw [offSum_eq]
    exact mul_le_mul_of_nonneg_left hM.1 (by norm_num)
  have U : entriesSum Y offPositions≤(6:ℝ)*M.hi := by
    rw [offSum_eq]
    exact mul_le_mul_of_nonneg_left hM.2 (by norm_num)
  unfold totalOffRange RatInterval.Contains
  push_cast
  exact ⟨max_le L H.1,le_min U H.2⟩

private def offSubsetRange (B : Box) (S : Finset Entry) (T : RatInterval) : RatInterval :=
  let given := entriesRange B S
  let other := entriesRange B (offPositions \ S)
  ⟨max given.lo (T.lo-other.hi),min given.hi (T.hi-other.lo)⟩

private theorem offSubsetRange_contains {B : Box} {T : RatInterval} {Y : Triple} {S : Finset Entry}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hs : S⊆offPositions)
    (hT : T.Contains (entriesSum Y offPositions)) :
    (offSubsetRange B S T).Contains (entriesSum Y S) := by
  have H := entriesRange_contains hY S
  have G := entriesRange_contains hY (offPositions \ S)
  have E : entriesSum Y (offPositions \ S)+entriesSum Y S=entriesSum Y offPositions :=
    Finset.sum_sdiff hs
  unfold offSubsetRange RatInterval.Contains
  push_cast
  exact ⟨max_le H.1 (by linarith only [G.2,hT.1,E]),le_min H.2 (by linarith only [G.1,hT.2,E])⟩

private theorem blockRows_eq_sums (Y : Triple) (r : Fin 7) (j : Fin 3) :
    blockRows Y r j=∑ i ∈ maskRows r,Y i j := by
  fin_cases r <;>
    simp [blockRows,maskRows,Matrix.vecHead,Matrix.vecTail,Pi.add_apply,
      HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] <;> ring

private theorem blockRows_eq_diag_off (Y : Triple) (r : Fin 7) (j : Fin 3) :
    blockRows Y r j=(if j∈maskRows r then Y j j else 0)+entriesSum Y (selected r j) := by
  rw [blockRows_eq_sums]
  simp only [entriesSum,selected,Finset.sum_map]
  by_cases h : j∈maskRows r
  · rw [if_pos h,add_comm]
    exact (Finset.sum_erase_add (maskRows r) (fun z => Y z j) h).symm
  · simp only [if_neg h,zero_add,Finset.erase_eq_self.mpr h]
    rfl

private def diagAverageRange (B : Box) : RatInterval :=
  (((B 0 0).add (B 1 1)).add (B 2 2)).scale (1/3)

private theorem diagAverage_contains {B : Box} {Y : Triple} (hY : ∀ i j,(B i j).Contains (Y i j)) :
    (diagAverageRange B).Contains (averageDiagonal Y) := by
  unfold diagAverageRange
  have H := RatInterval.contains_scale
    (RatInterval.contains_add (RatInterval.contains_add (hY 0 0) (hY 1 1)) (hY 2 2)) (1/3)
  convert H using 1
  unfold averageDiagonal
  push_cast
  ring

private def meanFromTotal (T : RatInterval) : RatInterval := T.scale (1/6)

private theorem meanFromTotal_contains {T : RatInterval} {Y : Triple} (hT : T.Contains (entriesSum Y offPositions)) :
    (meanFromTotal T).Contains (averageOffDiagonal Y) := by
  unfold meanFromTotal
  have H := RatInterval.contains_scale hT (1/6)
  rw [offSum_eq] at H
  convert H using 1
  push_cast
  ring

private def coupledPathBlocksFrom (B : Box) (D M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let S := selected r j
  let off := totalOffRange B M
  let diag0 := if j∈maskRows r then D else RatInterval.point 0
  let diag1 := if j∈maskRows r then B j j else RatInterval.point 0
  let origin := diag0.add ((meanFromTotal off).scale (S.card:ℚ))
  let target := diag1.add (offSubsetRange B S off)
  transverseChordHull origin target T

private theorem coupledPathBlocksFrom_contains
    {B : Box} {D M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (hD : D.Contains (averageDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (coupledPathBlocksFrom B D M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  have hT := totalOff_contains hY hM
  have hS := offSubsetRange_contains hY (selected_off r j) hT
  have offMean := meanFromTotal_contains hT
  have hScale := RatInterval.contains_scale offMean ((selected r j).card:ℚ)
  have hOff (i : Entry) (hi : i∈selected r j) : orbitAverage Y i.1 i.2=averageOffDiagonal Y := by
    have h := (Finset.mem_filter.mp (selected_off r j hi)).2
    rw [orbitAverage_apply,if_neg (Ne.symm h)]
  have hOffsum : entriesSum (orbitAverage Y) (selected r j)=
      (((selected r j).card:ℚ):ℝ)*averageOffDiagonal Y := by
    unfold entriesSum
    rw [Finset.sum_congr rfl (fun i hi => hOff i hi)]
    simp
  rw [transverse_blockRows_orbit_line,blockRows_eq_diag_off Y,blockRows_eq_diag_off (orbitAverage Y),hOffsum]
  unfold coupledPathBlocksFrom
  by_cases hh : j∈maskRows r
  · simp only [if_pos hh,orbitAverage_apply]
    exact transverseChordHull_contains (RatInterval.contains_add hD hScale)
      (RatInterval.contains_add (hY j j) hS) ht h0 h1
  · simp only [if_neg hh]
    have hZero : (RatInterval.point 0).Contains (0:ℝ) := by
      simpa only [Rat.cast_zero] using RatInterval.point_contains (0:ℚ)
    exact transverseChordHull_contains (RatInterval.contains_add hZero hScale)
      (RatInterval.contains_add hZero hS) ht h0 h1

def transverseCoupledPathBlocks (B : Box) (M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  coupledPathBlocksFrom B (diagAverageRange B) M T r j

theorem transverseCoupledPathBlocks_contains
    {B : Box} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledPathBlocks B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) :=
  coupledPathBlocksFrom_contains hY hM (diagAverage_contains hY) ht h0 h1 r j

def transverseCoupledDiagonalPathBlocks (B : Box) (D M T : RatInterval)
    (r : Fin 7) (j : Fin 3) : RatInterval :=
  let J := diagAverageRange B
  coupledPathBlocksFrom B ⟨max D.lo J.lo,min D.hi J.hi⟩ M T r j

theorem transverseCoupledDiagonalPathBlocks_contains
    {B : Box} {D M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (hD : D.Contains (averageDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledDiagonalPathBlocks B D M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  have hJ := diagAverage_contains hY
  have h : (⟨max D.lo (diagAverageRange B).lo,min D.hi (diagAverageRange B).hi⟩ : RatInterval).Contains
      (averageDiagonal Y) := by
    unfold RatInterval.Contains
    push_cast
    exact ⟨max_le hD.1 hJ.1,le_min hD.2 hJ.2⟩
  exact coupledPathBlocksFrom_contains hY hM h ht h0 h1 r j

def transverseDiagMeanBoxAdmissible (B : Box) (D : RatInterval) : Prop :=
  D.lo≤(diagAverageRange B).hi ∧ (diagAverageRange B).lo≤D.hi

instance (B : Box) (D : RatInterval) : Decidable (transverseDiagMeanBoxAdmissible B D) := by
  unfold transverseDiagMeanBoxAdmissible
  infer_instance

theorem transverseDiagMeanBoxAdmissible_of_contains {B : Box} {D : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hD : D.Contains (averageDiagonal Y)) :
    transverseDiagMeanBoxAdmissible B D := by
  have hJ := diagAverage_contains hY
  exact ⟨by exact_mod_cast hD.1.trans hJ.2,by exact_mod_cast hJ.1.trans hD.2⟩

private def diagonalPositions : Finset Entry :=
  Finset.univ.map ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩

private theorem diagonalSum_eq (Y : Triple) :
    entriesSum Y diagonalPositions=3*averageDiagonal Y := by
  simp only [entriesSum,diagonalPositions,Finset.sum_map,Fin.sum_univ_three,averageDiagonal]
  change Y 0 0+Y 1 1+Y 2 2=3*((Y 0 0+Y 1 1+Y 2 2)/3)
  ring

def transverseDiagMeanContractBox (B : Box) (D : RatInterval) : Box :=
  fun i j => if i=j then
    let other := entriesRange B (diagonalPositions.erase (i,j))
    ⟨max (B i j).lo (3*D.lo-other.hi),min (B i j).hi (3*D.hi-other.lo)⟩
  else B i j

theorem transverseDiagMeanContractBox_contains {B : Box} {D : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hD : D.Contains (averageDiagonal Y)) :
    ∀ i j,(transverseDiagMeanContractBox B D i j).Contains (Y i j) := by
  intro i j
  by_cases h : i=j
  · have hm : (i,j)∈diagonalPositions :=
      Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Prod.ext rfl h⟩
    have hRest := entriesRange_contains hY (diagonalPositions.erase (i,j))
    have E : entriesSum Y (diagonalPositions.erase (i,j))+Y i j=entriesSum Y diagonalPositions :=
      Finset.sum_erase_add diagonalPositions (fun ij => Y ij.1 ij.2) hm
    rw [diagonalSum_eq] at E
    unfold transverseDiagMeanContractBox RatInterval.Contains
    rw [if_pos h]
    push_cast
    exact ⟨max_le (hY i j).1 (by linarith only [E,hRest.2,hD.1]),
      le_min (hY i j).2 (by linarith only [E,hRest.1,hD.2])⟩
  · simpa only [transverseDiagMeanContractBox,if_neg h] using hY i j

def transverseMeanContractBox (B : Box) (M : RatInterval) : Box :=
  fun i j => if i=j then B i j else offSubsetRange B {(i,j)} (M.scale 6)

theorem transverseMeanContractBox_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    ∀ i j,(transverseMeanContractBox B M i j).Contains (Y i j) := by
  intro i j
  by_cases h : i=j
  · simpa [transverseMeanContractBox,h] using hY i j
  have H := RatInterval.contains_scale hM (6:ℚ)
  have T : (M.scale 6).Contains (entriesSum Y offPositions) := by
    rw [offSum_eq]
    simpa only [Rat.cast_ofNat] using H
  have ss : ({(i,j)}:Finset Entry)⊆offPositions := by
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  simpa only [transverseMeanContractBox,if_neg h,entriesSum,Finset.sum_singleton] using
    offSubsetRange_contains hY ss T

def transverseMeanBoxAdmissible (B : Box) (M : RatInterval) : Prop :=
  6*M.lo≤(entriesRange B offPositions).hi ∧ (entriesRange B offPositions).lo≤6*M.hi

instance (B : Box) (M : RatInterval) : Decidable (transverseMeanBoxAdmissible B M) := by
  unfold transverseMeanBoxAdmissible
  infer_instance

theorem transverseMeanBoxAdmissible_of_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    transverseMeanBoxAdmissible B M := by
  have H := entriesRange_contains hY offPositions
  rw [offSum_eq] at H
  have L := (mul_le_mul_of_nonneg_left hM.1 (by norm_num : (0:ℝ)≤6)).trans H.2
  have U := H.1.trans (mul_le_mul_of_nonneg_left hM.2 (by norm_num : (0:ℝ)≤6))
  exact ⟨by exact_mod_cast L,by exact_mod_cast U⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice0

def P : RatInterval := ⟨(16/5:ℚ),(33/10:ℚ)⟩
def K : RatInterval := ⟨(11629/10000:ℚ),(11993/10000:ℚ)⟩
def M : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩
def D : RatInterval := ⟨(-18/25:ℚ),(-5/8:ℚ)⟩
def budget : ℝ := ((0:ℚ):ℝ)

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedSlack (i : Fin 104) := SeamIntegratedDiagSlackOn ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) P M D K budget (seedBox i)

end HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice0
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice0

local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)
open scoped BigOperators

theorem transverse_round_of_weighted_steps {n : ℕ} (c : TransverseTaylorCell n)
    (K : RatInterval) (a b : Fin 7) (r : Fin n → ℤ)
    (hStep : ∀ i : Fin n,
      (r i : ℚ) ≤ 1000 * transverseScale *
          (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) ∧
      1000 * transverseScale *
          (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) ≤ (r i : ℚ) + 1)
    (hLower : 1000 * ((c.rounded a b : ℚ) - 1) ≤ ∑ i : Fin n, (r i : ℚ))
    (hUpper : (∑ i : Fin n, (r i : ℚ)) + n ≤ 1000 * ((c.rounded a b : ℚ) + 1)) :
    |transverseScale * c.matrix K a b - (c.rounded a b : ℚ)| ≤ 1 := by
  have hMatrix : 1000 * (transverseScale * c.matrix K a b) =
      ∑ i : Fin n, 1000 * transverseScale *
        (TransverseTaylorCell.weightNumerator i * (c.path i).matrix K a b) := by
    rw [← Finset.mul_sum, TransverseTaylorCell.matrix, mul_assoc]
  have hlo : (∑ i : Fin n, (r i : ℚ)) ≤ 1000 * (transverseScale * c.matrix K a b) := by
    rw [hMatrix]
    exact Finset.sum_le_sum fun i _ ↦ (hStep i).1
  have hup : 1000 * (transverseScale * c.matrix K a b) ≤ (∑ i : Fin n, (r i : ℚ)) + n := by
    rw [hMatrix]
    calc
      _ ≤ ∑ i : Fin n, ((r i : ℚ) + 1) := Finset.sum_le_sum fun i _ ↦ (hStep i).2
      _ = _ := by simp [Finset.sum_add_distrib]
  apply abs_le.mpr
  constructor
  · linarith only [hLower, hlo]
  · linarith only [hUpper, hup]


private def path29_0 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-3999/6400:ℚ)⟩,⟨(651/800:ℚ),(41/50:ℚ)⟩,⟨(651/800:ℚ),(41/50:ℚ)⟩],![⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3999/6400:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩],![⟨(319/3200:ℚ),(257/1280:ℚ)⟩,⟨(3/32:ℚ),(39/200:ℚ)⟩,⟨(5227/3200:ℚ),(1053/640:ℚ)⟩],![⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3999/6400:ℚ)⟩],![⟨(319/3200:ℚ),(257/1280:ℚ)⟩,⟨(5227/3200:ℚ),(1053/640:ℚ)⟩,⟨(3/32:ℚ),(39/200:ℚ)⟩],![⟨(2623/1600:ℚ),(1321/800:ℚ)⟩,⟨(319/3200:ℚ),(257/1280:ℚ)⟩,⟨(319/3200:ℚ),(257/1280:ℚ)⟩],![⟨(1471/1600:ℚ),(6569/6400:ℚ)⟩,⟨(2923/3200:ℚ),(6531/6400:ℚ)⟩,⟨(2923/3200:ℚ),(6531/6400:ℚ)⟩]]
  powers := ![⟨![⟨(2118584153270,2220591006041),(3382184058553,3495135269596)⟩,⟨(5065476503562,5170960318469),(5195001925547,5299126995064)⟩,⟨(5065476503562,5170960318469),(5195001925547,5299126995064)⟩],![⟨(5426288237350,5687556398190),(6524274804310,6742159084868)⟩,⟨(7649592526398,7808888142830),(7726058782790,7880914626804)⟩,⟨(7649592526398,7808888142830),(7726058782790,7880914626804)⟩],⟨(14083219855665,14110305797335),(17842823001024,17900893075803)⟩⟩,⟨![⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩,⟨(2118584153270,2220591006041),(3382184058553,3495135269596)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩],![⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩,⟨(5426288237350,5687556398190),(6524274804310,6742159084868)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩],⟨(14563754553982,14594512324003),(18346474645068,18409059270252)⟩⟩,⟨![⟨(4960372893,6246694332),(50001888479,58710271914)⟩,⟨(4050468061,5132253323),(45406101694,53470070458)⟩,⟨(48075971570929,50493830966845),(49203372480015,51715378877846)⟩],![⟨(499152115595,628591994460),(1240338144189,1456356788166)⟩,⟨(460853255070,583936377946),(1194111813160,1406181997535)⟩,⟨(18018682222591,18924886271940),(18175990064847,19103938720164)⟩],⟨(141543837637668,143664474712160),(160628009151207,163150327726641)⟩⟩,⟨![⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩,⟨(2118584153270,2220591006041),(3382184058553,3495135269596)⟩],![⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩,⟨(5426288237350,5687556398190),(6524274804310,6742159084868)⟩],⟨(14563754553982,14594512324003),(18346474645068,18409059270252)⟩⟩,⟨![⟨(4960372893,6246694332),(50001888479,58710271914)⟩,⟨(48075971570929,50493830966845),(49203372480015,51715378877846)⟩,⟨(4050468061,5132253323),(45406101694,53470070458)⟩],![⟨(499152115595,628591994460),(1240338144189,1456356788166)⟩,⟨(18018682222591,18924886271940),(18175990064847,19103938720164)⟩,⟨(460853255070,583936377946),(1194111813160,1406181997535)⟩],⟨(141543837637668,143664474712160),(160628009151207,163150327726641)⟩⟩,⟨![⟨(48637426262111,51102061016631),(49773829752628,52333808518671)⟩,⟨(4960372893,6246694332),(50001888479,58710271914)⟩,⟨(4960372893,6246694332),(50001888479,58710271914)⟩],![⟨(18097307656731,19014363858960),(18254729282395,19193610609694)⟩,⟨(499152115595,628591994460),(1240338144189,1456356788166)⟩,⟨(499152115595,628591994460),(1240338144189,1456356788166)⟩],⟨(144348519540652,146527309782536),(163903297806146,166495906349214)⟩⟩,⟨![⟨(7577498816976,7641464647476),(10869804202669,10898171803211)⟩,⟨(7417202947522,7484663477157),(10669868604624,10691509895819)⟩,⟨(7417202947522,7484663477157),(10669868604624,10691509895819)⟩],![⟨(8964797770012,9040474553139),(10317705924941,10344632680449)⟩,⟨(8889605494455,8970457737428),(10246125044410,10266906872559)⟩,⟨(8889605494455,8970457737428),(10246125044410,10266906872559)⟩],⟨(39033088822672,39332526829817),(72252416738695,73058706077515)⟩⟩]
  eps := ![![(5073/100000:ℚ),(5073/100000:ℚ),(1/100:ℚ)],![(63/1250:ℚ),(1/100:ℚ),(63/1250:ℚ)],![(8411/20000:ℚ),(3193/100000:ℚ),(3201/100000:ℚ)],![(1/100:ℚ),(63/1250:ℚ),(63/1250:ℚ)],![(3193/100000:ℚ),(8411/20000:ℚ),(3201/100000:ℚ)],![(1591/50000:ℚ),(1591/50000:ℚ),(41207/100000:ℚ)],![(6371/100000:ℚ),(6371/100000:ℚ),(6391/100000:ℚ)]]

private def path29_1 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-1999/3200:ℚ)⟩,⟨(323/400:ℚ),(2623/3200:ℚ)⟩,⟨(323/400:ℚ),(2623/3200:ℚ)⟩],![⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-18/25:ℚ),(-1999/3200:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(159/1600:ℚ),(661/3200:ℚ)⟩,⟨(7/80:ℚ),(1247/6400:ℚ)⟩,⟨(2603/1600:ℚ),(2641/1600:ℚ)⟩],![⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-18/25:ℚ),(-1999/3200:ℚ)⟩],![⟨(159/1600:ℚ),(661/3200:ℚ)⟩,⟨(2603/1600:ℚ),(2641/1600:ℚ)⟩,⟨(7/80:ℚ),(1247/6400:ℚ)⟩],![⟨(1311/800:ℚ),(133/80:ℚ)⟩,⟨(159/1600:ℚ),(661/3200:ℚ)⟩,⟨(159/1600:ℚ),(661/3200:ℚ)⟩],![⟨(147/160:ℚ),(3321/3200:ℚ)⟩,⟨(1451/1600:ℚ),(3283/3200:ℚ)⟩,⟨(1451/1600:ℚ),(3283/3200:ℚ)⟩]]
  powers := ![⟨![⟨(2116836386975,2218814577733),(3382184058553,3495135269596)⟩,⟨(4938219070584,5044941088647),(5188471439936,5292667353721)⟩,⟨(4938219070584,5044941088647),(5188471439936,5292667353721)⟩],![⟨(5424524318846,5685849747278),(6524274804310,6742159084868)⟩,⟨(7573302258178,7736972214661),(7722231304813,7877310687357)⟩,⟨(7573302258178,7736972214661),(7722231304813,7877310687357)⟩],⟨(13589625700006,13613036591810),(17815230350756,17873055400321)⟩⟩,⟨![⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(2116836386975,2218814577733),(3382184058553,3495135269596)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩],![⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(5424524318846,5685849747278),(6524274804310,6742159084868)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩],⟨(14534662935040,14565195832329),(18863558768851,18930859789410)⟩⟩,⟨![⟨(4909243427,6184247376),(54912332032,64293155254)⟩,⟨(3225719316,4115529981),(45286148080,53333088518)⟩,⟨(47460618485655,49827467207009),(49713568605626,52268469227399)⟩],![⟨(497118910572,626228126954),(1286965561321,1506821392848)⟩,⟨(421318441414,537538609600),(1192868096219,1404830007825)⟩,⟨(17931846911956,18826103461689),(18246438273341,19184166901507)⟩],⟨(138496311819667,140554121605014),(163559980750179,166145203738269)⟩⟩,⟨![⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(2116836386975,2218814577733),(3382184058553,3495135269596)⟩],![⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(5424524318846,5685849747278),(6524274804310,6742159084868)⟩],⟨(14534662935040,14565195832329),(18863558768851,18930859789410)⟩⟩,⟨![⟨(4909243427,6184247376),(54912332032,64293155254)⟩,⟨(47460618485655,49827467207009),(49713568605626,52268469227399)⟩,⟨(3225719316,4115529981),(45286148080,53333088518)⟩],![⟨(497118910572,626228126954),(1286965561321,1506821392848)⟩,⟨(17931846911956,18826103461689),(18246438273341,19184166901507)⟩,⟨(421318441414,537538609600),(1192868096219,1404830007825)⟩],⟨(138496311819667,140554121605014),(163559980750179,166145203738269)⟩⟩,⟨![⟨(48578114594635,51037797624234),(50867136786963,53519673843803)⟩,⟨(4909243427,6184247376),(54912332032,64293155254)⟩,⟨(4909243427,6184247376),(54912332032,64293155254)⟩],![⟨(18089028609393,19004940580531),(18404074590794,19363780462454)⟩,⟨(497118910572,626228126954),(1286965561321,1506821392848)⟩,⟨(497118910572,626228126954),(1286965561321,1506821392848)⟩],⟨(144051145661625,146223755158023),(170264907204697,172995105880421)⟩⟩,⟨![⟨(7560512955090,7624853902164),(11261091085683,11302964433234)⟩,⟨(7242800422946,7313946433684),(10853926944542,10881756024877)⟩,⟨(7242800422946,7313946433684),(10853926944542,10881756024877)⟩],![⟨(8956875915142,9033100092341),(10455448730075,10494326369475)⟩,⟨(8806668697669,8893176582622),(10312051785071,10338491516886)⟩,⟨(8806668697669,8893176582622),(10312051785071,10338491516886)⟩],⟨(37964075267140,38249351490086),(75243175225084,76100158355477)⟩⟩]
  eps := ![![(67/1250:ℚ),(67/1250:ℚ),(1/100:ℚ)],![(1061/20000:ℚ),(1/100:ℚ),(1061/20000:ℚ)],![(8929/20000:ℚ),(1859/50000:ℚ),(373/10000:ℚ)],![(1/100:ℚ),(1061/20000:ℚ),(1061/20000:ℚ)],![(1859/50000:ℚ),(8929/20000:ℚ),(373/10000:ℚ)],![(923/25000:ℚ),(923/25000:ℚ),(4291/10000:ℚ)],![(707/10000:ℚ),(707/10000:ℚ),(7113/100000:ℚ)]]

private def path29_2 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-3997/6400:ℚ)⟩,⟨(641/800:ℚ),(1311/1600:ℚ)⟩,⟨(641/800:ℚ),(1311/1600:ℚ)⟩],![⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3997/6400:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩],![⟨(317/3200:ℚ),(1359/6400:ℚ)⟩,⟨(13/160:ℚ),(623/3200:ℚ)⟩,⟨(1037/640:ℚ),(5299/3200:ℚ)⟩],![⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3997/6400:ℚ)⟩],![⟨(317/3200:ℚ),(1359/6400:ℚ)⟩,⟨(1037/640:ℚ),(5299/3200:ℚ)⟩,⟨(13/160:ℚ),(623/3200:ℚ)⟩],![⟨(2621/1600:ℚ),(1339/800:ℚ)⟩,⟨(317/3200:ℚ),(1359/6400:ℚ)⟩,⟨(317/3200:ℚ),(1359/6400:ℚ)⟩],![⟨(1469/1600:ℚ),(1343/1280:ℚ)⟩,⟨(2881/3200:ℚ),(6601/6400:ℚ)⟩,⟨(2881/3200:ℚ),(6601/6400:ℚ)⟩]]
  powers := ![⟨![⟨(2115089625859,2217039126679),(3382184058553,3495135269596)⟩,⟨(4813207007764,4921049528733),(5181946678127,5286213128030)⟩,⟨(4813207007764,4921049528733),(5181946678127,5286213128030)⟩],![⟨(5422760532698,5684143181739),(6524274804310,6742159084868)⟩,⟨(7497188930540,7665167526337),(7718404264570,7873707022696)⟩,⟨(7497188930540,7665167526337),(7718404264570,7873707022696)⟩],⟨(13111693019217,13131642024647),(17787678211861,17845258837374)⟩⟩,⟨![⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩,⟨(2115089625859,2217039126679),(3382184058553,3495135269596)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩],![⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩,⟨(5422760532698,5684143181739),(6524274804310,6742159084868)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩],⟨(14505619460479,14535928185646),(19394370563682,19466596679775)⟩⟩,⟨![⟨(4858482432,6122230951),(60149260604,70230594513)⟩,⟨(2525905622,3246644845),(45166415509,53196348033)⟩,⟨(46850702113986,49167257214610),(50227390071192,52825669017979)⟩],![⟨(495087622765,623865745692),(1333986171486,1557569302628)⟩,⟨(382622390354,491799455514),(1191624678453,1403478234936)⟩,⟨(17845081628620,18727440120652),(18316931843702,19264472584160)⟩],⟨(135503005380603,137499479494352),(166537216746259,169186623563630)⟩⟩,⟨![⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩,⟨(2115089625859,2217039126679),(3382184058553,3495135269596)⟩],![⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩,⟨(5422760532698,5684143181739),(6524274804310,6742159084868)⟩],⟨(14505619460479,14535928185646),(19394370563682,19466596679775)⟩⟩,⟨![⟨(4858482432,6122230951),(60149260604,70230594513)⟩,⟨(46850702113986,49167257214610),(50227390071192,52825669017979)⟩,⟨(2525905622,3246644845),(45166415509,53196348033)⟩],![⟨(495087622765,623865745692),(1333986171486,1557569302628)⟩,⟨(17845081628620,18727440120652),(18316931843702,19264472584160)⟩,⟨(382622390354,491799455514),(1191624678453,1403478234936)⟩],⟨(135503005380603,137499479494352),(166537216746259,169186623563630)⟩⟩,⟨![⟨(48518852671988,50973590578516),(51976841866777,54724140225664)⟩,⟨(4858482432,6122230951),(60149260604,70230594513)⟩,⟨(4858482432,6122230951),(60149260604,70230594513)⟩],![⟨(18080750193537,18995518380219),(18553622158888,19534296125946)⟩,⟨(495087622765,623865745692),(1333986171486,1557569302628)⟩,⟨(495087622765,623865745692),(1333986171486,1557569302628)⟩],⟨(143754274023841,145920716721162),(176829873197734,179703488884861)⟩⟩,⟨![⟨(7543553648942,7608267997877),(11661954366037,11718120023204)⟩,⟨(7071276574499,7145925693009),(11040156455972,11074348950767)⟩,⟨(7071276574499,7145925693009),(11040156455972,11074348950767)⟩],![⟨(8948955676813,9025726634802),(10593494650741,10644514451547)⟩,⟨(8723911755792,8816007195091),(10378048847883,10410190727632)⟩,⟨(8723911755792,8816007195091),(10378048847883,10410190727632)⟩],⟨(36923803991903,37195463480250),(78341933893070,79252156959859)⟩⟩]
  eps := ![![(5649/100000:ℚ),(5649/100000:ℚ),(361/25000:ℚ)],![(5569/100000:ℚ),(1389/100000:ℚ),(5569/100000:ℚ)],![(47233/100000:ℚ),(2121/50000:ℚ),(213/5000:ℚ)],![(1389/100000:ℚ),(5569/100000:ℚ),(5569/100000:ℚ)],![(2121/50000:ℚ),(47233/100000:ℚ),(213/5000:ℚ)],![(2099/50000:ℚ),(2099/50000:ℚ),(44553/100000:ℚ)],![(1553/20000:ℚ),(1553/20000:ℚ),(1959/25000:ℚ)]]

private def path29_3 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-999/1600:ℚ)⟩,⟨(159/200:ℚ),(2621/3200:ℚ)⟩,⟨(159/200:ℚ),(2621/3200:ℚ)⟩],![⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-18/25:ℚ),(-999/1600:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(79/800:ℚ),(349/1600:ℚ)⟩,⟨(3/40:ℚ),(249/1280:ℚ)⟩,⟨(1291/800:ℚ),(1329/800:ℚ)⟩],![⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-18/25:ℚ),(-999/1600:ℚ)⟩],![⟨(79/800:ℚ),(349/1600:ℚ)⟩,⟨(1291/800:ℚ),(1329/800:ℚ)⟩,⟨(3/40:ℚ),(249/1280:ℚ)⟩],![⟨(131/80:ℚ),(337/200:ℚ)⟩,⟨(79/800:ℚ),(349/1600:ℚ)⟩,⟨(79/800:ℚ),(349/1600:ℚ)⟩],![⟨(367/400:ℚ),(1697/1600:ℚ)⟩,⟨(143/160:ℚ),(1659/1600:ℚ)⟩,⟨(143/160:ℚ),(1659/1600:ℚ)⟩]]
  powers := ![⟨![⟨(2113343869595,2215264652588),(3382184058553,3495135269596)⟩,⟨(4690417748714,4799265892454),(5175427637284,5279764315512)⟩,⟨(4690417748714,4799265892454),(5175427637284,5279764315512)⟩],![⟨(5420996878928,5682436701590),(6524274804310,6742159084868)⟩,⟨(7421253508508,7593474771494),(7714577662179,7870103632902)⟩,⟨(7421253508508,7593474771494),(7714577662179,7870103632902)⟩],⟨(12649011121516,12665702489657),(17760166535013,17817503336505)⟩⟩,⟨![⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(2113343869595,2215264652588),(3382184058553,3495135269596)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩],![⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(5420996878928,5682436701590),(6524274804310,6742159084868)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩],⟨(14476624067513,14506709319703),(19939210049741,20016576986370)⟩⟩,⟨![⟨(4808088402,6060643433),(65724602198,76534530396)⟩,⟨(1939555310,2513020568),(45046903748,53059848772)⟩,⟨(46246196149779,48513168739176),(50744850882903,53386995451859)⟩],![⟨(493058256405,621504854423),(1381392448580,1608594328531)⟩,⟨(344809833182,446759211814),(1190381560028,1402126679008)⟩,⟨(17758386599389,18628896587334),(18387470659472,19344855593994)⟩],⟨(132563115347917,134499716889944),(169560320351262,172275212031939)⟩⟩,⟨![⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(2113343869595,2215264652588),(3382184058553,3495135269596)⟩],![⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(5420996878928,5682436701590),(6524274804310,6742159084868)⟩],⟨(14476624067513,14506709319703),(19939210049741,20016576986370)⟩⟩,⟨![⟨(4808088402,6060643433),(65724602198,76534530396)⟩,⟨(46246196149779,48513168739176),(50744850882903,53386995451859)⟩,⟨(1939555310,2513020568),(45046903748,53059848772)⟩],![⟨(493058256405,621504854423),(1381392448580,1608594328531)⟩,⟨(17758386599389,18628896587334),(18387470659472,19344855593994)⟩,⟨(344809833182,446759211814),(1190381560028,1402126679008)⟩],⟨(132563115347917,134499716889944),(169560320351262,172275212031939)⟩⟩,⟨![⟨(48459640471404,50909439851543),(53103078238870,55947371463070)⟩,⟨(4808088402,6060643433),(65724602198,76534530396)⟩,⟨(4808088402,6060643433),(65724602198,76534530396)⟩],![⟨(18072472409356,18986097258312),(18703370898350,19705155971461)⟩,⟨(493058256405,621504854423),(1381392448580,1608594328531)⟩,⟨(493058256405,621504854423),(1381392448580,1608594328531)⟩],⟨(143457903957321,145618193777458),(183603342472513,186626394921169)⟩⟩,⟨![⟨(7526620875049,7591706914339),(12072520482809,12143786880279)⟩,⟨(6902604351111,6980577858356),(11228571034385,11269304948906)⟩,⟨(6902604351111,6980577858356),(11228571034385,11269304948906)⟩],![⟨(8941037055794,9018354181070),(10731841047788,10795193158128)⟩,⟨(8641335585528,8738950226119),(10444115934392,10482004079234)⟩,⟨(8641335585528,8738950226119),(10444115934392,10482004079234)⟩],⟨(35911614288600,36170184520368),(81551904993818,82518016427337)⟩⟩]
  eps := ![![(2969/50000:ℚ),(2969/50000:ℚ),(77/4000:ℚ)],![(729/12500:ℚ),(923/50000:ℚ),(729/12500:ℚ)],![(6227/12500:ℚ),(2383/50000:ℚ),(479/10000:ℚ)],![(923/50000:ℚ),(729/12500:ℚ),(729/12500:ℚ)],![(2383/50000:ℚ),(6227/12500:ℚ),(479/10000:ℚ)],![(47/1000:ℚ),(47/1000:ℚ),(46139/100000:ℚ)],![(1057/12500:ℚ),(1057/12500:ℚ),(107/1250:ℚ)]]

private def path29_4 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-799/1280:ℚ)⟩,⟨(631/800:ℚ),(131/160:ℚ)⟩,⟨(631/800:ℚ),(131/160:ℚ)⟩],![⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(-18/25:ℚ),(-799/1280:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩],![⟨(63/640:ℚ),(1433/6400:ℚ)⟩,⟨(11/160:ℚ),(311/1600:ℚ)⟩,⟨(5143/3200:ℚ),(5333/3200:ℚ)⟩],![⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(-18/25:ℚ),(-799/1280:ℚ)⟩],![⟨(63/640:ℚ),(1433/6400:ℚ)⟩,⟨(5143/3200:ℚ),(5333/3200:ℚ)⟩,⟨(11/160:ℚ),(311/1600:ℚ)⟩],![⟨(2619/1600:ℚ),(1357/800:ℚ)⟩,⟨(63/640:ℚ),(1433/6400:ℚ)⟩,⟨(63/640:ℚ),(1433/6400:ℚ)⟩],![⟨(1467/1600:ℚ),(6861/6400:ℚ)⟩,⟨(2839/3200:ℚ),(6671/6400:ℚ)⟩,⟨(2839/3200:ℚ),(6671/6400:ℚ)⟩]]
  powers := ![⟨![⟨(2111599117857,2213491155166),(3382184058553,3495135269596)⟩,⟨(4569828779792,4679570464318),(5168914314569,5273320913690)⟩,⟨(4569828779792,4679570464318),(5168914314569,5273320913690)⟩],![⟨(5419233357559,5680730306849),(6524274804310,6742159084868)⟩,⟨(7345496969988,7521894653578),(7710751497756,7866500518062)⟩,⟨(7345496969988,7521894653578),(7710751497756,7866500518062)⟩],⟨(12201177417978,12214806753502),(17732695270939,17789788847313)⟩⟩,⟨![⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩,⟨(2111599117857,2213491155166),(3382184058553,3495135269596)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩],![⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩,⟨(5419233357559,5680730306849),(6524274804310,6742159084868)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩],⟨(14447676693434,14477539170331),(20498382121930,20581112801276)⟩⟩,⟨![⟨(4758059832,5999483201),(71650382660,83216968815)⟩,⟨(1455458805,1902272144),(44927612569,52923590500)⟩,⟨(45647074308189,47865169569395),(51265965055938,53952465747877)⟩],![⟨(491030815748,619145456919),(1429177207086,1659890577740)⟩,⟨(307931780576,402464188833),(1189138741114,1400775340180)⟩,⟨(17671762052728,18530473202577),(18458054604861,19425315757826)⟩],⟨(129675849217376,131554013224303),(172629901458201,175411600956093)⟩⟩,⟨![⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩,⟨(2111599117857,2213491155166),(3382184058553,3495135269596)⟩],![⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩,⟨(5419233357559,5680730306849),(6524274804310,6742159084868)⟩],⟨(14447676693434,14477539170331),(20498382121930,20581112801276)⟩⟩,⟨![⟨(4758059832,5999483201),(71650382660,83216968815)⟩,⟨(45647074308189,47865169569395),(51265965055938,53952465747877)⟩,⟨(1455458805,1902272144),(44927612569,52923590500)⟩],![⟨(491030815748,619145456919),(1429177207086,1659890577740)⟩,⟨(17671762052728,18530473202577),(18458054604861,19425315757826)⟩,⟨(307931780576,402464188833),(1189138741114,1400775340180)⟩],⟨(129675849217376,131554013224303),(172629901458201,175411600956093)⟩⟩,⟨![⟨(48400477970119,50845345415381),(54245979329292,57189531685461)⟩,⟨(4758059832,5999483201),(71650382660,83216968815)⟩,⟨(4758059832,5999483201),(71650382660,83216968815)⟩],![⟨(18064195257043,18976677215097),(18853319733940,19876358388800)⟩,⟨(491030815748,619145456919),(1429177207086,1659890577740)⟩,⟨(491030815748,619145456919),(1429177207086,1659890577740)⟩],⟨(143162034792747,145316185633112),(190590557479105,193769264058210)⟩⟩,⟨![⟨(7509714609935,7575170631275),(12492916150292,12580113796102)⟩,⟨(6736756760804,6817879567032),(11419184589992,11466640320617)⟩,⟨(6736756760804,6817879567032),(11419184589992,11466640320617)⟩],![⟨(8933120052857,9010982731692),(10870485333209,10946358789692)⟩,⟨(8558941115011,8662006335597),(10510252748981,10553931149950)⟩,⟨(8558941115011,8662006335597),(10510252748981,10553931149950)⟩],⟨(34926857331983,35172848658900),(84876372891506,85901126535292)⟩⟩]
  eps := ![![(6229/100000:ℚ),(6229/100000:ℚ),(2409/100000:ℚ)],![(1219/20000:ℚ),(23/1000:ℚ),(1219/20000:ℚ)],![(52393/100000:ℚ),(529/10000:ℚ),(2661/50000:ℚ)],![(23/1000:ℚ),(1219/20000:ℚ),(1219/20000:ℚ)],![(529/10000:ℚ),(52393/100000:ℚ),(2661/50000:ℚ)],![(5199/100000:ℚ),(5199/100000:ℚ),(5959/12500:ℚ)],![(1143/12500:ℚ),(1143/12500:ℚ),(1857/20000:ℚ)]]

private def path29_5 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-1997/3200:ℚ)⟩,⟨(313/400:ℚ),(2619/3200:ℚ)⟩,⟨(313/400:ℚ),(2619/3200:ℚ)⟩],![⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-18/25:ℚ),(-1997/3200:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(157/1600:ℚ),(147/640:ℚ)⟩,⟨(1/16:ℚ),(1243/6400:ℚ)⟩,⟨(2561/1600:ℚ),(107/64:ℚ)⟩],![⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-18/25:ℚ),(-1997/3200:ℚ)⟩],![⟨(157/1600:ℚ),(147/640:ℚ)⟩,⟨(2561/1600:ℚ),(107/64:ℚ)⟩,⟨(1/16:ℚ),(1243/6400:ℚ)⟩],![⟨(1309/800:ℚ),(683/400:ℚ)⟩,⟨(157/1600:ℚ),(147/640:ℚ)⟩,⟨(157/1600:ℚ),(147/640:ℚ)⟩],![⟨(733/800:ℚ),(3467/3200:ℚ)⟩,⟨(1409/1600:ℚ),(3353/3200:ℚ)⟩,⟨(1409/1600:ℚ),(3353/3200:ℚ)⟩]]
  powers := ![⟨![⟨(2109855370318,2211718634119),(3382184058553,3495135269596)⟩,⟨(4451417640392,4561943559810),(5162406707149,5266882920088)⟩,⟨(4451417640392,4561943559810),(5162406707149,5266882920088)⟩],![⟨(5417469968615,5679023997532),(6524274804310,6742159084868)⟩,⟨(7269920306044,7450427886062),(7706925771419,7862897678257)⟩,⟨(7269920306044,7450427886062),(7706925771419,7862897678257)⟩],⟨(11767797323642,11778551851466),(17705264370414,17762115319445)⟩⟩,⟨![⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(2109855370318,2211718634119),(3382184058553,3495135269596)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩],![⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(5417469968615,5679023997532),(6524274804310,6742159084868)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩],⟨(14418777275570,14448417673399),(21072196595914,21160521312356)⟩⟩,⟨![⟨(4708395219,5938748631),(77938723856,90289979507)⟩,⟨(1062683792,1402219673),(44808541740,52787572988)⟩,⟨(45053310325743,47223227533228),(51790746614443,54522097141399)⟩],![⟨(489005305070,616787556971),(1477333578229,1711452432115)⟩,⟨(272047051029,358968235938),(1187896221880,1399424218591)⟩,⟨(17585208218782,18432170309588),(18528683564743,19505852903413)⟩],⟨(126840424903559,128661558798264),(175746576688944,178596429183445)⟩⟩,⟨![⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(2109855370318,2211718634119),(3382184058553,3495135269596)⟩],![⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(5417469968615,5679023997532),(6524274804310,6742159084868)⟩],⟨(14418777275570,14448417673399),(21072196595914,21160521312356)⟩⟩,⟨![⟨(4708395219,5938748631),(77938723856,90289979507)⟩,⟨(45053310325743,47223227533228),(51790746614443,54522097141399)⟩,⟨(1062683792,1402219673),(44808541740,52787572988)⟩],![⟨(489005305070,616787556971),(1477333578229,1711452432115)⟩,⟨(17585208218782,18432170309588),(18528683564743,19505852903413)⟩,⟨(272047051029,358968235938),(1187896221880,1399424218591)⟩],⟨(126840424903559,128661558798264),(175746576688944,178596429183445)⟩⟩,⟨![⟨(48341365145371,50781307242103),(55405678742374,58450785351357)⟩,⟨(4708395219,5938748631),(77938723856,90289979507)⟩,⟨(4708395219,5938748631),(77938723856,90289979507)⟩],![⟨(18055918736791,18967258250863),(19003467603265,20047901785932)⟩,⟨(489005305070,616787556971),(1477333578229,1711452432115)⟩,⟨(489005305070,616787556971),(1477333578229,1711452432115)⟩],⟨(142866665861470,145014691595027),(197796857540722,201137638062976)⟩⟩,⟨![⟨(7492834830126,7558659128414),(12923268355626,13027250043152)⟩,⟨(6573706870991,6657807490628),(11612011047690,11666371393039)⟩,⟨(6573706870991,6657807490628),(11612011047690,11666371393039)⟩],![⟨(8925204668773,9003612287214),(11009424968618,11098007713743)⟩,⟨(8476729284035,8585176192190),(10576458998827,10625971521799)⟩,⟨(8476729284035,8585176192190),(10576458998827,10625971521799)⟩],⟨(33968896043701,34202802128676),(88318695098892,89404953402314)⟩⟩]
  eps := ![![(3261/50000:ℚ),(3261/50000:ℚ),(1449/50000:ℚ)],![(1589/25000:ℚ),(2751/100000:ℚ),(1589/25000:ℚ)],![(54961/100000:ℚ),(2907/50000:ℚ),(1171/20000:ℚ)],![(2751/100000:ℚ),(1589/25000:ℚ),(1589/25000:ℚ)],![(2907/50000:ℚ),(54961/100000:ℚ),(1171/20000:ℚ)],![(2847/50000:ℚ),(2847/50000:ℚ),(49153/100000:ℚ)],![(9829/100000:ℚ),(9829/100000:ℚ),(10011/100000:ℚ)]]

private def path29_6 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-3993/6400:ℚ)⟩,⟨(621/800:ℚ),(1309/1600:ℚ)⟩,⟨(621/800:ℚ),(1309/1600:ℚ)⟩],![⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(-18/25:ℚ),(-3993/6400:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩],![⟨(313/3200:ℚ),(1507/6400:ℚ)⟩,⟨(9/160:ℚ),(621/3200:ℚ)⟩,⟨(5101/3200:ℚ),(5367/3200:ℚ)⟩],![⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(-18/25:ℚ),(-3993/6400:ℚ)⟩],![⟨(313/3200:ℚ),(1507/6400:ℚ)⟩,⟨(5101/3200:ℚ),(5367/3200:ℚ)⟩,⟨(9/160:ℚ),(621/3200:ℚ)⟩],![⟨(2617/1600:ℚ),(55/32:ℚ)⟩,⟨(313/3200:ℚ),(1507/6400:ℚ)⟩,⟨(313/3200:ℚ),(1507/6400:ℚ)⟩],![⟨(293/320:ℚ),(7007/6400:ℚ)⟩,⟨(2797/3200:ℚ),(6741/6400:ℚ)⟩,⟨(2797/3200:ℚ),(6741/6400:ℚ)⟩]]
  powers := ![⟨![⟨(2108112626651,2209947089155),(3382184058553,3495135269596)⟩,⟨(4335161923240,4446365525585),(5155904812186,5260450332227)⟩,⟨(4335161923240,4446365525585),(5155904812186,5260450332227)⟩],![⟨(5415706712119,5677317773656),(6524274804310,6742159084868)⟩,⟨(7194524521184,7379075192664),(7703100483284,7859295113573)⟩,⟨(7194524521184,7379075192664),(7703100483284,7859295113573)⟩],⟨(11348484159079,11356542983718),(17677873784243,17734482702582)⟩⟩,⟨![⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩,⟨(2108112626651,2209947089155),(3382184058553,3495135269596)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩],![⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩,⟨(5415706712119,5677317773656),(6524274804310,6742159084868)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩],⟨(14389925751320,14419344764847),(21660968254210,21755124852062)⟩⟩,⟨![⟨(4659093063,5878438103),(84601841928,97765694711)⟩,⟨(750592702,1000903220),(44689691031,52651796001)⟩,⟨(44464877960406,46587310498022),(52319209591507,55095906884280)⟩],![⟨(486981728672,614431158395),(1525854988353,1763274528782)⟩,⟨(237224360642,316334844323),(1186654002493,1398073314382)⟩,⟨(17498725329391,18333988253963),(18599357424654,19586466859443)⟩],⟨(124056070698367,125821554734728),(178910969442033,181830342646752)⟩⟩,⟨![⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩,⟨(2108112626651,2209947089155),(3382184058553,3495135269596)⟩],![⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩,⟨(5415706712119,5677317773656),(6524274804310,6742159084868)⟩],⟨(14389925751320,14419344764847),(21660968254210,21755124852062)⟩⟩,⟨![⟨(4659093063,5878438103),(84601841928,97765694711)⟩,⟨(44464877960406,46587310498022),(52319209591507,55095906884280)⟩,⟨(750592702,1000903220),(44689691031,52651796001)⟩],![⟨(486981728672,614431158395),(1525854988353,1763274528782)⟩,⟨(17498725329391,18333988253963),(18599357424654,19586466859443)⟩,⟨(237224360642,316334844323),(1186654002493,1398073314382)⟩],⟨(124056070698367,125821554734728),(178910969442033,181830342646752)⟩⟩,⟨![⟨(48282301974400,50717325303782),(56582310259791,59731297246827)⟩,⟨(4659093063,5878438103),(84601841928,97765694711)⟩,⟨(4659093063,5878438103),(84601841928,97765694711)⟩],![⟨(18047642848793,18957840365899),(19153813456537,20219784588679)⟩,⟨(486981728672,614431158395),(1525854988353,1763274528782)⟩,⟨(486981728672,614431158395),(1525854988353,1763274528782)⟩],⟨(142571796495524,144713710970817),(205227679968743,208737161593787)⟩⟩,⟨![⟨(7475981512154,7542172385487),(13363704356473,13485345371153)⟩,⟨(6413427808785,6500338335222),(11807064346992,11868514519030)⟩,⟨(6413427808785,6500338335222),(11807064346992,11868514519030)⟩],![⟨(8917290904316,8996242848185),(11148657463785,11250136362902)⟩,⟨(8394701044285,8508460473530),(10642734393858,10698124780515)⟩,⟨(8394701044285,8508460473530),(10642734393858,10698124780515)⟩],⟨(33037104956643,33259403203496),(91882303318393,93033040594875)⟩⟩]
  eps := ![![(1363/20000:ℚ),(1363/20000:ℚ),(3391/100000:ℚ)],![(6617/100000:ℚ),(3199/100000:ℚ),(6617/100000:ℚ)],![(57521/100000:ℚ),(3169/50000:ℚ),(6389/100000:ℚ)],![(3199/100000:ℚ),(6617/100000:ℚ),(6617/100000:ℚ)],![(3169/50000:ℚ),(57521/100000:ℚ),(6389/100000:ℚ)],![(3093/50000:ℚ),(3093/50000:ℚ),(25293/50000:ℚ)],![(1051/10000:ℚ),(1051/10000:ℚ),(10737/100000:ℚ)]]

private def path29_7 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-499/800:ℚ)⟩,⟨(77/100:ℚ),(2617/3200:ℚ)⟩,⟨(77/100:ℚ),(2617/3200:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-18/25:ℚ),(-499/800:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(39/400:ℚ),(193/800:ℚ)⟩,⟨(1/20:ℚ),(1241/6400:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-18/25:ℚ),(-499/800:ℚ)⟩],![⟨(39/400:ℚ),(193/800:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(1/20:ℚ),(1241/6400:ℚ)⟩],![⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(39/400:ℚ),(193/800:ℚ)⟩,⟨(39/400:ℚ),(193/800:ℚ)⟩],![⟨(183/200:ℚ),(177/160:ℚ)⟩,⟨(347/400:ℚ),(847/800:ℚ)⟩,⟨(347/400:ℚ),(847/800:ℚ)⟩]]
  powers := ![⟨![⟨(2106370886529,2208176519979),(3382184058553,3495135269596)⟩,⟨(4221039274687,4332816739669),(5149408626845,5254023147633)⟩,⟨(4221039274687,4332816739669),(5149408626845,5254023147633)⟩],![⟨(5413943588094,5675611635239),(6524274804310,6742159084868)⟩,⟨(7119310633645,7307837307587),(7699275633468,7855692824094)⟩,⟨(7119310633645,7307837307587),(7699275633468,7855692824094)⟩],⟨(10942859052353,10948393412033),(17650523463300,17706890946473)⟩⟩,⟨![⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(2106370886529,2208176519979),(3382184058553,3495135269596)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩],![⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(5413943588094,5675611635239),(6524274804310,6742159084868)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩],⟨(14361122058144,14390320380682),(22265016892423,22365250946387)⟩⟩,⟨![⟨(4610151862,5818549996),(91652045628,105656307904)⟩,⟨(508863163,686600341),(44571060213,52516259308)⟩,⟨(43881750991654,45957386370623),(52851368029140,55673912244831)⟩],![⟨(484960090878,612076265026),(1574735139282,1815351742533)⟩,⟨(203545265767,274640135828),(1185412083122,1396722627692)⟩,⟨(17412313618114,18235927383719),(18670076070779,19667157455525)⟩],⟨(121322025239975,123033212943060),(182123709940955,185113994415595)⟩⟩,⟨![⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(2106370886529,2208176519979),(3382184058553,3495135269596)⟩],![⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(5413943588094,5675611635239),(6524274804310,6742159084868)⟩],⟨(14361122058144,14390320380682),(22265016892423,22365250946387)⟩⟩,⟨![⟨(4610151862,5818549996),(91652045628,105656307904)⟩,⟨(43881750991654,45957386370623),(52851368029140,55673912244831)⟩,⟨(508863163,686600341),(44571060213,52516259308)⟩],![⟨(484960090878,612076265026),(1574735139282,1815351742533)⟩,⟨(17412313618114,18235927383719),(18670076070779,19667157455525)⟩,⟨(203545265767,274640135828),(1185412083122,1396722627692)⟩],⟨(121322025239975,123033212943060),(182123709940955,185113994415595)⟩⟩,⟨![⟨(48223288434447,50653399572496),(57776007839621,61031232483978)⟩,⟨(4610151862,5818549996),(91652045628,105656307904)⟩,⟨(4610151862,5818549996),(91652045628,105656307904)⟩],![⟨(18039367593242,18948423560493),(19304356256346,20392005240396)⟩,⟨(484960090878,612076265026),(1574735139282,1815351742533)⟩,⟨(484960090878,612076265026),(1574735139282,1815351742533)⟩],⟨(142277426027563,144413243068752),(212888561182499,216573583398855)⟩⟩,⟨![⟨(7459154632558,7525710382227),(13814351678735,13954550003551)⟩,⟨(6255892761312,6345448841583),(12004358441971,12073086077073)⟩,⟨(6255892761312,6345448841583),(12004358441971,12073086077073)⟩],![⟨(8909378760259,8988874415154),(11288180375231,11402741233072)⟩,⟨(8312857359583,8431859866399),(10709078646715,10770390515489)⟩,⟨(8312857359583,8431859866399),(10709078646715,10770390515489)⟩],⟨(32130870079768,32342022055280),(95570704488756,96789010240284)⟩⟩]
  eps := ![![(711/10000:ℚ),(711/10000:ℚ),(3887/100000:ℚ)],![(6877/100000:ℚ),(729/20000:ℚ),(6877/100000:ℚ)],![(60069/100000:ℚ),(3431/50000:ℚ),(1731/25000:ℚ)],![(729/20000:ℚ),(6877/100000:ℚ),(6877/100000:ℚ)],![(3431/50000:ℚ),(60069/100000:ℚ),(1731/25000:ℚ)],![(3337/50000:ℚ),(3337/50000:ℚ),(51973/100000:ℚ)],![(2797/25000:ℚ),(2797/25000:ℚ),(2293/20000:ℚ)]]

private def path29_8 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-3991/6400:ℚ)⟩,⟨(611/800:ℚ),(327/400:ℚ)⟩,⟨(611/800:ℚ),(327/400:ℚ)⟩],![⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3991/6400:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩],![⟨(311/3200:ℚ),(1581/6400:ℚ)⟩,⟨(7/160:ℚ),(31/160:ℚ)⟩,⟨(5059/3200:ℚ),(5401/3200:ℚ)⟩],![⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3991/6400:ℚ)⟩],![⟨(311/3200:ℚ),(1581/6400:ℚ)⟩,⟨(5059/3200:ℚ),(5401/3200:ℚ)⟩,⟨(7/160:ℚ),(31/160:ℚ)⟩],![⟨(523/320:ℚ),(1393/800:ℚ)⟩,⟨(311/3200:ℚ),(1581/6400:ℚ)⟩,⟨(311/3200:ℚ),(1581/6400:ℚ)⟩],![⟨(1463/1600:ℚ),(7153/6400:ℚ)⟩,⟨(551/640:ℚ),(6811/6400:ℚ)⟩,⟨(551/640:ℚ),(6811/6400:ℚ)⟩]]
  powers := ![⟨![⟨(2104630149625,2206406926300),(3382184058553,3495135269596)⟩,⟨(4109027395018,4221277611660),(5142918148292,5247601363827)⟩,⟨(4109027395018,4221277611660),(5142918148292,5247601363827)⟩],![⟨(5412180596563,5673905582298),(6524274804310,6742159084868)⟩,⟨(7044279675700,7236714975750),(7695451222090,7852090809903)⟩,⟨(7044279675700,7236714975750),(7695451222090,7852090809903)⟩],⟨(10550550841462,10553724357033),(17623213358479,17679340000889)⟩⟩,⟨![⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩,⟨(2104630149625,2206406926300),(3382184058553,3495135269596)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩],![⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩,⟨(5412180596563,5673905582298),(6524274804310,6742159084868)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩],⟨(14332366133553,14361344456959),(22884667365579,22991232363947)⟩⟩,⟨![⟨(4561570120,5759082692),(99101734718,113974072595)⟩,⟨(327512279,447847119),(44452649055,52380962676)⟩,⟨(43303903220540,45333423097490),(53387235978253,56256130507776)⟩],![⟨(482940396034,609722880723),(1623967990421,1867679169829)⟩,⟨(171108456833,233977269691),(1184170463938,1395372158662)⟩,⟨(17325973320249,18137988049313),(18740839389953,19747924522184)⟩],⟨(118637537495429,120295756097373),(185385435282581,188448044747990)⟩⟩,⟨![⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩,⟨(2104630149625,2206406926300),(3382184058553,3495135269596)⟩],![⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩,⟨(5412180596563,5673905582298),(6524274804310,6742159084868)⟩],⟨(14332366133553,14361344456959),(22884667365579,22991232363947)⟩⟩,⟨![⟨(4561570120,5759082692),(99101734718,113974072595)⟩,⟨(43303903220540,45333423097490),(53387235978253,56256130507776)⟩,⟨(327512279,447847119),(44452649055,52380962676)⟩],![⟨(482940396034,609722880723),(1623967990421,1867679169829)⟩,⟨(17325973320249,18137988049313),(18740839389953,19747924522184)⟩,⟨(171108456833,233977269691),(1184170463938,1395372158662)⟩],⟨(118637537495429,120295756097373),(185385435282581,188448044747990)⟩⟩,⟨![⟨(48164324502755,50589530020326),(58986905615423,62350756499460)⟩,⟨(4561570120,5759082692),(99101734718,113974072595)⟩,⟨(4561570120,5759082692),(99101734718,113974072595)⟩],![⟨(18031092970332,18939007834934),(19455094977435,20564562201664)⟩,⟨(482940396034,609722880723),(1623967990421,1867679169829)⟩,⟨(482940396034,609722880723),(1623967990421,1867679169829)⟩],⟨(141983553790955,144113287197847),(220785137833791,224652757520193)⟩⟩,⟨![⟨(7442354167878,7509273098373),(14275338114315,14435014634056)⟩,⟨(6101074976025,6193115785384),(12203907301195,12280102471181)⟩,⟨(6101074976025,6193115785384),(12203907301195,12280102471181)⟩],![⟨(8901468237377,8981506988671),(11427991304874,11555818881677)⟩,⟨(8231199206128,8355375066924),(10775491472711,10842768319723)⟩,⟨(8231199206128,8355375066924),(10775491472711,10842768319723)⟩],⟨(31249588763401,31450040611744),(99387481837289,100676564145846)⟩⟩]
  eps := ![![(3703/50000:ℚ),(3703/50000:ℚ),(1097/25000:ℚ)],![(1427/20000:ℚ),(4087/100000:ℚ),(1427/20000:ℚ)],![(15651/25000:ℚ),(1477/20000:ℚ),(7459/100000:ℚ)],![(4087/100000:ℚ),(1427/20000:ℚ),(1427/20000:ℚ)],![(1477/20000:ℚ),(15651/25000:ℚ),(7459/100000:ℚ)],![(3579/50000:ℚ),(3579/50000:ℚ),(10663/20000:ℚ)],![(5931/50000:ℚ),(5931/50000:ℚ),(12193/100000:ℚ)]]

private def path29_9 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-399/640:ℚ)⟩,⟨(303/400:ℚ),(523/640:ℚ)⟩,⟨(303/400:ℚ),(523/640:ℚ)⟩],![⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-18/25:ℚ),(-399/640:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(31/320:ℚ),(809/3200:ℚ)⟩,⟨(3/80:ℚ),(1239/6400:ℚ)⟩,⟨(2519/1600:ℚ),(2709/1600:ℚ)⟩],![⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-18/25:ℚ),(-399/640:ℚ)⟩],![⟨(31/320:ℚ),(809/3200:ℚ)⟩,⟨(2519/1600:ℚ),(2709/1600:ℚ)⟩,⟨(3/80:ℚ),(1239/6400:ℚ)⟩],![⟨(1307/800:ℚ),(701/400:ℚ)⟩,⟨(31/320:ℚ),(809/3200:ℚ)⟩,⟨(31/320:ℚ),(809/3200:ℚ)⟩],![⟨(731/800:ℚ),(3613/3200:ℚ)⟩,⟨(1367/1600:ℚ),(3423/3200:ℚ)⟩,⟨(1367/1600:ℚ),(3423/3200:ℚ)⟩]]
  powers := ![⟨![⟨(2102890415614,2204638307822),(3382184058553,3495135269596)⟩,⟨(3999104038752,4111728582935),(5136433373691,5241184978333)⟩,⟨(3999104038752,4111728582935),(5136433373691,5241184978333)⟩],![⟨(5410417737550,5672199614850),(6524274804310,6742159084868)⟩,⟨(6969432693967,7165708953039),(7691627249265,7848489071086)⟩,⟨(6969432693967,7165708953039),(7691627249265,7848489071086)⟩],⟨(10171195977175,10172164895877),(17595943420733,17651829815663)⟩⟩,⟨![⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(2102890415614,2204638307822),(3382184058553,3495135269596)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩],![⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(5410417737550,5672199614850),(6524274804310,6742159084868)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩],⟨(14303657915130,14332416929813),(23520249634581,23633407165191)⟩⟩,⟨![⟨(4513346339,5700034572),(106963398436,122731301171)⟩,⟨(196926055,273463935),(44334457327,52245905874)⟩,⟨(42731308469774,44715388664808),(53926827498629,56842578974225)⟩],![⟨(480922648513,607371009366),(1673547742416,1920252114241)⟩,⟨(140036306644,194463241752),(1182929145109,1394021907432)⟩,⟨(17239704672849,18040170603676),(18811647269650,19828767890854)⟩],⟨(116001866761860,117608417633769),(188696789486023,191833161142439)⟩⟩,⟨![⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(2102890415614,2204638307822),(3382184058553,3495135269596)⟩],![⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(5410417737550,5672199614850),(6524274804310,6742159084868)⟩],⟨(14303657915130,14332416929813),(23520249634581,23633407165191)⟩⟩,⟨![⟨(4513346339,5700034572),(106963398436,122731301171)⟩,⟨(42731308469774,44715388664808),(53926827498629,56842578974225)⟩,⟨(196926055,273463935),(44334457327,52245905874)⟩],![⟨(480922648513,607371009366),(1673547742416,1920252114241)⟩,⟨(17239704672849,18040170603676),(18811647269650,19828767890854)⟩,⟨(140036306644,194463241752),(1182929145109,1394021907432)⟩],⟨(116001866761860,117608417633769),(188696789486023,191833161142439)⟩⟩,⟨![⟨(48105410156568,50525716619354),(60215137895321,63690035052986)⟩,⟨(4513346339,5700034572),(106963398436,122731301171)⟩,⟨(4513346339,5700034572),(106963398436,122731301171)⟩],![⟨(18022818980255,18929593189511),(19606028606476,20737453949988)⟩,⟨(480922648513,607371009366),(1673547742416,1920252114241)⟩,⟨(480922648513,607371009366),(1673547742416,1920252114241)⟩],⟨(141690179119689,143813842667768),(228923147936113,232980644502828)⟩⟩,⟨![⟨(7425580094660,7492860513663),(14746791718921,14926890423243)⟩,⟨(5948947761020,6043315977407),(12405724907674,12489580130808)⟩,⟨(5948947761020,6043315977407),(12405724907674,12489580130808)⟩],![⟨(8893559336446,8974140569286),(11568087898733,11709365925964)⟩,⟨(8149727572759,8279006780776),(10841972589796,10915257789774)⟩,⟨(8149727572759,8279006780776),(10841972589796,10915257789774)⟩],⟨(30392669565048,30582852414674),(103336295937647,104699484924273)⟩⟩]
  eps := ![![(963/12500:ℚ),(963/12500:ℚ),(4893/100000:ℚ)],![(7393/100000:ℚ),(4527/100000:ℚ),(7393/100000:ℚ)],![(521/800:ℚ),(7909/100000:ℚ),(1999/25000:ℚ)],![(4527/100000:ℚ),(7393/100000:ℚ),(7393/100000:ℚ)],![(7909/100000:ℚ),(521/800:ℚ),(1999/25000:ℚ)],![(191/2500:ℚ),(191/2500:ℚ),(6827/12500:ℚ)],![(12533/100000:ℚ),(12533/100000:ℚ),(6461/50000:ℚ)]]

private def path29_10 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-3989/6400:ℚ)⟩,⟨(601/800:ℚ),(1307/1600:ℚ)⟩,⟨(601/800:ℚ),(1307/1600:ℚ)⟩],![⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3989/6400:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩],![⟨(309/3200:ℚ),(331/1280:ℚ)⟩,⟨(1/32:ℚ),(619/3200:ℚ)⟩,⟨(5017/3200:ℚ),(1087/640:ℚ)⟩],![⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3989/6400:ℚ)⟩],![⟨(309/3200:ℚ),(331/1280:ℚ)⟩,⟨(5017/3200:ℚ),(1087/640:ℚ)⟩,⟨(1/32:ℚ),(619/3200:ℚ)⟩],![⟨(2613/1600:ℚ),(1411/800:ℚ)⟩,⟨(309/3200:ℚ),(331/1280:ℚ)⟩,⟨(309/3200:ℚ),(331/1280:ℚ)⟩],![⟨(1461/1600:ℚ),(7299/6400:ℚ)⟩,⟨(2713/3200:ℚ),(6881/6400:ℚ)⟩,⟨(2713/3200:ℚ),(6881/6400:ℚ)⟩]]
  powers := ![⟨![⟨(2101151684167,2202870664255),(3382184058553,3495135269596)⟩,⟨(3891247014953,4004150126855),(5129954300209,5234773988676)⟩,⟨(3891247014953,4004150126855),(5129954300209,5234773988676)⟩],![⟨(5408655011078,5670493732911),(6524274804310,6742159084868)⟩,⟨(6894770749722,7094820006553),(7687803715112,7844887607725)⟩,⟨(6894770749722,7094820006553),(7687803715112,7844887607725)⟩],⟨(9803351860433,9804438426310),(17568713601060,17624360340674)⟩⟩,⟨![⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩,⟨(2101151684167,2202870664255),(3382184058553,3495135269596)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩],![⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩,⟨(5408655011078,5670493732911),(6524274804310,6742159084868)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩],⟨(14274997340502,14303537735419),(24172098812774,24292118751746)⟩⟩,⟨![⟨(4465479022,5641404020),(115249614030,131940363795)⟩,⟨(107895931,152587892),(44216484799,52111088670)⟩,⟨(42163940583784,44103251098604),(54470156658909,57433274961628)⟩],![⟨(478906852709,605020654859),(1723468822203,1973066073148)⟩,⟨(110485434559,156250000002),(1181688126806,1392671874143)⟩,⟨(17153507914745,17942475402238),(18882499597982,19909687393867)⟩],⟨(113414282693770,114970441774111),(192058423541657,195270018390152)⟩⟩,⟨![⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩,⟨(2101151684167,2202870664255),(3382184058553,3495135269596)⟩],![⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩,⟨(5408655011078,5670493732911),(6524274804310,6742159084868)⟩],⟨(14274997340502,14303537735419),(24172098812774,24292118751746)⟩⟩,⟨![⟨(4465479022,5641404020),(115249614030,131940363795)⟩,⟨(42163940583784,44103251098604),(54470156658909,57433274961628)⟩,⟨(107895931,152587892),(44216484799,52111088670)⟩],![⟨(478906852709,605020654859),(1723468822203,1973066073148)⟩,⟨(17153507914745,17942475402238),(18882499597982,19909687393867)⟩,⟨(110485434559,156250000002),(1181688126806,1392671874143)⟩],⟨(113414282693770,114970441774111),(192058423541657,195270018390152)⟩⟩,⟨![⟨(48046545373135,50461959341669),(61460839161106,65049234225869)⟩,⟨(4465479022,5641404020),(115249614030,131940363795)⟩,⟨(4465479022,5641404020),(115249614030,131940363795)⟩],![⟨(18014545623207,18920179624513),(19757156141859,20910678979507)⟩,⟨(478906852709,605020654859),(1723468822203,1973066073148)⟩,⟨(478906852709,605020654859),(1723468822203,1973066073148)⟩],⟨(141397301348428,143514908788888),(237308431998589,241563312609334)⟩⟩,⟨![⟨(7408832389457,7476472607840),(15228840809914,15430328995207)⟩,⟨(5799484485365,5896026263760),(12609825258794,12701535510756)⟩,⟨(5799484485365,5896026263760),(12609825258794,12701535510756)⟩],![⟨(8885652058242,8966775157551),(11708467845677,11863379041364)⟩,⟨(8068443461209,8202755723374),(10908521718514,10987858525711)⟩,⟨(8068443461209,8202755723374),(10908521718514,10987858525711)⟩],⟨(29559532115740,29739862478785),(107420885773061,108861637125182)⟩⟩]
  eps := ![![(8003/100000:ℚ),(8003/100000:ℚ),(5403/100000:ℚ)],![(153/2000:ℚ),(1241/25000:ℚ),(153/2000:ℚ)],![(67631/100000:ℚ),(527/6250:ℚ),(4267/50000:ℚ)],![(1241/25000:ℚ),(153/2000:ℚ),(153/2000:ℚ)],![(527/6250:ℚ),(67631/100000:ℚ),(4267/50000:ℚ)],![(4059/50000:ℚ),(4059/50000:ℚ),(13969/25000:ℚ)],![(13201/100000:ℚ),(13201/100000:ℚ),(13651/100000:ℚ)]]

private def path29_11 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-997/1600:ℚ)⟩,⟨(149/200:ℚ),(2613/3200:ℚ)⟩,⟨(149/200:ℚ),(2613/3200:ℚ)⟩],![⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-18/25:ℚ),(-997/1600:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(77/800:ℚ),(423/1600:ℚ)⟩,⟨(1/40:ℚ),(1237/6400:ℚ)⟩,⟨(1249/800:ℚ),(1363/800:ℚ)⟩],![⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-18/25:ℚ),(-997/1600:ℚ)⟩],![⟨(77/800:ℚ),(423/1600:ℚ)⟩,⟨(1249/800:ℚ),(1363/800:ℚ)⟩,⟨(1/40:ℚ),(1237/6400:ℚ)⟩],![⟨(653/400:ℚ),(71/40:ℚ)⟩,⟨(77/800:ℚ),(423/1600:ℚ)⟩,⟨(77/800:ℚ),(423/1600:ℚ)⟩],![⟨(73/80:ℚ),(1843/1600:ℚ)⟩,⟨(673/800:ℚ),(1729/1600:ℚ)⟩,⟨(673/800:ℚ),(1729/1600:ℚ)⟩]]
  powers := ![⟨![⟨(2099413954959,2201103995303),(3382184058553,3495135269596)⟩,⟨(3785434187550,3898522748978),(5123480925011,5228368392379)⟩,⟨(3785434187550,3898522748978),(5123480925011,5228368392379)⟩],![⟨(5406892417170,5668787936500),(6524274804310,6742159084868)⟩,⟨(6820294919238,7024048914873),(7683980619748,7841286419905)⟩,⟨(6820294919238,7024048914873),(7683980619748,7841286419905)⟩],⟨(9446929735991,9449929575474),(17541523850498,17596931525841)⟩⟩,⟨![⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(2099413954959,2201103995303),(3382184058553,3495135269596)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩],![⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(5406892417170,5668787936500),(6524274804310,6742159084868)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩],⟨(14246384347366,14274706810027),(24840555212600,24967715915859)⟩⟩,⟨![⟨(4417966677,5583189419),(123973045337,141613687342)⟩,⟨(51665664,74715041),(44098731241,51976510831)⟩,⟨(41601773428797,43496978464865),(55017237536561,58028235803745)⟩],![⟨(476893013042,602671821126),(1773725869298,2026116725579)⟩,⟨(82665064942,119544062475),(1180447409197,1391322058935)⟩,⟨(17067383286568,17844902802957),(18953396263689,19990682864446)⟩],⟨(110874065369149,112381083589310),(195470995460462,198759298627627)⟩⟩,⟨![⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(2099413954959,2201103995303),(3382184058553,3495135269596)⟩],![⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(5406892417170,5668787936500),(6524274804310,6742159084868)⟩],⟨(14246384347366,14274706810027),(24840555212600,24967715915859)⟩⟩,⟨![⟨(4417966677,5583189419),(123973045337,141613687342)⟩,⟨(41601773428797,43496978464865),(55017237536561,58028235803745)⟩,⟨(51665664,74715041),(44098731241,51976510831)⟩],![⟨(476893013042,602671821126),(1773725869298,2026116725579)⟩,⟨(17067383286568,17844902802957),(18953396263689,19990682864446)⟩,⟨(82665064942,119544062475),(1180447409197,1391322058935)⟩],⟨(110874065369149,112381083589310),(195470995460462,198759298627627)⟩⟩,⟨![⟨(47987730129701,50398258159361),(62724144067336,66428520419577)⟩,⟨(4417966677,5583189419),(123973045337,141613687342)⟩,⟨(4417966677,5583189419),(123973045337,141613687342)⟩],![⟨(18006272899380,18910767140230),(19908476593480,21084235800700)⟩,⟨(476893013042,602671821126),(1773725869298,2026116725579)⟩,⟨(476893013042,602671821126),(1773725869298,2026116725579)⟩],⟨(141104919812502,143216484872283),(245946934164482,250406939039540)⟩⟩,⟨![⟨(7392111028824,7460109360649),(15721613964183,15945482434284)⟩,⟨(5652658579422,5751223526094),(12816222366261,12915985091083)⟩,⟨(5652658579422,5751223526094),(12816222366261,12915985091083)⟩],![⟨(8877746403542,8959410754016),(11849128876227,12017854959923)⟩,⟨(7987347886381,8126622620101),(10975138581971,11060570131062)⟩,⟨(7987347886381,8126622620101),(10975138581971,11060570131062)⟩],⟨(28749606986795,28920487151071),(111645069805088,113166968372798)⟩⟩]
  eps := ![![(8303/100000:ℚ),(8303/100000:ℚ),(1479/25000:ℚ)],![(3953/50000:ℚ),(5399/100000:ℚ),(3953/50000:ℚ)],![(70119/100000:ℚ),(1791/20000:ℚ),(567/6250:ℚ)],![(5399/100000:ℚ),(3953/50000:ℚ),(3953/50000:ℚ)],![(1791/20000:ℚ),(70119/100000:ℚ),(567/6250:ℚ)],![(537/6250:ℚ),(537/6250:ℚ),(28549/50000:ℚ)],![(2773/20000:ℚ),(2773/20000:ℚ),(7191/50000:ℚ)]]

private def path29_12 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-3987/6400:ℚ)⟩,⟨(591/800:ℚ),(653/800:ℚ)⟩,⟨(591/800:ℚ),(653/800:ℚ)⟩],![⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3987/6400:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩],![⟨(307/3200:ℚ),(1729/6400:ℚ)⟩,⟨(3/160:ℚ),(309/1600:ℚ)⟩,⟨(199/128:ℚ),(5469/3200:ℚ)⟩],![⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(-18/25:ℚ),(-3987/6400:ℚ)⟩],![⟨(307/3200:ℚ),(1729/6400:ℚ)⟩,⟨(199/128:ℚ),(5469/3200:ℚ)⟩,⟨(3/160:ℚ),(309/1600:ℚ)⟩],![⟨(2611/1600:ℚ),(1429/800:ℚ)⟩,⟨(307/3200:ℚ),(1729/6400:ℚ)⟩,⟨(307/3200:ℚ),(1729/6400:ℚ)⟩],![⟨(1459/1600:ℚ),(1489/1280:ℚ)⟩,⟨(2671/3200:ℚ),(6951/6400:ℚ)⟩,⟨(2671/3200:ℚ),(6951/6400:ℚ)⟩]]
  powers := ![⟨![⟨(2097677227664,2199338300674),(3382184058553,3495135269596)⟩,⟨(3681643475648,3794826987272),(5117013245263,5221968186966)⟩,⟨(3681643475648,3794826987272),(5117013245263,5221968186966)⟩],![⟨(5405129955849,5667082225633),(6524274804310,6742159084868)⟩,⟨(6746006294115,6953396468326),(7680157963291,7837685507712)⟩,⟨(6746006294115,6953396468326),(7680157963291,7837685507712)⟩],⟨(9102550560370,9107328135203),(17514374120130,17569543321132)⟩⟩,⟨![⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩,⟨(2097677227664,2199338300674),(3382184058553,3495135269596)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩],![⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩,⟨(5405129955849,5667082225633),(6524274804310,6742159084868)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩],⟨(14217818873479,14245924089952),(25525964392405,25660552890015)⟩⟩,⟨![⟨(4370807810,5525389156),(133146441429,151763754381)⟩,⟨(19994206,29758024),(43981196423,51842172126)⟩,⟨(41044780892909,42896538869653),(55568084217866,58627478850612)⟩],![⟨(474881133955,600324512118),(1824313723198,2079399921057)⟩,⟨(56872412823,84645042325),(1179206992453,1389972461949)⟩,⟨(16981331030767,17747453166345),(19024337156137,20071754136700)⟩],⟨(108380505416537,109839609124633),(198935170323639,202301691389514)⟩⟩,⟨![⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩,⟨(2097677227664,2199338300674),(3382184058553,3495135269596)⟩],![⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩,⟨(5405129955849,5667082225633),(6524274804310,6742159084868)⟩],⟨(14217818873479,14245924089952),(25525964392405,25660552890015)⟩⟩,⟨![⟨(4370807810,5525389156),(133146441429,151763754381)⟩,⟨(41044780892909,42896538869653),(55568084217866,58627478850612)⟩,⟨(19994206,29758024),(43981196423,51842172126)⟩],![⟨(474881133955,600324512118),(1824313723198,2079399921057)⟩,⟨(16981331030767,17747453166345),(19024337156137,20071754136700)⟩,⟨(56872412823,84645042325),(1179206992453,1389972461949)⟩],⟨(108380505416537,109839609124633),(198935170323639,202301691389514)⟩⟩,⟨![⟨(47928964403519,50334613044522),(64005187440463,67828060354303)⟩,⟨(4370807810,5525389156),(133146441429,151763754381)⟩,⟨(4370807810,5525389156),(133146441429,151763754381)⟩],![⟨(17998000808969,18901355736951),(20059988982540,21258122940115)⟩,⟨(474881133955,600324512118),(1824313723198,2079399921057)⟩,⟨(474881133955,600324512118),(1824313723198,2079399921057)⟩],⟨(140813033847899,142918570229712),(254844703354371,259517811155510)⟩⟩,⟨![⟨(7375415989323,7443770751838),(16225240016073,16472503281824)⟩,⟨(5508443535184,5608884681822),(13024930256043,13132945377013)⟩,⟨(5508443535184,5608884681822),(13024930256043,13132945377013)⟩],![⟨(8869842373125,8952047359235),(11990068761395,12172790468784)⟩,⟨(7906441876618,8050608206515),(11041822905797,11133392212770)⟩,⟨(7906441876618,8050608206515),(11041822905797,11133392212770)⟩],⟨(27962335557169,28124153970805),(116012747047813,117619510509763)⟩⟩]
  eps := ![![(2151/25000:ℚ),(2151/25000:ℚ),(3217/50000:ℚ)],![(4081/50000:ℚ),(5831/100000:ℚ),(4081/50000:ℚ)],![(18147/25000:ℚ),(4739/50000:ℚ),(2403/25000:ℚ)],![(5831/100000:ℚ),(4081/50000:ℚ),(4081/50000:ℚ)],![(4739/50000:ℚ),(18147/25000:ℚ),(2403/25000:ℚ)],![(1133/12500:ℚ),(1133/12500:ℚ),(14571/25000:ℚ)],![(7263/50000:ℚ),(7263/50000:ℚ),(7557/50000:ℚ)]]

private def path29_13 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-1993/3200:ℚ)⟩,⟨(293/400:ℚ),(2611/3200:ℚ)⟩,⟨(293/400:ℚ),(2611/3200:ℚ)⟩],![⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-18/25:ℚ),(-1993/3200:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(153/1600:ℚ),(883/3200:ℚ)⟩,⟨(1/80:ℚ),(247/1280:ℚ)⟩,⟨(2477/1600:ℚ),(2743/1600:ℚ)⟩],![⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-18/25:ℚ),(-1993/3200:ℚ)⟩],![⟨(153/1600:ℚ),(883/3200:ℚ)⟩,⟨(2477/1600:ℚ),(2743/1600:ℚ)⟩,⟨(1/80:ℚ),(247/1280:ℚ)⟩],![⟨(261/160:ℚ),(719/400:ℚ)⟩,⟨(153/1600:ℚ),(883/3200:ℚ)⟩,⟨(153/1600:ℚ),(883/3200:ℚ)⟩],![⟨(729/800:ℚ),(3759/3200:ℚ)⟩,⟨(53/64:ℚ),(3493/3200:ℚ)⟩,⟨(53/64:ℚ),(3493/3200:ℚ)⟩]]
  powers := ![⟨![⟨(2095941501953,2197573580075),(3382184058553,3495135269596)⟩,⟨(3579852853858,3693043412331),(5110551258133,5215573369962)⟩,⟨(3579852853858,3693043412331),(5110551258133,5215573369962)⟩],![⟨(5403367627139,5665376600328),(6524274804310,6742159084868)⟩,⟨(6671905981635,6882863469264),(7676335745858,7834084871228)⟩,⟨(6671905981635,6882863469264),(7676335745858,7834084871228)⟩],⟨(8769873823584,8776300044561),(17487264361090,17542195676565)⟩⟩,⟨![⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(2095941501953,2197573580075),(3382184058553,3495135269596)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩],![⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(5403367627139,5665376600328),(6524274804310,6742159084868)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩],⟨(14189300856646,14217189511554),(26228677203337,26370989396660)⟩⟩,⟨![⟨(4324000931,5468001616),(142782635298,162403102206)⟩,⟨(5245694,8130404),(43863880115,51708072322)⟩,⟨(40492936886158,42301900459222),(56122710797890,59231021468498)⟩],![⟨(472871219916,597978731806),(1875227411787,2132911669361)⟩,⟨(33572448546,52034575464),(1177966876745,1388623083327)⟩,⟨(16895351391634,17650126855502),(19095322165312,20152901045616)⟩],⟨(105932904247849,107345295632626),(202451620332449,205897893661718)⟩⟩,⟨![⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(2095941501953,2197573580075),(3382184058553,3495135269596)⟩],![⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(5403367627139,5665376600328),(6524274804310,6742159084868)⟩],⟨(14189300856646,14217189511554),(26228677203337,26370989396660)⟩⟩,⟨![⟨(4324000931,5468001616),(142782635298,162403102206)⟩,⟨(40492936886158,42301900459222),(56122710797890,59231021468498)⟩,⟨(5245694,8130404),(43863880115,51708072322)⟩],![⟨(472871219916,597978731806),(1875227411787,2132911669361)⟩,⟨(16895351391634,17650126855502),(19095322165312,20152901045616)⟩,⟨(33572448546,52034575464),(1177966876745,1388623083327)⟩],⟨(105932904247849,107345295632626),(202451620332449,205897893661718)⟩⟩,⟨![⟨(47870248171838,50271023969251),(65304104277953,69248021067545)⟩,⟨(4324000931,5468001616),(142782635298,162403102206)⟩,⟨(4324000931,5468001616),(142782635298,162403102206)⟩],![⟨(17989729352167,18891945414966),(20211692341341,21432338940090)⟩,⟨(472871219916,597978731806),(1875227411787,2132911669361)⟩,⟨(472871219916,597978731806),(1875227411787,2132911669361)⟩],⟨(140521642791264,142621164173629),(264007894414012,268902327711807)⟩⟩,⟨![⟨(7358747247518,7427456761157),(16739848055342,17011544533014)⟩,⟨(5366812906604,5468986684344),(13235962968310,13352432898850)⟩,⟨(5366812906604,5468986684344),(13235962968310,13352432898850)⟩],![⟨(8861939967770,8944684973761),(12131285311577,12328182408726)⟩,⟨(7825726473995,7974713228576),(11108574418109,11206324381144)⟩,⟨(7825726473995,7974713228576),(11108574418109,11206324381144)⟩],⟨(27197169881191,27350301530002),(120527898147497,122223380747066)⟩⟩]
  eps := ![![(8907/100000:ℚ),(8907/100000:ℚ),(6957/100000:ℚ)],![(263/3125:ℚ),(313/5000:ℚ),(263/3125:ℚ)],![(75037/100000:ℚ),(1/10:ℚ),(1269/12500:ℚ)],![(313/5000:ℚ),(263/3125:ℚ),(263/3125:ℚ)],![(1/10:ℚ),(75037/100000:ℚ),(1269/12500:ℚ)],![(9531/100000:ℚ),(9531/100000:ℚ),(11887/20000:ℚ)],![(949/6250:ℚ),(949/6250:ℚ),(7923/50000:ℚ)]]

private def path29_14 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-797/1280:ℚ)⟩,⟨(581/800:ℚ),(261/320:ℚ)⟩,⟨(581/800:ℚ),(261/320:ℚ)⟩],![⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(-18/25:ℚ),(-797/1280:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩],![⟨(61/640:ℚ),(1803/6400:ℚ)⟩,⟨(1/160:ℚ),(617/3200:ℚ)⟩,⟨(4933/3200:ℚ),(5503/3200:ℚ)⟩],![⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(-18/25:ℚ),(-797/1280:ℚ)⟩],![⟨(61/640:ℚ),(1803/6400:ℚ)⟩,⟨(4933/3200:ℚ),(5503/3200:ℚ)⟩,⟨(1/160:ℚ),(617/3200:ℚ)⟩],![⟨(2609/1600:ℚ),(1447/800:ℚ)⟩,⟨(61/640:ℚ),(1803/6400:ℚ)⟩,⟨(61/640:ℚ),(1803/6400:ℚ)⟩],![⟨(1457/1600:ℚ),(7591/6400:ℚ)⟩,⟨(2629/3200:ℚ),(7021/6400:ℚ)⟩,⟨(2629/3200:ℚ),(7021/6400:ℚ)⟩]]
  powers := ![⟨![⟨(2094206777501,2195809833212),(3382184058553,3495135269596)⟩,⟨(3480040352624,3593152627600),(5104094960787,5209183938892)⟩,⟨(3480040352624,3593152627600),(5104094960787,5209183938892)⟩],![⟨(5401605431062,5663671060601),(6524274804310,6742159084868)⟩,⟨(6597995105121,6812450732353),(7672513967566,7830484510539)⟩,⟨(6597995105121,6812450732353),(7672513967566,7830484510539)⟩],⟨(8448566367973,8456518376174),(17460194524552,17514888542202)⟩⟩,⟨![⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩,⟨(2094206777501,2195809833212),(3382184058553,3495135269596)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩],![⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩,⟨(5401605431062,5663671060601),(6524274804310,6742159084868)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩],⟨(14160830234735,14188503011262),(26949049836342,27099390698039)⟩⟩,⟨![⟨(4277544549,5411025186),(152894542600,173544321887)⟩,⟨(532602,884742),(43746782088,51574211188)⟩,⟨(39946215340597,41713031420140),(56681131380466,59838881039877)⟩],![⟨(470863275418,595634484185),(1926462140643,2186648131101)⟩,⟨(13634650891,22649364491),(1176727062244,1387273923211)⟩,⟨(16809444615323,17552924236143),(19166351181811,20234123427047)⟩],⟨(103530574503226,104897432021861),(206021024858316,209548609934795)⟩⟩,⟨![⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩,⟨(2094206777501,2195809833212),(3382184058553,3495135269596)⟩],![⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩,⟨(5401605431062,5663671060601),(6524274804310,6742159084868)⟩],⟨(14160830234735,14188503011262),(26949049836342,27099390698039)⟩⟩,⟨![⟨(4277544549,5411025186),(152894542600,173544321887)⟩,⟨(39946215340597,41713031420140),(56681131380466,59838881039877)⟩,⟨(532602,884742),(43746782088,51574211188)⟩],![⟨(470863275418,595634484185),(1926462140643,2186648131101)⟩,⟨(16809444615323,17552924236143),(19166351181811,20234123427047)⟩,⟨(13634650891,22649364491),(1176727062244,1387273923211)⟩],⟨(103530574503226,104897432021861),(206021024858316,209548609934795)⟩⟩,⟨![⟨(47811581411914,50207490905645),(66621029747427,70688569912711)⟩,⟨(4277544549,5411025186),(152894542600,173544321887)⟩,⟨(4277544549,5411025186),(152894542600,173544321887)⟩],![⟨(17981458529170,18882536174565),(20363585713096,21606882358485)⟩,⟨(470863275418,595634484185),(1926462140643,2186648131101)⟩,⟨(470863275418,595634484185),(1926462140643,2186648131101)⟩],⟨(140230745979905,142324266017177),(273442769266631,278567000090784)⟩⟩,⟨![⟨(7342104779982,7411167368360),(17265567425152,17562759633764)⟩,⟨(5227740309945,5331506523269),(13449334557382,13574464211887)⟩,⟨(5227740309945,5331506523269),(13449334557382,13574464211887)⟩],![⟨(8854039188258,8937323598146),(12272776375476,12484027672756)⟩,⟨(7745202734609,7898938442878),(11175392849476,11279366249815)⟩,⟨(7745202734609,7898938442878),(11175392849476,11279366249815)⟩],⟨(26453572556926,26598379334561),(125194586467633,126982782820040)⟩⟩]
  eps := ![![(9211/100000:ℚ),(9211/100000:ℚ),(7483/100000:ℚ)],![(8669/100000:ℚ),(3343/50000:ℚ),(8669/100000:ℚ)],![(15493/20000:ℚ),(10523/100000:ℚ),(5347/50000:ℚ)],![(3343/50000:ℚ),(8669/100000:ℚ),(8669/100000:ℚ)],![(10523/100000:ℚ),(15493/20000:ℚ),(5347/50000:ℚ)],![(2499/25000:ℚ),(2499/25000:ℚ),(7569/12500:ℚ)],![(7919/50000:ℚ),(7919/50000:ℚ),(16579/100000:ℚ)]]

private def path29_15 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-249/400:ℚ)⟩,⟨(18/25:ℚ),(2609/3200:ℚ)⟩,⟨(18/25:ℚ),(2609/3200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-18/25:ℚ),(-249/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(19/200:ℚ),(23/80:ℚ)⟩,⟨(0:ℚ),(1233/6400:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-18/25:ℚ),(-249/400:ℚ)⟩],![⟨(19/200:ℚ),(23/80:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(0:ℚ),(1233/6400:ℚ)⟩],![⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(19/200:ℚ),(23/80:ℚ)⟩,⟨(19/200:ℚ),(23/80:ℚ)⟩],![⟨(91/100:ℚ),(479/400:ℚ)⟩,⟨(163/200:ℚ),(441/400:ℚ)⟩,⟨(163/200:ℚ),(441/400:ℚ)⟩]]
  powers := ![⟨![⟨(2092473053982,2194047059793),(3382184058553,3495135269596)⟩,⟨(3382184058553,3495135269596),(5097644350391,5202799891279)⟩,⟨(3382184058553,3495135269596),(5097644350391,5202799891279)⟩],![⟨(5399843367643,5661965606470),(6524274804310,6742159084868)⟩,⟨(6524274804310,6742159084868),(7668692628535,7826884425729)⟩,⟨(6524274804310,6742159084868),(7668692628535,7826884425729)⟩],⟨(8138302288798,8147663241676),(17433164561731,17487621868145)⟩⟩,⟨![⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(2092473053982,2194047059793),(3382184058553,3495135269596)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩],![⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(5399843367643,5661965606470),(6524274804310,6742159084868)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩],⟨(14132406945688,14159864525577),(27687443869315,27846127646201)⟩⟩,⟨![⟨(4231437176,5354458255),(163495160434,185200057373)⟩,⟨(0,2),(43629902112,51440588492)⟩,⟨(39404590210373,41129899979405),(57243360078169,60451074963390)⟩],![⟨(468857304980,593291773274),(1978013283154,2240605609032)⟩,⟨(0,2),(1175487549119,1385924981741)⟩,⟨(16723610949876,17455845676626),(19237424096842,20315421117712)⟩],⟨(101172841074235,102495319894444),(209644070493182,213254552257605)⟩⟩,⟨![⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(2092473053982,2194047059793),(3382184058553,3495135269596)⟩],![⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(5399843367643,5661965606470),(6524274804310,6742159084868)⟩],⟨(14132406945688,14159864525577),(27687443869315,27846127646201)⟩⟩,⟨![⟨(4231437176,5354458255),(163495160434,185200057373)⟩,⟨(39404590210373,41129899979405),(57243360078169,60451074963390)⟩,⟨(0,2),(43629902112,51440588492)⟩],![⟨(468857304980,593291773274),(1978013283154,2240605609032)⟩,⟨(16723610949876,17455845676626),(19237424096842,20315421117712)⟩,⟨(0,2),(1175487549119,1385924981741)⟩],⟨(101172841074235,102495319894444),(209644070493182,213254552257605)⟩⟩,⟨![⟨(47752964101000,50144013825810),(67956099185810,72149874557732)⟩,⟨(4231437176,5354458255),(163495160434,185200057373)⟩,⟨(4231437176,5354458255),(163495160434,185200057373)⟩],![⟨(17973188340170,18873128016038),(20515668151735,21781751768426)⟩,⟨(468857304980,593291773274),(1978013283154,2240605609032)⟩,⟨(468857304980,593291773274),(1978013283154,2240605609032)⟩],⟨(139940342751778,142027875074185),(283155698069946,288518453543212)⟩⟩,⟨![⟨(7325488563288,7394902553203),(17802527720102,18126302477633)⟩,⟨(5091199424115,5196421224650),(13665059091664,13799055896316)⟩,⟨(5091199424115,5196421224650),(13665059091664,13799055896316)⟩],![⟨(8846140035368,8929963232947),(12414539839071,12640323204752)⟩,⟨(7664871728880,7823284616883),(11242277932889,11352517435691)⟩,⟨(7664871728880,7823284616883),(11242277932889,11352517435691)⟩],⟨(25731016594871,25867847665823),(130016959179348,131902008150365)⟩⟩]
  eps := ![![(2379/25000:ℚ),(2379/25000:ℚ),(1603/20000:ℚ)],![(4461/50000:ℚ),(711/10000:ℚ),(4461/50000:ℚ)],![(79869/100000:ℚ),(2209/20000:ℚ),(2809/25000:ℚ)],![(711/10000:ℚ),(4461/50000:ℚ),(4461/50000:ℚ)],![(2209/20000:ℚ),(79869/100000:ℚ),(2809/25000:ℚ)],![(5229/50000:ℚ),(5229/50000:ℚ),(61637/100000:ℚ)],![(1649/10000:ℚ),(1649/10000:ℚ),(17313/100000:ℚ)]]

private def path29 : Fin 16 → TransverseBlockModel := ![path29_0,path29_1,path29_2,path29_3,path29_4,path29_5,path29_6,path29_7,path29_8,path29_9,path29_10,path29_11,path29_12,path29_13,path29_14,path29_15]

private def cell29 : TransverseTaylorCell 16 where
  path := path29
  rounded := ![![1887433292862,951803741967,736027340843,436033981777,617364520147,88196700419,261415401485],![951803741967,1903607483933,388190059486,-211796658647,444145819082,176393400839,-267752418243],![736027340843,388190059486,1370326426478,43819598906,642310125339,678095712100,1294569437938],![436033981777,-211796658647,43819598906,2311599720659,1136267960160,1619369006281,1741884897297],![617364520147,444145819082,642310125339,1136267960160,2263015700988,519794234323,2241540313421],![88196700419,176393400839,678095712100,1619369006281,519794234323,2297464718381,1777670484058],![261415401485,-267752418243,1294569437938,1741884897297,2241540313421,1777670484058,3520891950724]]

private theorem path29_0_valid : path29_0.Valid P K := by
  decide +kernel

private theorem path29_1_valid : path29_1.Valid P K := by
  decide +kernel

private theorem path29_2_valid : path29_2.Valid P K := by
  decide +kernel

private theorem path29_3_valid : path29_3.Valid P K := by
  decide +kernel

private theorem path29_4_valid : path29_4.Valid P K := by
  decide +kernel

private theorem path29_5_valid : path29_5.Valid P K := by
  decide +kernel

private theorem path29_6_valid : path29_6.Valid P K := by
  decide +kernel

private theorem path29_7_valid : path29_7.Valid P K := by
  decide +kernel

private theorem path29_8_valid : path29_8.Valid P K := by
  decide +kernel

private theorem path29_9_valid : path29_9.Valid P K := by
  decide +kernel

private theorem path29_10_valid : path29_10.Valid P K := by
  decide +kernel

private theorem path29_11_valid : path29_11.Valid P K := by
  decide +kernel

private theorem path29_12_valid : path29_12.Valid P K := by
  decide +kernel

private theorem path29_13_valid : path29_13.Valid P K := by
  decide +kernel

private theorem path29_14_valid : path29_14.Valid P K := by
  decide +kernel

private theorem path29_15_valid : path29_15.Valid P K := by
  decide +kernel


private def cell29StepRound : Fin 16 → Fin 7 → Fin 7 → ℤ := ![![![325958725774237,162813193112893,98868986494792,37261484994120,110551664523885,-11906564637232,61392876624587],![162813193112893,325626386225786,49700936863441,-73514066137905,37252223262066,-23813129274463,-61065352536530],![98868986494792,49700936863441,210105812323412,17651319191647,102862172565117,106387925893332,192045776849664],![37261484994120,-73514066137905,17651319191647,369372398775735,184336213510241,265654512345656,269838322356863],![110551664523885,37252223262066,102862172565117,184336213510241,368956472922894,98678362553909,351774445837582],![-11906564637232,-23813129274463,106387925893332,265654512345656,98678362553909,372042438238988,273364075685079],![61392876624587,-61065352536530,192045776849664,269838322356863,351774445837582,273364075685079,543642186054063]],![![284714895383191,142075584956509,90467556353305,38642299541691,95946581107595,-6067636495009,51248069643399],![142075584956509,284151169913018,45757620316605,-57892893306624,38630874969187,-12135272990018,-50766147959206],![90467556353305,45757620316605,187912726931251,13953959507432,91355411206043,94789010450983,172928022182923],![38642299541691,-57892893306624,13953959507432,326240817234869,162390242885231,233117100754601,240221280807353],![95946581107595,38630874969187,91355411206043,162390242885231,325174454128452,84251231153291,312010373348734],![-6067636495009,-12135272990018,94789010450983,233117100754601,84251231153291,327906111205584,243654880052293],![51248069643399,-50766147959206,172928022182923,240221280807353,312010373348734,243654880052293,484578103027455]],![![246758393730453,123097917420926,82386131029614,39236495451914,82575682599685,-1173074605288,42124502446558],![123097917420926,246195834841853,41976560972413,-44322710182988,39278105547840,-2346149210575,-41624254758415],![82386131029614,41976560972413,166681041840404,10774756803358,80390753822564,83718824581478,154356783985549],![39236495451914,-44322710182988,10774756803358,286169671977364,142025035145345,203207454718438,212211132799727],![82575682599685,39278105547840,80390753822564,142025035145345,284419814032363,71387075741274,274758598173942],![-1173074605288,-2346149210575,83718824581478,203207454718438,71387075741274,286926279299916,215539203558642],![42124502446558,-41624254758415,154356783985549,212211132799727,274758598173942,215539203558642,428571941849731]],![![211934555546718,105778395115871,74615519868917,39124064876933,70374176901537,2852509569009,33966115923425],![105778395115871,211556790231743,38343964560992,-32638945422975,39260570547120,5705019138018,-33555551409103],![74615519868917,38343964560992,146802321852351,7964777309020,70180050652524,73388168891756,136835140131404],![39124064876933,-32638945422975,7964777309020,249368908841608,123360034013679,175954755881014,186221743759506],![70374176901537,39260570547120,70180050652524,123360034013679,246960282007850,59913062774032,240365823380111],![2852509569009,5705019138018,73388168891756,175954755881014,59913062774032,249342924772770,189429861998738],![33966115923425,-33555551409103,136835140131404,186221743759506,240365823380111,189429861998738,376477081232556]],![![180100867002923,90023389603947,67144715696079,38375295941740,59283865616404,6076189407553,26723480830913],![90023389603947,180046779207895,34845609161893,-22693230346786,38636574193044,12152378815107,-26484195377937],![67144715696079,34845609161893,128230712253161,5483118552391,60698184470564,63770891502022,120382587655845],![38375295941740,-22693230346786,5483118552391,215627495060082,106285773889003,151167674308943,162191781044327],![59283865616404,38636574193044,60698184470564,106285773889003,212604272808067,49674077735180,208709191151797],![6076189407553,12152378815107,63770891502022,151167674308943,49674077735180,214938565810965,165264488075785],![26723480830913,-26484195377937,120382587655845,162191781044327,208709191151797,165264488075785,328194683148672]],![![151134401196327,75749950532639,59965050734923,37055041288542,49254418764399,8558602064541,20353656296993],![75749950532639,151499901065279,31468611510923,-14351407381841,37459364531947,17117204129083,-20342160402865],![59965050734923,31468611510923,110933457593190,3325380228035,51928097020472,54848778221526,104968632957920],![37055041288542,-14351407381841,3325380228035,184761202853359,90707546573506,128676523481695,140016928665055],![49254418764399,37459364531947,51928097020472,90707546573506,181188255790564,40587691837113,179627710206504],![8558602064541,17117204129083,54848778221526,128676523481695,40587691837113,183525301703222,142937609866109],![20353656296993,-20342160402865,104968632957920,140016928665055,179627710206504,142937609866109,283538173819560]],![![124924756846431,62880441897108,53067348842268,35220889718183,40240298218125,10352478543076,14819587938775],![62880441897108,125760883794217,28198937667161,-7493980581009,35773188822425,20704957086152,-15068231736274],![53067348842268,28198937667161,94880145096924,1487347013330,43855085158463,46605972773040,90565590828895],![35220889718183,-7493980581009,1487347013330,156602034439688,76539776331943,108327862115804,119602788998179],![40240298218125,35773188822425,43855085158463,76539776331943,152566532253239,32580158276087,152975658803334],![10352478543076,20704957086152,46605972773040,108327862115804,32580158276087,154933834888844,122353676612756],![14819587938775,-15068231736274,90565590828895,119602788998179,152975658803334,122353676612756,242340050589908]],![![101375280212656,51346287314695,46442388000449,32924096775944,32203020175665,11505190739202,10089989309062],![51346287314695,102692574629390,25023481963707,-2013100485303,33618221605805,23010381478405,-10607840127401],![46442388000449,25023481963707,80043167143793,-33899375225,36465803911420,39027899280746,77147155815030],![32924096775944,-2013100485303,-33899375225,130997251982738,63704295560766,89981984119691,100862749004629],![32203020175665,33618221605805,36465803911420,63704295560766,126606881366782,25585039026482,128619247689255],![11505190739202,23010381478405,39027899280746,89981984119691,25585039026482,129009883400438,103424844373955],![10089989309062,-10607840127401,77147155815030,100862749004629,128619247689255,103424844373955,204446686714255]],![![80403349097969,41085567408883,40082041022266,30210978284044,25109430523045,12058231151245,6138766545410],![41085567408883,82171134817766,21929293889468,2187168413023,31028895128880,24116462302491,-6912432826390],![40082041022266,21929293889468,66396766062332,-1238942500242,29748245189391,32101281967293,64690116941727],![30210978284044,2187168413023,-1238942500242,107807493923651,52129829882554,73512009828611,83719260109882],![25109430523045,31028895128880,29748245189391,52129829882554,103190579651710,19540994908120,106437923415732],![12058231151245,24116462302491,32101281967293,73512009828611,19540994908120,105613291795904,86072296887784],![6138766545410,-6912432826390,64690116941727,83719260109882,106437923415732,86072296887784,169721881631374]],![![61936807169178,32041679718198,33977279613770,27121863110571,18931030817490,12047424361149,2944854148588],![32041679718198,64083359436396,18902840864348,5192007857950,28033601030051,24094848722299,-3938752307752],![33977279613770,18902840864348,53917716176333,-2127899565601,23692441899670,25814891051271,53172032422692],![27121863110571,5192007857950,-2127899565601,86907473076588,41752760923530,58804647951526,68101470299086],![18931030817490,28033601030051,23692441899670,41752760923530,82213779959277,14395619552110,86322199022944],![12047424361149,24094848722299,25814891051271,58804647951526,14395619552110,84619539002797,70223919450687],![2944854148588,-3938752307752,53172032422692,68101470299086,86322199022944,70223919450687,138042079857855]],![![45917853560735,24165384912858,28120467522191,23693262543707,13645599923565,11504083084210,492523167831],![24165384912858,48330769825717,15931288062695,7076878105726,24657159839944,23008166168421,-1648993671524],![28120467522191,15931288062695,42584874724243,-2699246573127,18289730166159,20158670319160,42573382234148],![23693262543707,7076878105726,-2699246573127,68182725002877,32514861884650,45756520597794,53946100794292],![13645599923565,24657159839944,18289730166159,32514861884650,63583276522038,10100149969662,68173048269381],![11504083084210,23008166168421,20158670319160,45756520597794,10100149969662,65915190916955,55815040947293],![492523167831,-1648993671524,42573382234148,53946100794292,68173048269381,55815040947293,109298167499669]],![![32299165903696,17412495225666,22503723483066,19957028720567,9235710324713,10455115623587,-1229180162044],![17412495225666,34824990451332,13001810386086,7908420861088,20920006110344,20910231247174,-9774863170],![22503723483066,13001810386086,32379253115119,-2950957031882,13532975446970,15124080523848,32875949837927],![19957028720567,7908420861088,-2950957031882,51530450746379,24364002699090,34275278155108,41196120217067],![9235710324713,20920006110344,13532975446970,24364002699090,47218540099432,6612133385011,51901702549228],![10455115623587,20910231247174,15124080523848,34275278155108,6612133385011,49399358678957,42787225293945],![-1229180162044,-9774863170,32875949837927,41196120217067,51901702549228,42787225293945,83393632008366]],![![21044345538122,11744049670667,17119326130835,15940913159772,5688558305258,8923153682091,-2226748071998],![11744049670667,23488099341335,10101566653154,7744740711028,16838460059348,17846307364183,1007847304835],![17119326130835,10101566653154,23283914376059,-2878999741786,9416329275973,10703853583514,24063701638555],![15940913159772,7744740711028,-2878999741786,36858729248614,17253485248170,24278668456068,29801360538913],![5688558305258,16838460059348,9416329275973,17253485248170,33050166086452,3893637193129,37429265012269],![8923153682091,17846307364183,10703853583514,24278668456068,3893637193129,34982522039583,31088884846453],![-2226748071998,1007847304835,24063701638555,29801360538913,37429265012269,31088884846453,60245413739776]],![![12128512169783,7126600435131,11960005983205,11669115729753,2996657013167,6927153100536,-2501881038916],![7126600435131,14253200870263,7218043353988,6636262847084,12425691152619,13854306201072,1428615048453],![11960005983205,7218043353988,15284237090107,-2478621086834,5935589672218,6892254266731,16122320977170],![11669115729753,6636262847084,-2478621086834,24085270439265,11141639054903,15693287615888,19717304943642],![2996657013167,12425691152619,5935589672218,11141639054903,21019106958058,1911572344464,24685078927945],![6927153100536,13854306201072,6892254266731,15693287615888,1911572344464,22585541882619,20673969538155],![-2501881038916,1428615048453,16122320977170,19717304943642,24685078927945,20673969538155,39781504151749]],![![5536699549764,3530779906435,7018612082827,7162503964168,1156877105687,4482522163057,-2051843435898],![3530779906435,7061559812870,4338630281716,4626414044398,7691242704642,8965044326114,1273801621472],![7018612082827,4338630281716,8367386029475,-1744158652127,3087787119545,3684795489811,9039092055866],![7162503964168,4626414044398,-1744158652127,13137240014125,5991597471227,8454649474462,10905135688834],![1156877105687,7691242704642,3087787119545,5991597471227,11077254258089,637300905173,13607527643964],![4482522163057,8965044326114,3684795489811,8454649474462,637300905173,12139444964273,11502144059100],![-2051843435898,1273801621472,9039092055866,10905135688834,13607527643964,11502144059100,21942097412016]],![![1264684179547,932024734298,2288187984526,2438647675209,170948226897,1601322667758,-869368681890],![932024734298,1864049468596,1450862977075,1751782358441,2641639576545,3202645335516,561005758971],![2288187984526,1450862977075,2522893870306,-668335172626,871467761810,1078413303770,2803151422698],![2438647675209,1751782358441,-668335172626,3950557041792,1770865086416,2506076475256,3331417269578],![170948226897,2641639576545,871467761810,1770865086416,3186032142579,46126967489,4142519988658],![1601322667758,3202645335516,1078413303770,2506076475256,46126967489,3584489779027,3538362811538],![-869368681890,561005758971,2803151422698,3331417269578,4142519988658,3538362811538,6678267986628]]]

private theorem cell29StepRound0_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (0 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 16) * (cell29.path (0 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 16) * (cell29.path (0 : Fin 16)).matrix K a b) ≤ (cell29StepRound (0 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound1_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (1 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 16) * (cell29.path (1 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 16) * (cell29.path (1 : Fin 16)).matrix K a b) ≤ (cell29StepRound (1 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound2_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (2 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 16) * (cell29.path (2 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 16) * (cell29.path (2 : Fin 16)).matrix K a b) ≤ (cell29StepRound (2 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound3_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (3 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 16) * (cell29.path (3 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 16) * (cell29.path (3 : Fin 16)).matrix K a b) ≤ (cell29StepRound (3 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound4_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (4 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 16) * (cell29.path (4 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 16) * (cell29.path (4 : Fin 16)).matrix K a b) ≤ (cell29StepRound (4 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound5_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (5 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 16) * (cell29.path (5 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 16) * (cell29.path (5 : Fin 16)).matrix K a b) ≤ (cell29StepRound (5 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound6_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (6 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 16) * (cell29.path (6 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 16) * (cell29.path (6 : Fin 16)).matrix K a b) ≤ (cell29StepRound (6 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound7_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (7 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 16) * (cell29.path (7 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 16) * (cell29.path (7 : Fin 16)).matrix K a b) ≤ (cell29StepRound (7 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound8_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (8 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 16) * (cell29.path (8 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 16) * (cell29.path (8 : Fin 16)).matrix K a b) ≤ (cell29StepRound (8 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound9_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (9 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 16) * (cell29.path (9 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 16) * (cell29.path (9 : Fin 16)).matrix K a b) ≤ (cell29StepRound (9 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound10_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (10 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 16) * (cell29.path (10 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 16) * (cell29.path (10 : Fin 16)).matrix K a b) ≤ (cell29StepRound (10 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound11_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (11 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 16) * (cell29.path (11 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 16) * (cell29.path (11 : Fin 16)).matrix K a b) ≤ (cell29StepRound (11 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound12_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (12 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 16) * (cell29.path (12 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 16) * (cell29.path (12 : Fin 16)).matrix K a b) ≤ (cell29StepRound (12 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound13_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (13 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 16) * (cell29.path (13 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 16) * (cell29.path (13 : Fin 16)).matrix K a b) ≤ (cell29StepRound (13 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound14_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (14 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (14 : Fin 16) * (cell29.path (14 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (14 : Fin 16) * (cell29.path (14 : Fin 16)).matrix K a b) ≤ (cell29StepRound (14 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29StepRound15_valid :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound (15 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (15 : Fin 16) * (cell29.path (15 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (15 : Fin 16) * (cell29.path (15 : Fin 16)).matrix K a b) ≤ (cell29StepRound (15 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell29Step_valid (i : Fin 16) :
    ∀ (a b : Fin 7), a≤b → (cell29StepRound i a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell29.path i).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell29.path i).matrix K a b) ≤ (cell29StepRound i a b : ℚ) + 1 := by
  fin_cases i
  · exact cell29StepRound0_valid
  · exact cell29StepRound1_valid
  · exact cell29StepRound2_valid
  · exact cell29StepRound3_valid
  · exact cell29StepRound4_valid
  · exact cell29StepRound5_valid
  · exact cell29StepRound6_valid
  · exact cell29StepRound7_valid
  · exact cell29StepRound8_valid
  · exact cell29StepRound9_valid
  · exact cell29StepRound10_valid
  · exact cell29StepRound11_valid
  · exact cell29StepRound12_valid
  · exact cell29StepRound13_valid
  · exact cell29StepRound14_valid
  · exact cell29StepRound15_valid

private theorem cell29Step_bounds : ∀ (a b : Fin 7), a≤b →
    1000 * ((cell29.rounded a b : ℚ) - 1) ≤ (∑ i : Fin 16, (cell29StepRound i a b : ℚ)) ∧
    (∑ i : Fin 16, (cell29StepRound i a b : ℚ)) + 16 ≤ 1000 * ((cell29.rounded a b : ℚ) + 1) := by
  decide +kernel

private theorem cell29_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*cell29.matrix K 0 b-(cell29.rounded 0 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell29Step_bounds 0 b hb
  exact transverse_round_of_weighted_steps cell29 K 0 b (fun i => cell29StepRound i 0 b)
    (fun i => cell29Step_valid i 0 b hb) hRound.1 hRound.2

private theorem cell29_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*cell29.matrix K 1 b-(cell29.rounded 1 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell29Step_bounds 1 b hb
  exact transverse_round_of_weighted_steps cell29 K 1 b (fun i => cell29StepRound i 1 b)
    (fun i => cell29Step_valid i 1 b hb) hRound.1 hRound.2

private theorem cell29_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*cell29.matrix K 2 b-(cell29.rounded 2 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell29Step_bounds 2 b hb
  exact transverse_round_of_weighted_steps cell29 K 2 b (fun i => cell29StepRound i 2 b)
    (fun i => cell29Step_valid i 2 b hb) hRound.1 hRound.2

private theorem cell29_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*cell29.matrix K 3 b-(cell29.rounded 3 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell29Step_bounds 3 b hb
  exact transverse_round_of_weighted_steps cell29 K 3 b (fun i => cell29StepRound i 3 b)
    (fun i => cell29Step_valid i 3 b hb) hRound.1 hRound.2

private theorem cell29_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*cell29.matrix K 4 b-(cell29.rounded 4 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell29Step_bounds 4 b hb
  exact transverse_round_of_weighted_steps cell29 K 4 b (fun i => cell29StepRound i 4 b)
    (fun i => cell29Step_valid i 4 b hb) hRound.1 hRound.2

private theorem cell29_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*cell29.matrix K 5 b-(cell29.rounded 5 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell29Step_bounds 5 b hb
  exact transverse_round_of_weighted_steps cell29 K 5 b (fun i => cell29StepRound i 5 b)
    (fun i => cell29Step_valid i 5 b hb) hRound.1 hRound.2

private theorem cell29_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*cell29.matrix K 6 b-(cell29.rounded 6 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell29Step_bounds 6 b hb
  exact transverse_round_of_weighted_steps cell29 K 6 b (fun i => cell29StepRound i 6 b)
    (fun i => cell29Step_valid i 6 b hb) hRound.1 hRound.2

private theorem cell29_valid : (cell29).ShiftValid P K 0 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact path29_0_valid
    · exact path29_1_valid
    · exact path29_2_valid
    · exact path29_3_valid
    · exact path29_4_valid
    · exact path29_5_valid
    · exact path29_6_valid
    · exact path29_7_valid
    · exact path29_8_valid
    · exact path29_9_valid
    · exact path29_10_valid
    · exact path29_11_valid
    · exact path29_12_valid
    · exact path29_13_valid
    · exact path29_14_valid
    · exact path29_15_valid
  · decide +kernel
  · decide +kernel
  · intro a
    fin_cases a
    · exact cell29_round0
    · exact cell29_round1
    · exact cell29_round2
    · exact cell29_round3
    · exact cell29_round4
    · exact cell29_round5
    · exact cell29_round6
  · decide +kernel

private def spatial29 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-18/25:ℚ),(-249/400:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-18/25:ℚ),(-249/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-18/25:ℚ),(-249/400:ℚ)⟩]]

private theorem spatial29_matches : ∀ a b, spatial29 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 29) M) D a b := by
  decide +kernel

private theorem cell29_path_matches : ∀ (j : Fin 16) (r : Fin 7) (l : Fin 3),
    ((cell29).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial29 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed29_slack : SeedSlack 29 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial29 a b).Contains (Y a b) := by
    rw [spatial29_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell29) (P:=P) (K:=K)
    (by norm_num) cell29_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell29_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((16:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((16:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

end HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice0
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice0

private theorem seamPublicOrbit (Y : Triple) : orbitAverage Y=(fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  funext i j
  exact orbitAverage_apply Y i j

private theorem seamPublicSeed_iff (code : Fin 512) (Y : Triple) :
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if (code.val:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) ↔
    (∀ i j,(seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) code i j).Contains (Y i j)) := by
  constructor <;> intro H i j
  all_goals
    have h := H i j
    by_cases he : i=j
    · subst j
      cases hb : code.val.testBit (8-(i.val*3+i.val)) <;>
        simpa [seamTransverseGridCell,seamTransverseEntry,decodedMiddleCell,halfInterval,
          RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,hb] using h
    · cases hb : code.val.testBit (8-(i.val*3+j.val)) <;>
      simpa [seamTransverseGridCell,seamTransverseEntry,decodedMiddleCell,halfInterval,
        RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,he,hb] using h

theorem solution (r : Fin 1) (p k : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((16/5:ℚ):ℝ)≤p → p≤((33/10:ℚ):ℝ) → ((11629/10000:ℚ):ℝ)≤k → k≤((11993/10000:ℚ):ℝ) →
    (∀ i j, if i=j then -((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-18/25:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-5/8:ℚ):ℝ)) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((46 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    tripleDeficit p k (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)-((0:ℚ):ℝ)≤tripleDeficit p k Y := by
  intro hp0 hp1 hk0 hk1 hb hm hd hSeed
  have hp : P.Contains p := ⟨hp0,hp1⟩
  have hk : K.Contains k := ⟨hk0,hk1⟩
  have hmean : M.Contains (averageOffDiagonal Y) := ⟨le_of_eq hm.symm,le_of_eq hm⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 29 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 29) Y).mp hSeed
    exact seed29_slack hp hk hs hmean hd hb

#print axioms solution
