-- Prove2me | solution 1 for Hlawka320.strongSlice2g49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:19:33.273916+00:00
-- url     : https://prove2.me/submissions/c17f0277-6864-4ca6-be62-a17e8d12200c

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

namespace HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2

def P : RatInterval := ⟨(16/5:ℚ),(33/10:ℚ)⟩
def K : RatInterval := ⟨(11629/10000:ℚ),(11993/10000:ℚ)⟩
def M : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩
def D : RatInterval := ⟨(-121/200:ℚ),(-117/200:ℚ)⟩
def budget : ℝ := ((0:ℚ):ℝ)

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedSlack (i : Fin 104) := SeamIntegratedDiagSlackOn ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) P M D K budget (seedBox i)

end HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2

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


private def path79_0 : TransverseBlockModel where
  bounds := ![![⟨(-1959/3200:ℚ),(-117/200:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩],![⟨(651/800:ℚ),(41/50:ℚ)⟩,⟨(-3879/6400:ℚ),(-93/160:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩],![⟨(129/640:ℚ),(47/200:ℚ)⟩,⟨(1367/6400:ℚ),(391/1600:ℚ)⟩,⟨(2623/1600:ℚ),(1321/800:ℚ)⟩],![⟨(651/800:ℚ),(41/50:ℚ)⟩,⟨(2623/3200:ℚ),(1321/1600:ℚ)⟩,⟨(-3879/6400:ℚ),(-93/160:ℚ)⟩],![⟨(129/640:ℚ),(47/200:ℚ)⟩,⟨(2623/1600:ℚ),(1321/800:ℚ)⟩,⟨(1367/6400:ℚ),(391/1600:ℚ)⟩],![⟨(651/400:ℚ),(41/25:ℚ)⟩,⟨(1367/6400:ℚ),(391/1600:ℚ)⟩,⟨(1367/6400:ℚ),(391/1600:ℚ)⟩],![⟨(3249/3200:ℚ),(211/200:ℚ)⟩,⟨(6613/6400:ℚ),(107/100:ℚ)⟩,⟨(6613/6400:ℚ),(107/100:ℚ)⟩]]
  powers := ![⟨![⟨(1704568105717,1798451669991),(1980244019353,2079841619403)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩],![⟨(4980840399498,5255173263176),(5283841663283,5549595753966)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩],⟨(13758770122832,13783429144533),(15393237425177,15430542759734)⟩⟩,⟨![⟨(5065476503562,5170960318469),(5195001925547,5299126995064)⟩,⟨(1668775009678,1761819817972),(1915937591434,2014314959028)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩],![⟨(7649592526398,7808888142830),(7726058782790,7880914626804)⟩,⟨(4939373366608,5214774810966),(5215569624155,5483372715661)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩],⟨(13454996092258,13477422040671),(15027431955869,15061817793255)⟩⟩,⟨![⟨(50646813895,59444428517),(84047334660,97144263334)⟩,⟨(61325653369,71562141748),(95628502867,110098570238)⟩,⟨(48637426262111,51102061016631),(49773829752628,52333808518671)⟩],![⟨(1246615886785,1463159540899),(1521907372779,1759063165828)⟩,⟨(1344203750361,1568578466485),(1601304068799,1843606071427)⟩,⟨(18097307656731,19014363858960),(18254729282395,19193610609694)⟩],⟨(144859883698271,147049310552677),(164377229181453,166980039871171)⟩⟩,⟨![⟨(5065476503562,5170960318469),(5195001925547,5299126995064)⟩,⟨(5188471439936,5292667353721),(5313532672466,5416329441071)⟩,⟨(1668775009678,1761819817972),(1915937591434,2014314959028)⟩],![⟨(7649592526398,7808888142830),(7726058782790,7880914626804)⟩,⟨(7722231304813,7877310687357),(7795028106224,7945832429806)⟩,⟨(4939373366608,5214774810966),(5215569624155,5483372715661)⟩],⟨(13454996092258,13477422040671),(15027431955869,15061817793255)⟩⟩,⟨![⟨(50646813895,59444428517),(84047334660,97144263334)⟩,⟨(48637426262111,51102061016631),(49773829752628,52333808518671)⟩,⟨(61325653369,71562141748),(95628502867,110098570238)⟩],![⟨(1246615886785,1463159540899),(1521907372779,1759063165828)⟩,⟨(18097307656731,19014363858960),(18254729282395,19193610609694)⟩,⟨(1344203750361,1568578466485),(1601304068799,1843606071427)⟩],⟨(144859883698271,147049310552677),(164377229181453,166980039871171)⟩⟩,⟨![⟨(47518988892624,49890664786338),(48696787697183,51166380783646)⟩,⟨(61325653369,71562141748),(95628502867,110098570238)⟩,⟨(61325653369,71562141748),(95628502867,110098570238)⟩],![⟨(17940113928045,18835506206485),(18105587335359,19023788215217)⟩,⟨(1344203750361,1568578466485),(1601304068799,1843606071427)⟩,⟨(1344203750361,1568578466485),(1601304068799,1843606071427)⟩],⟨(139348585460008,141423927251643),(158328414786291,160801610753508)⟩⟩,⟨![⟨(10498304028413,10514269848481),(11868828946264,11932545987451)⟩,⟨(11104508884390,11140923978485),(12417326157592,12501624963730)⟩,⟨(11104508884390,11140923978485),(12417326157592,12501624963730)⟩],![⟨(10184030226119,10199518098610),(10663578038466,10720824768044)⟩,⟨(10400692546982,10434799611210),(10845773567641,10919403409669)⟩,⟨(10400692546982,10434799611210),(10845773567641,10919403409669)⟩],⟨(73869202483932,74702810667877),(90691710275475,91820815893594)⟩⟩]
  eps := ![![(1713/100000:ℚ),(1713/100000:ℚ),(1/100:ℚ)],![(101/6250:ℚ),(1/100:ℚ),(319/20000:ℚ)],![(8791/100000:ℚ),(159/12500:ℚ),(299/25000:ℚ)],![(1/100:ℚ),(101/6250:ℚ),(319/20000:ℚ)],![(159/12500:ℚ),(8791/100000:ℚ),(299/25000:ℚ)],![(1223/100000:ℚ),(1223/100000:ℚ),(1029/12500:ℚ)],![(1057/50000:ℚ),(1057/50000:ℚ),(63/3125:ℚ)]]

private def path79_1 : TransverseBlockModel where
  bounds := ![![⟨(-991/1600:ℚ),(-3759/6400:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(323/400:ℚ),(2623/3200:ℚ)⟩,⟨(-1943/3200:ℚ),(-231/400:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(301/1600:ℚ),(1487/6400:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩,⟨(1311/800:ℚ),(133/80:ℚ)⟩],![⟨(323/400:ℚ),(2623/3200:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-1943/3200:ℚ),(-231/400:ℚ)⟩],![⟨(301/1600:ℚ),(1487/6400:ℚ)⟩,⟨(1311/800:ℚ),(133/80:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩],![⟨(323/200:ℚ),(2623/1600:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩],![⟨(1593/1600:ℚ),(6733/6400:ℚ)⟩,⟨(3301/3200:ℚ),(217/200:ℚ)⟩,⟨(3301/3200:ℚ),(217/200:ℚ)⟩]]
  powers := ![⟨![⟨(1727208476581,1821610519260),(2058008276713,2158995563235)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩],![⟨(5006797852100,5280448630752),(5364629993237,5627874525503)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩],⟨(13777206585706,13802002364590),(16036516484634,16079074421417)⟩⟩,⟨![⟨(4938219070584,5044941088647),(5188471439936,5292667353721)⟩,⟨(1633509115282,1725704229088),(1927370970691,2025970098598)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩],![⟨(7573302258178,7736972214661),(7722231304813,7877310687357)⟩,⟨(4897986515343,5174428452501),(5227808480947,5495249137113)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩],⟨(13134636946140,13154749923077),(15275613504281,15311974660689)⟩⟩,⟨![⟨(40334204201,47668209723),(80952875905,93674025230)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩,⟨(48578114594635,51037797624234),(50867136786963,53519673843803)⟩],![⟨(1139673543984,1346901434716),(1499582255877,1735230583168)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩,⟨(18089028609393,19004940580531),(18404074590794,19363780462454)⟩],⟨(144504304037641,146686333572136),(170743341604882,173483943697324)⟩⟩,⟨![⟨(4938219070584,5044941088647),(5188471439936,5292667353721)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(1633509115282,1725704229088),(1927370970691,2025970098598)⟩],![⟨(7573302258178,7736972214661),(7722231304813,7877310687357)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(4897986515343,5174428452501),(5227808480947,5495249137113)⟩],⟨(13134636946140,13154749923077),(15275613504281,15311974660689)⟩⟩,⟨![⟨(40334204201,47668209723),(80952875905,93674025230)⟩,⟨(48578114594635,51037797624234),(50867136786963,53519673843803)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩],![⟨(1139673543984,1346901434716),(1499582255877,1735230583168)⟩,⟨(18089028609393,19004940580531),(18404074590794,19363780462454)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩],⟨(144504304037641,146686333572136),(170743341604882,173483943697324)⟩⟩,⟨![⟨(46360924236667,48637286564996),(48637426262111,51102061016631)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩],![⟨(17774894511273,18647657531463),(18097307656731,19014363858960)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩],⟨(133667631919792,135626684243162),(158140607948635,160609800512592)⟩⟩,⟨![⟨(9856350010061,9860672571197),(11762283683903,11822096869201)⟩,⟨(11045509340112,11079886250986),(12983003141777,13089351670285)⟩,⟨(11045509340112,11079886250986),(12983003141777,13089351670285)⟩],![⟨(9943162362390,9947522995601),(10627579651074,10681622676053)⟩,⟨(10379935508582,10412240955698),(11028480657289,11118818977073)⟩,⟨(10379935508582,10412240955698),(11028480657289,11118818977073)⟩],⟨(70996055585005,71781258489183),(95148128857474,96358651507484)⟩⟩]
  eps := ![![(2237/100000:ℚ),(2237/100000:ℚ),(1/100:ℚ)],![(2163/100000:ℚ),(1/100:ℚ),(2129/100000:ℚ)],![(2369/20000:ℚ),(383/20000:ℚ),(917/50000:ℚ)],![(1/100:ℚ),(2163/100000:ℚ),(2129/100000:ℚ)],![(383/20000:ℚ),(2369/20000:ℚ),(917/50000:ℚ)],![(939/50000:ℚ),(939/50000:ℚ),(437/4000:ℚ)],![(1523/50000:ℚ),(1523/50000:ℚ),(583/20000:ℚ)]]

private def path79_2 : TransverseBlockModel where
  bounds := ![![⟨(-401/640:ℚ),(-1887/3200:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩],![⟨(641/800:ℚ),(1311/1600:ℚ)⟩,⟨(-3893/6400:ℚ),(-459/800:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩],![⟨(559/3200:ℚ),(147/640:ℚ)⟩,⟨(1349/6400:ℚ),(421/1600:ℚ)⟩,⟨(2621/1600:ℚ),(1339/800:ℚ)⟩],![⟨(641/800:ℚ),(1311/1600:ℚ)⟩,⟨(2621/3200:ℚ),(1339/1600:ℚ)⟩,⟨(-3893/6400:ℚ),(-459/800:ℚ)⟩],![⟨(559/3200:ℚ),(147/640:ℚ)⟩,⟨(2621/1600:ℚ),(1339/800:ℚ)⟩,⟨(1349/6400:ℚ),(421/1600:ℚ)⟩],![⟨(641/400:ℚ),(1311/800:ℚ)⟩,⟨(1349/6400:ℚ),(421/1600:ℚ)⟩,⟨(1349/6400:ℚ),(421/1600:ℚ)⟩],![⟨(3123/3200:ℚ),(3357/3200:ℚ)⟩,⟨(6591/6400:ℚ),(11/10:ℚ)⟩,⟨(6591/6400:ℚ),(11/10:ℚ)⟩]]
  powers := ![⟨![⟨(1750057596553,1844973573444),(2137876017843,2240196300197)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩],![⟨(5032786397744,5305744178309),(5445700069705,5706335187967)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩],⟨(13796076727059,13821012624479),(16702161599603,16750308442653)⟩⟩,⟨![⟨(4813207007764,4921049528733),(5181946678127,5286213128030)⟩,⟨(1598766005131,1690100909053),(1938851817587,2037671518473)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩],![⟨(7497188930540,7665167526337),(7718404264570,7873707022696)⟩,⟨(4856680209817,5134134458225),(5240053953426,5507129838028)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩],⟨(12822609449260,12840512057418),(15529155555377,15567558246984)⟩⟩,⟨![⟨(31583775031,37604329949),(77938723856,90289979507)⟩,⟨(58701002708,68590239958),(122049210232,139482191476)⟩,⟨(48518852671988,50973590578516),(51976841866777,54724140225664)⟩],![⟨(1035000068261,1232293607182),(1477333578229,1711452432115)⟩,⟨(1321239559139,1543826071441),(1762831276048,2014626470031)⟩,⟨(18080750193537,18995518380219),(18553622158888,19534296125946)⟩],⟨(144157247413492,146332061770805),(177315894116951,180200183541170)⟩⟩,⟨![⟨(4813207007764,4921049528733),(5181946678127,5286213128030)⟩,⟨(5175427637284,5279764315512),(5556226754602,5656058620686)⟩,⟨(1598766005131,1690100909053),(1938851817587,2037671518473)⟩],![⟨(7497188930540,7665167526337),(7718404264570,7873707022696)⟩,⟨(7714577662179,7870103632902),(7933389419714,8075933110804)⟩,⟨(4856680209817,5134134458225),(5240053953426,5507129838028)⟩],⟨(12822609449260,12840512057418),(15529155555377,15567558246984)⟩⟩,⟨![⟨(31583775031,37604329949),(77938723856,90289979507)⟩,⟨(48518852671988,50973590578516),(51976841866777,54724140225664)⟩,⟨(58701002708,68590239958),(122049210232,139482191476)⟩],![⟨(1035000068261,1232293607182),(1477333578229,1711452432115)⟩,⟨(18080750193537,18995518380219),(18553622158888,19534296125946)⟩,⟨(1321239559139,1543826071441),(1762831276048,2014626470031)⟩],⟨(144157247413492,146332061770805),(177315894116951,180200183541170)⟩⟩,⟨![⟨(45222411988100,47406023343066),(48578114594635,51037797624234)⟩,⟨(58701002708,68590239958),(122049210232,139482191476)⟩,⟨(58701002708,68590239958),(122049210232,139482191476)⟩],![⟨(17609930656554,18460244535257),(18089028609393,19004940580531)⟩,⟨(1321239559139,1543826071441),(1762831276048,2014626470031)⟩,⟨(1321239559139,1543826071441),(1762831276048,2014626470031)⟩],⟨(128176837275868,130024806292168),(157965583700475,160431046493240)⟩⟩,⟨![⟨(9227681996757,9250185007906),(11656397829754,11712362290669)⟩,⟨(10986725666067,11019081982931),(13566149306100,13696066657896)⟩,⟨(10986725666067,11019081982931),(13566149306100,13696066657896)⟩],![⟨(9688322962487,9711949311955),(10591601574902,10642453757628)⟩,⟨(10359185385949,10389693573283),(11211693641405,11319063353634)⟩,⟨(10359185385949,10389693573283),(11211693641405,11319063353634)⟩],⟨(68220123021270,68959188458814),(99857924863336,101155789512058)⟩⟩]
  eps := ![![(551/20000:ℚ),(551/20000:ℚ),(1389/100000:ℚ)],![(2713/100000:ℚ),(177/12500:ℚ),(2663/100000:ℚ)],![(2989/20000:ℚ),(639/25000:ℚ),(2467/100000:ℚ)],![(177/12500:ℚ),(2713/100000:ℚ),(2663/100000:ℚ)],![(639/25000:ℚ),(2989/20000:ℚ),(2467/100000:ℚ)],![(2537/100000:ℚ),(2537/100000:ℚ),(1691/12500:ℚ)],![(1991/50000:ℚ),(1991/50000:ℚ),(951/25000:ℚ)]]

private def path79_3 : TransverseBlockModel where
  bounds := ![![⟨(-507/800:ℚ),(-3789/6400:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(159/200:ℚ),(2621/3200:ℚ)⟩,⟨(-39/64:ℚ),(-57/100:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(129/800:ℚ),(1453/6400:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩,⟨(131/80:ℚ),(337/200:ℚ)⟩],![⟨(159/200:ℚ),(2621/3200:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-39/64:ℚ),(-57/100:ℚ)⟩],![⟨(129/800:ℚ),(1453/6400:ℚ)⟩,⟨(131/80:ℚ),(337/200:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩],![⟨(159/100:ℚ),(2621/1600:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩],![⟨(153/160:ℚ),(1339/1280:ℚ)⟩,⟨(329/320:ℚ),(223/200:ℚ)⟩,⟨(329/320:ℚ),(223/200:ℚ)⟩]]
  powers := ![⟨![⟨(1773116549175,1868541810768),(2219879030292,2323472365399)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩],![⟨(5058805949871,5331059841657),(5527049626287,5784976070146)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩],⟨(13815383327580,13840462735442),(17390787087436,17444873756546)⟩⟩,⟨![⟨(4690417748714,4799265892454),(5175427637284,5279764315512)⟩,⟨(1564541270427,1655005868764),(1950380243307,2049419318709)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩],![⟨(7421253508508,7593474771494),(7714577662179,7870103632902)⟩,⟨(4815454818183,5093893101763),(5252306033262,5519014812248)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩],⟨(12518724360656,12534515518249),(15788156928381,15828669291890)⟩⟩,⟨![⟨(24252085289,29107111840),(75003687042,86990945063)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩,⟨(48459640471404,50909439851543),(53103078238870,55947371463070)⟩],![⟨(932716458517,1119437027625),(1455161957583,1687729215693)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩,⟨(18072472409356,18986097258312),(18703370898350,19705155971461)⟩],⟨(143817971822882,145985737394137),(184100331017049,187134405157365)⟩⟩,⟨![⟨(4690417748714,4799265892454),(5175427637284,5279764315512)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(1564541270427,1655005868764),(1950380243307,2049419318709)⟩],![⟨(7421253508508,7593474771494),(7714577662179,7870103632902)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(4815454818183,5093893101763),(5252306033262,5519014812248)⟩],⟨(12518724360656,12534515518249),(15788156928381,15828669291890)⟩⟩,⟨![⟨(24252085289,29107111840),(75003687042,86990945063)⟩,⟨(48459640471404,50909439851543),(53103078238870,55947371463070)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩],![⟨(932716458517,1119437027625),(1455161957583,1687729215693)⟩,⟨(18072472409356,18986097258312),(18703370898350,19705155971461)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩],⟨(143817971822882,145985737394137),(184100331017049,187134405157365)⟩⟩,⟨![⟨(44103270686827,46196652860681),(48518852671988,50973590578516)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩],![⟨(17445223957448,18273269594036),(18080750193537,18995518380219)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩],⟨(122871244927443,124613156316467),(157803876202371,160265893992002)⟩⟩,⟨![⟨(8627516110381,8666198534996),(11551169151488,11603339631679)⟩,⟨(10928157430717,10958510668771),(14167054859198,14322111892770)⟩,⟨(10928157430717,10958510668771),(14167054859198,14322111892770)⟩],![⟨(9435021249338,9477324212735),(10555643855919,10603318078456)⟩,⟨(10338442188315,10367157477132),(11395406993262,11520128611290)⟩,⟨(10338442188315,10367157477132),(11395406993262,11520128611290)⟩],⟨(65594489577700,66290508263876),(104833011983529,106224516866280)⟩⟩]
  eps := ![![(3269/100000:ℚ),(3269/100000:ℚ),(923/50000:ℚ)],![(3267/100000:ℚ),(471/25000:ℚ),(639/20000:ℚ)],![(18091/100000:ℚ),(639/20000:ℚ),(619/20000:ℚ)],![(471/25000:ℚ),(3267/100000:ℚ),(639/20000:ℚ)],![(639/20000:ℚ),(18091/100000:ℚ),(619/20000:ℚ)],![(3199/100000:ℚ),(3199/100000:ℚ),(4011/25000:ℚ)],![(4921/100000:ℚ),(4921/100000:ℚ),(4681/100000:ℚ)]]

private def path79_4 : TransverseBlockModel where
  bounds := ![![⟨(-2051/3200:ℚ),(-951/1600:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩],![⟨(631/800:ℚ),(131/160:ℚ)⟩,⟨(-3907/6400:ℚ),(-453/800:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩],![⟨(473/3200:ℚ),(359/1600:ℚ)⟩,⟨(1331/6400:ℚ),(451/1600:ℚ)⟩,⟨(2619/1600:ℚ),(1357/800:ℚ)⟩],![⟨(631/800:ℚ),(131/160:ℚ)⟩,⟨(2619/3200:ℚ),(1357/1600:ℚ)⟩,⟨(-3907/6400:ℚ),(-453/800:ℚ)⟩],![⟨(473/3200:ℚ),(359/1600:ℚ)⟩,⟨(2619/1600:ℚ),(1357/800:ℚ)⟩,⟨(1331/6400:ℚ),(451/1600:ℚ)⟩],![⟨(631/400:ℚ),(131/80:ℚ)⟩,⟨(1331/6400:ℚ),(451/1600:ℚ)⟩,⟨(1331/6400:ℚ),(451/1600:ℚ)⟩],![⟨(2997/3200:ℚ),(1669/1600:ℚ)⟩,⟨(6569/6400:ℚ),(113/100:ℚ)⟩,⟨(6569/6400:ℚ),(113/100:ℚ)⟩]]
  powers := ![⟨![⟨(1796386419285,1892316210236),(2304049211198,2408852359498)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩],![⟨(5084856422506,5356395557061),(5608676440356,5863795534982)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩],⟨(13835129190843,13860355532061),(18103019451393,18163411923062)⟩⟩,⟨![⟨(4569828779792,4679570464318),(5168914314569,5273320913690)⟩,⟨(1530830511006,1620415124328),(1961956359100,2061213599402)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩],![⟨(7345496969988,7521894653578),(7710751497756,7866500518062)⟩,⟨(4774310712709,5053704659978),(5264564712151,5530904053638)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩],⟨(12222795942460,12236570986703),(16052717980809,16095410118410)⟩⟩,⟨![⟨(18198971125,22033105794),(72146578122,83775743524)⟩,⟨(56155677199,65704310289),(153174561393,173852519732)⟩,⟨(48400477970119,50845345415381),(54245979329292,57189531685461)⟩],![⟨(832960699506,1008447735064),(1433068023954,1664061447510)⟩,⟨(1298367111342,1519139645412),(1927851274924,2188103551661)⟩,⟨(18064195257043,18976677215097),(18853319733940,19876358388800)⟩],⟨(143485754875928,145646622753988),(191102205905606,194292368883676)⟩⟩,⟨![⟨(4569828779792,4679570464318),(5168914314569,5273320913690)⟩,⟨(5162406707149,5266882920088),(5806541769749,5902983482710)⟩,⟨(1530830511006,1620415124328),(1961956359100,2061213599402)⟩],![⟨(7345496969988,7521894653578),(7710751497756,7866500518062)⟩,⟨(7706925771419,7862897678257),(8072309866067,8206384057194)⟩,⟨(4774310712709,5053704659978),(5264564712151,5530904053638)⟩],⟨(12222795942460,12236570986703),(16052717980809,16095410118410)⟩⟩,⟨![⟨(18198971125,22033105794),(72146578122,83775743524)⟩,⟨(48400477970119,50845345415381),(54245979329292,57189531685461)⟩,⟨(56155677199,65704310289),(153174561393,173852519732)⟩],![⟨(832960699506,1008447735064),(1433068023954,1664061447510)⟩,⟨(18064195257043,18976677215097),(18853319733940,19876358388800)⟩,⟨(1298367111342,1519139645412),(1927851274924,2188103551661)⟩],⟨(143485754875928,145646622753988),(191102205905606,194292368883676)⟩⟩,⟨![⟨(43003319155628,45008953377486),(48459640471404,50909439851543)⟩,⟨(56155677199,65704310289),(153174561393,173852519732)⟩,⟨(56155677199,65704310289),(153174561393,173852519732)⟩],![⟨(17280776030048,18086735115689),(18072472409356,18986097258312)⟩,⟨(1298367111342,1519139645412),(1927851274924,2188103551661)⟩,⟨(1298367111342,1519139645412),(1927851274924,2188103551661)⟩],⟨(117745990183365,119386693681368),(157656023951638,160114892740287)⟩⟩,⟨![⟨(8055107176597,8108072937438),(11446595418043,11495026274279)⟩,⟨(10869804202669,10898171803211),(14786010802310,14967830742998)⟩,⟨(10869804202669,10898171803211),(14786010802310,14967830742998)⟩],![⟨(9183279318508,9243663291738),(10519706540331,10564215704540)⟩,⟨(10317705924941,10344632680449),(11579615320158,11722007003680)⟩,⟨(10317705924941,10344632680449),(11579615320158,11722007003680)⟩],⟨(63111713902345,63767579059137),(110085752623657,111577588155923)⟩⟩]
  eps := ![![(3777/100000:ℚ),(3777/100000:ℚ),(23/1000:ℚ)],![(239/6250:ℚ),(2353/100000:ℚ),(3727/100000:ℚ)],![(21279/100000:ℚ),(479/12500:ℚ),(1859/50000:ℚ)],![(2353/100000:ℚ),(239/6250:ℚ),(3727/100000:ℚ)],![(479/12500:ℚ),(21279/100000:ℚ),(1859/50000:ℚ)],![(1933/50000:ℚ),(1933/50000:ℚ),(18479/100000:ℚ)],![(1173/20000:ℚ),(1173/20000:ℚ),(5547/100000:ℚ)]]

private def path79_5 : TransverseBlockModel where
  bounds := ![![⟨(-1037/1600:ℚ),(-3819/6400:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(313/400:ℚ),(2619/3200:ℚ)⟩,⟨(-1957/3200:ℚ),(-9/16:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(43/320:ℚ),(1419/6400:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩,⟨(1309/800:ℚ),(683/400:ℚ)⟩],![⟨(313/400:ℚ),(2619/3200:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-1957/3200:ℚ),(-9/16:ℚ)⟩],![⟨(43/320:ℚ),(1419/6400:ℚ)⟩,⟨(1309/800:ℚ),(683/400:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩],![⟨(313/200:ℚ),(2619/1600:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩],![⟨(1467/1600:ℚ),(6657/6400:ℚ)⟩,⟨(3279/3200:ℚ),(229/200:ℚ)⟩,⟨(3279/3200:ℚ),(229/200:ℚ)⟩]]
  powers := ![⟨![⟨(1819868293006,1916297751628),(2390418566411,2496364948099)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩],![⟨(5110937730249,5381751261241),(5690578331729,5942791978504)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩],⟨(13855317143483,13880693872458),(18839497525200,18906577281938)⟩⟩,⟨![⟨(4451417640392,4561943559810),(5162406707149,5266882920088)⟩,⟨(1497629335381,1586324697093),(1973580276271,2073054460680)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩],![⟨(7269920306044,7450427886062),(7706925771419,7862897678257)⟩,⟨(4733248269850,5013569413031),(5276829981815,5542797556079)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩],⟨(11934641917164,11946492705690),(16322940623977,16367884649046)⟩⟩,⟨![⟨(13287735508,16241237876),(69366213912,80643199268)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩,⟨(48341365145371,50781307242103),(55405678742374,58450785351357)⟩],![⟨(735891896249,899460658949),(1411052420016,1640449652106)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩,⟨(18055918736791,18967258250863),(19003467603265,20047901785932)⟩],⟨(143159894525928,145314000970718),(198327183089271,201679951141547)⟩⟩,⟨![⟨(4451417640392,4561943559810),(5162406707149,5266882920088)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(1497629335381,1586324697093),(1973580276271,2073054460680)⟩],![⟨(7269920306044,7450427886062),(7706925771419,7862897678257)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(4733248269850,5013569413031),(5276829981815,5542797556079)⟩],⟨(11934641917164,11946492705690),(16322940623977,16367884649046)⟩⟩,⟨![⟨(13287735508,16241237876),(69366213912,80643199268)⟩,⟨(48341365145371,50781307242103),(55405678742374,58450785351357)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩],![⟨(735891896249,899460658949),(1411052420016,1640449652106)⟩,⟨(18055918736791,18967258250863),(19003467603265,20047901785932)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩],⟨(143159894525928,145314000970718),(198327183089271,201679951141547)⟩⟩,⟨![⟨(41922376501932,43842703675487),(48400477970119,50845345415381)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩],![⟨(17116588513481,17900643540503),(18064195257043,18976677215097)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩],⟨(112796299260081,114340473125543),(157522569859797,159978596986052)⟩⟩,⟨![⟨(7509714609935,7575170631275),(11342674399621,11387419602744)⟩,⟨(10811665550674,10838064881207),(15423308920730,15633567965327)⟩,⟨(10811665550674,10838064881207),(15423308920730,15633567965327)⟩],![⟨(8933120052857,9010982731692),(10483789674579,10525146702204)⟩,⟨(10296976605114,10322119196476),(11764313358425,11924690959614)⟩,⟨(10296976605114,10322119196476),(11764313358425,11924690959614)⟩],⟨(60764676457334,61383095178546),(115628967530844,117228235852961)⟩⟩]
  eps := ![![(107/2500:ℚ),(107/2500:ℚ),(2751/100000:ℚ)],![(877/20000:ℚ),(1411/50000:ℚ),(4257/100000:ℚ)],![(12253/50000:ℚ),(4467/100000:ℚ),(271/6250:ℚ)],![(1411/50000:ℚ),(877/20000:ℚ),(4257/100000:ℚ)],![(4467/100000:ℚ),(12253/50000:ℚ),(271/6250:ℚ)],![(4537/100000:ℚ),(4537/100000:ℚ),(4167/20000:ℚ)],![(6813/100000:ℚ),(6813/100000:ℚ),(6403/100000:ℚ)]]

private def path79_6 : TransverseBlockModel where
  bounds := ![![⟨(-2097/3200:ℚ),(-1917/3200:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩],![⟨(621/800:ℚ),(1309/1600:ℚ)⟩,⟨(-3921/6400:ℚ),(-447/800:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩],![⟨(387/3200:ℚ),(701/3200:ℚ)⟩,⟨(1313/6400:ℚ),(481/1600:ℚ)⟩,⟨(2617/1600:ℚ),(55/32:ℚ)⟩],![⟨(621/800:ℚ),(1309/1600:ℚ)⟩,⟨(2617/3200:ℚ),(55/64:ℚ)⟩,⟨(-3921/6400:ℚ),(-447/800:ℚ)⟩],![⟨(387/3200:ℚ),(701/3200:ℚ)⟩,⟨(2617/1600:ℚ),(55/32:ℚ)⟩,⟨(1313/6400:ℚ),(481/1600:ℚ)⟩],![⟨(621/400:ℚ),(1309/800:ℚ)⟩,⟨(1313/6400:ℚ),(481/1600:ℚ)⟩,⟨(1313/6400:ℚ),(481/1600:ℚ)⟩],![⟨(2871/3200:ℚ),(3319/3200:ℚ)⟩,⟨(6547/6400:ℚ),(29/25:ℚ)⟩,⟨(6547/6400:ℚ),(29/25:ℚ)⟩]]
  powers := ![⟨![⟨(1843563257750,1940487415497),(2479019209639,2586038861174)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩],![⟨(5137049788270,5407126891364),(5772753161400,6021963828795)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩],⟨(13875950035488,13901480638576),(19600872618077,19675037106130)⟩⟩,⟨![⟨(4335161923240,4446365525585),(5155904812186,5260450332227)⟩,⟨(1464933360782,1552730613670),(1985252106187,2084942002709)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩],![⟨(7194524521184,7379075192664),(7703100483284,7859295113573)⟩,⟨(4692267870322,4973487644443),(5289101834000,5554695313474)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩],⟨(11654083425041,11664098435292),(16598928338505,16646198422055)⟩⟩,⟨![⟨(9385366921,11592981892),(66661415426,77592139456)⟩,⟨(53688303630,62902978018),(189444852467,213638883632)⟩,⟨(48282301974400,50717325303782),(56582310259791,59731297246827)⟩],![⟨(641695926971,792634888097),(1389115801509,1616894365319)⟩,⟨(1275587273760,1494519901192),(2096199542359,2363905507382)⟩,⟨(18047642848793,18957840365899),(19153813456537,20219784588679)⟩],⟨(142839709957346,144987176876620),(205781038993900,209303145945357)⟩⟩,⟨![⟨(4335161923240,4446365525585),(5155904812186,5260450332227)⟩,⟨(5149408626845,5254023147633),(6064611165774,6157220258659)⟩,⟨(1464933360782,1552730613670),(1985252106187,2084942002709)⟩],![⟨(7194524521184,7379075192664),(7703100483284,7859295113573)⟩,⟨(7699275633468,7855692824094),(8211784242979,8337181546931)⟩,⟨(4692267870322,4973487644443),(5289101834000,5554695313474)⟩],⟨(11654083425041,11664098435292),(16598928338505,16646198422055)⟩⟩,⟨![⟨(9385366921,11592981892),(66661415426,77592139456)⟩,⟨(48282301974400,50717325303782),(56582310259791,59731297246827)⟩,⟨(53688303630,62902978018),(189444852467,213638883632)⟩],![⟨(641695926971,792634888097),(1389115801509,1616894365319)⟩,⟨(18047642848793,18957840365899),(19153813456537,20219784588679)⟩,⟨(1275587273760,1494519901192),(2096199542359,2363905507382)⟩],⟨(142839709957346,144987176876620),(205781038993900,209303145945357)⟩⟩,⟨![⟨(40860262119625,42697683061953),(48341365145371,50781307242103)⟩,⟨(53688303630,62902978018),(189444852467,213638883632)⟩,⟨(53688303630,62902978018),(189444852467,213638883632)⟩],![⟨(16952663070420,17714997341862),(18055918736791,18967258250863)⟩,⟨(1275587273760,1494519901192),(2096199542359,2363905507382)⟩,⟨(1275587273760,1494519901192),(2096199542359,2363905507382)⟩],⟨(108017488282747,109469643690509),(157404061347010,159857565592997)⟩⟩,⟨![⟨(6990602481116,7066856707794),(11239403867692,11280517003580)⟩,⟨(10753741043626,10778189397971),(16079241775472,16319669692230)⟩,⟨(10753741043626,10778189397971),(16079241775472,16319669692230)⟩],![⟨(8684567168051,8779299339594),(10447893305343,10486111138092)⟩,⟨(10276254238149,10299617038493),(11949495968692,12128173076866)⟩,⟨(10276254238149,10299617038493),(11949495968692,12128173076866)⟩],⟨(58546568383914,59130072465506),(121475945463670,123190180627218)⟩⟩]
  eps := ![![(2389/50000:ℚ),(2389/50000:ℚ),(3199/100000:ℚ)],![(99/2000:ℚ),(823/25000:ℚ),(957/20000:ℚ)],![(3471/12500:ℚ),(51/1000:ℚ),(99/2000:ℚ)],![(823/25000:ℚ),(99/2000:ℚ),(957/20000:ℚ)],![(51/1000:ℚ),(3471/12500:ℚ),(99/2000:ℚ)],![(1303/25000:ℚ),(1303/25000:ℚ),(11559/50000:ℚ)],![(1553/20000:ℚ),(1553/20000:ℚ),(453/6250:ℚ)]]

private def path79_7 : TransverseBlockModel where
  bounds := ![![⟨(-53/80:ℚ),(-3849/6400:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(77/100:ℚ),(2617/3200:ℚ)⟩,⟨(-491/800:ℚ),(-111/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(43/400:ℚ),(277/1280:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(327/200:ℚ),(173/100:ℚ)⟩],![⟨(77/100:ℚ),(2617/3200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-491/800:ℚ),(-111/200:ℚ)⟩],![⟨(43/400:ℚ),(277/1280:ℚ)⟩,⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩],![⟨(77/50:ℚ),(2617/1600:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩],![⟨(351/400:ℚ),(6619/6400:ℚ)⟩,⟨(817/800:ℚ),(47/40:ℚ)⟩,⟨(817/800:ℚ),(47/40:ℚ)⟩]]
  powers := ![⟨![⟨(1867472402209,1964886183164),(2569883361615,2677902892489)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩],![⟨(5163192512307,5432522385038),(5855198830310,6101309545007)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩],⟨(13897030740419,13922718736416),(20387808660283,20469471755838)⟩⟩,⟨![⟨(4221039274687,4332816739669),(5149408626845,5254023147633)⟩,⟨(1432738213195,1519628905969),(1996971960275,2096876325691)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩],![⟨(7119310633645,7307837307587),(7699275633468,7855692824094)⟩,⟨(4651369899182,4933459641157),(5301380260478,5566597319745)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩],⟨(11380944981681,11389209408286),(16880786189861,16930458607751)⟩⟩,⟨![⟨(6362795012,7952562403),(64031007906,74621394055)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩,⟨(48223288434447,50653399572496),(57776007839621,61031232483978)⟩],![⟨(550593402985,688161159720),(1367258837665,1593396134670)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩,⟨(18039367593242,18948423560493),(19304356256346,20392005240396)⟩],⟨(142524542669070,144665478118849),(213469663585231,217168066420234)⟩⟩,⟨![⟨(4221039274687,4332816739669),(5149408626845,5254023147633)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(1432738213195,1519628905969),(1996971960275,2096876325691)⟩],![⟨(7119310633645,7307837307587),(7699275633468,7855692824094)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(4651369899182,4933459641157),(5301380260478,5566597319745)⟩],⟨(11380944981681,11389209408286),(16880786189861,16930458607751)⟩⟩,⟨![⟨(6362795012,7952562403),(64031007906,74621394055)⟩,⟨(48223288434447,50653399572496),(57776007839621,61031232483978)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩],![⟨(550593402985,688161159720),(1367258837665,1593396134670)⟩,⟨(18039367593242,18948423560493),(19304356256346,20392005240396)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩],⟨(142524542669070,144665478118849),(213469663585231,217168066420234)⟩⟩,⟨![⟨(39816795690874,41573671372343),(48282301974400,50717325303782)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩],![⟨(16789001387617,17529799026963),(18047642848793,18957840365899)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩],⟨(103404962289556,104769447653831),(157301050452934,159752362156660)⟩⟩,⟨![⟨(6497039586838,6582498979391),(11136781594999,11174315865532)⟩,⟨(10696030250565,10718544848967),(16754102695129,17026483419261)⟩,⟨(10696030250565,10718544848967),(16754102695129,17026483419261)⟩],![⟨(8437645261761,8548630585000),(10412017479545,10447109079173)⟩,⟨(10255538833392,10277126219816),(12135158131374,12332446116260)⟩,⟨(10255538833392,10277126219816),(12135158131374,12332446116260)⟩],⟨(56450880495884,57001836746747),(127640452908204,129477641712763)⟩⟩]
  eps := ![![(5271/100000:ℚ),(5271/100000:ℚ),(729/20000:ℚ)],![(5519/100000:ℚ),(1881/50000:ℚ),(5313/100000:ℚ)],![(15531/50000:ℚ),(573/10000:ℚ),(5559/100000:ℚ)],![(1881/50000:ℚ),(5519/100000:ℚ),(5313/100000:ℚ)],![(573/10000:ℚ),(15531/50000:ℚ),(5559/100000:ℚ)],![(1473/25000:ℚ),(1473/25000:ℚ),(25329/100000:ℚ)],![(109/1250:ℚ),(109/1250:ℚ),(2021/25000:ℚ)]]

private def path79_8 : TransverseBlockModel where
  bounds := ![![⟨(-2143/3200:ℚ),(-483/800:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩],![⟨(611/800:ℚ),(327/400:ℚ)⟩,⟨(-787/1280:ℚ),(-441/800:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩],![⟨(301/3200:ℚ),(171/800:ℚ)⟩,⟨(259/1280:ℚ),(511/1600:ℚ)⟩,⟨(523/320:ℚ),(1393/800:ℚ)⟩],![⟨(611/800:ℚ),(327/400:ℚ)⟩,⟨(523/640:ℚ),(1393/1600:ℚ)⟩,⟨(-787/1280:ℚ),(-441/800:ℚ)⟩],![⟨(301/3200:ℚ),(171/800:ℚ)⟩,⟨(523/320:ℚ),(1393/800:ℚ)⟩,⟨(259/1280:ℚ),(511/1600:ℚ)⟩],![⟨(611/400:ℚ),(327/200:ℚ)⟩,⟨(259/1280:ℚ),(511/1600:ℚ)⟩,⟨(259/1280:ℚ),(511/1600:ℚ)⟩],![⟨(549/640:ℚ),(33/32:ℚ)⟩,⟨(261/256:ℚ),(119/100:ℚ)⟩,⟨(261/256:ℚ),(119/100:ℚ)⟩]]
  powers := ![⟨![⟨(1891596816355,1989495036723),(2663043349265,2771985899042)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩],![⟨(5189365818653,5457937680310),(5937913278184,6180827616416)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩],⟨(13918562155643,13944411096274),(21200982349154,21290574833099)⟩⟩,⟨![⟨(4109027395018,4221277611660),(5142918148292,5247601363827)⟩,⟨(1401039527403,1487015611217),(2008739950020,2108857529862)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩],![⟨(7044279675700,7236714975750),(7695451222090,7852090809903)⟩,⟨(4610554745906,4893485693606),(5313665253047,5578503568834)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩],⟨(11115054435675,11121650285835),(17168620843872,17220774024768)⟩⟩,⟨![⟨(4095194251,5187198355),(61473820860,71729795866)⟩,⟨(51297514348,60184872136),(231309264503,259276368931)⟩,⟨(48164324502755,50589530020326),(58986905615423,62350756499460)⟩],![⟨(462851283582,586272901349),(1345482211657,1569955519761)⟩,⟨(1252900933342,1469967569141),(2267729202671,2541915450923)⟩,⟨(18031092970332,18939007834934),(19455094977435,20564562201664)⟩],⟨(142213757805833,144348256515781),(221399061797188,225280946328376)⟩⟩,⟨![⟨(4109027395018,4221277611660),(5142918148292,5247601363827)⟩,⟨(5136433373691,5241184978333),(6330568922662,6418885488827)⟩,⟨(1401039527403,1487015611217),(2008739950020,2108857529862)⟩],![⟨(7044279675700,7236714975750),(7695451222090,7852090809903)⟩,⟨(7691627249265,7848489071086),(8351807464157,8468321945795)⟩,⟨(4610554745906,4893485693606),(5313665253047,5578503568834)⟩],⟨(11115054435675,11121650285835),(17168620843872,17220774024768)⟩⟩,⟨![⟨(4095194251,5187198355),(61473820860,71729795866)⟩,⟨(48164324502755,50589530020326),(58986905615423,62350756499460)⟩,⟨(51297514348,60184872136),(231309264503,259276368931)⟩],![⟨(462851283582,586272901349),(1345482211657,1569955519761)⟩,⟨(18031092970332,18939007834934),(19455094977435,20564562201664)⟩,⟨(1252900933342,1469967569141),(2267729202671,2541915450923)⟩],⟨(142213757805833,144348256515781),(221399061797188,225280946328376)⟩⟩,⟨![⟨(38791797187983,40470448973280),(48223288434447,50653399572496)⟩,⟨(51297514348,60184872136),(231309264503,259276368931)⟩,⟨(51297514348,60184872136),(231309264503,259276368931)⟩],![⟨(16625605176449,17345051137560),(18039367593242,18948423560493)⟩,⟨(1252900933342,1469967569141),(2267729202671,2541915450923)⟩,⟨(1252900933342,1469967569141),(2267729202671,2541915450923)⟩],⟨(98954214239132,100235219465854),(157214093963658,159663555137089)⟩⟩,⟨![⟨(6028299522146,6121468027251),(11034805355559,11068813579586)⟩,⟨(10638532740676,10659130729914),(17448185767919,17754357992697)⟩,⟨(10638532740676,10659130729914),(17448185767919,17754357992697)⟩],![⟨(8192379866926,8318994641563),(10376162244346,10408140592742)⟩,⟨(10234830400213,10254646753801),(12321294942390,12537502996044)⟩,⟨(10234830400213,10254646753801),(12321294942390,12537502996044)⟩],⟨(54471392407176,54992012455587),(134136743842559,136105347331420)⟩⟩]
  eps := ![![(5759/100000:ℚ),(5759/100000:ℚ),(4087/100000:ℚ)],![(1523/25000:ℚ),(4231/100000:ℚ),(5839/100000:ℚ)],![(34383/100000:ℚ),(3179/50000:ℚ),(1541/25000:ℚ)],![(4231/100000:ℚ),(1523/25000:ℚ),(5839/100000:ℚ)],![(3179/50000:ℚ),(34383/100000:ℚ),(1541/25000:ℚ)],![(263/4000:ℚ),(263/4000:ℚ),(27473/100000:ℚ)],![(9679/100000:ℚ),(9679/100000:ℚ),(8909/100000:ℚ)]]

private def path79_9 : TransverseBlockModel where
  bounds := ![![⟨(-1083/1600:ℚ),(-3879/6400:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(303/400:ℚ),(523/640:ℚ)⟩,⟨(-1971/3200:ℚ),(-219/400:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(129/1600:ℚ),(1351/6400:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩,⟨(1307/800:ℚ),(701/400:ℚ)⟩],![⟨(303/400:ℚ),(523/640:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-1971/3200:ℚ),(-219/400:ℚ)⟩],![⟨(129/1600:ℚ),(1351/6400:ℚ)⟩,⟨(1307/800:ℚ),(701/400:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩],![⟨(303/200:ℚ),(523/320:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩],![⟨(1341/1600:ℚ),(6581/6400:ℚ)⟩,⟨(3257/3200:ℚ),(241/200:ℚ)⟩,⟨(3257/3200:ℚ),(241/200:ℚ)⟩]]
  powers := ![⟨![⟨(1915937591434,2014314959028),(2758531604907,2868316800517)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩],![⟨(5215569624155,5483372715661),(6020894482397,6260516561518)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩],⟨(13940547202597,13966560673004),(22041083295650,22139053336959)⟩⟩,⟨![⟨(3999104038752,4111728582935),(5136433373691,5241184978333)⟩,⟨(1369832947030,1454886771997),(2020556186969,2120885715497)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩],![⟨(6969432693967,7165708953039),(7691627249265,7848489071086)⟩,⟨(4569822804467,4853566095774),(5325956803526,5590414054700)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩],⟨(10856242926443,10861249113344),(17462540582301,17517255156411)⟩⟩,⟨![⟨(2462351798,3167401577),(58988688098,68916180552)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩,⟨(48105410156568,50525716619354),(60215137895321,63690035052986)⟩],![⟨(378800589275,487263267488),(1323786621065,1546573092699)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩,⟨(18022818980255,18929593189511),(19606028606476,20737453949988)⟩],⟨(141906745816156,144034889746768),(229575354967607,233648141603651)⟩⟩,⟨![⟨(3999104038752,4111728582935),(5136433373691,5241184978333)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(1369832947030,1454886771997),(2020556186969,2120885715497)⟩],![⟨(6969432693967,7165708953039),(7691627249265,7848489071086)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(4569822804467,4853566095774),(5325956803526,5590414054700)⟩],⟨(10856242926443,10861249113344),(17462540582301,17517255156411)⟩⟩,⟨![⟨(2462351798,3167401577),(58988688098,68916180552)⟩,⟨(48105410156568,50525716619354),(60215137895321,63690035052986)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩],![⟨(378800589275,487263267488),(1323786621065,1546573092699)⟩,⟨(18022818980255,18929593189511),(19606028606476,20737453949988)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩],⟨(141906745816156,144034889746768),(229575354967607,233648141603651)⟩⟩,⟨![⟨(37785086875281,39387796765571),(48164324502755,50589530020326)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩],![⟨(16462476173481,17160756250726),(18031092970332,18939007834934)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩],⟨(94660824021242,95862384690250),(157143753554127,159591718007485)⟩⟩,⟨![⟨(5583660755565,5683137250946),(10933472924668,10964007538972)⟩,⟨(10581248083286,10599946536787),(18161785833918,18503643597437)⟩,⟨(10581248083286,10599946536787),(18161785833918,18503643597437)⟩],![⟨(7948797509537,8090410432197),(10340327647154,10369205746424)⟩,⟨(10214128948014,10232178653841),(12507901609075,12743336786514)⟩,⟨(10214128948014,10232178653841),(12507901609075,12743336786514)⟩],⟨(52602161800061,53094511411102),(140979569551969,143088545175354)⟩⟩]
  eps := ![![(3121/50000:ℚ),(3121/50000:ℚ),(4527/100000:ℚ)],![(6669/100000:ℚ),(2351/50000:ℚ),(1273/20000:ℚ)],![(37727/100000:ℚ),(873/12500:ℚ),(1691/25000:ℚ)],![(2351/50000:ℚ),(6669/100000:ℚ),(1273/20000:ℚ)],![(873/12500:ℚ),(37727/100000:ℚ),(1691/25000:ℚ)],![(7263/100000:ℚ),(7263/100000:ℚ),(29553/100000:ℚ)],![(5321/50000:ℚ),(5321/50000:ℚ),(2431/25000:ℚ)]]

private def path79_10 : TransverseBlockModel where
  bounds := ![![⟨(-2189/3200:ℚ),(-1947/3200:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩],![⟨(601/800:ℚ),(1307/1600:ℚ)⟩,⟨(-3949/6400:ℚ),(-87/160:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩],![⟨(43/640:ℚ),(667/3200:ℚ)⟩,⟨(1277/6400:ℚ),(541/1600:ℚ)⟩,⟨(2613/1600:ℚ),(1411/800:ℚ)⟩],![⟨(601/800:ℚ),(1307/1600:ℚ)⟩,⟨(2613/3200:ℚ),(1411/1600:ℚ)⟩,⟨(-3949/6400:ℚ),(-87/160:ℚ)⟩],![⟨(43/640:ℚ),(667/3200:ℚ)⟩,⟨(2613/1600:ℚ),(1411/800:ℚ)⟩,⟨(1277/6400:ℚ),(541/1600:ℚ)⟩],![⟨(601/400:ℚ),(1307/800:ℚ)⟩,⟨(1277/6400:ℚ),(541/1600:ℚ)⟩,⟨(1277/6400:ℚ),(541/1600:ℚ)⟩],![⟨(2619/3200:ℚ),(3281/3200:ℚ)⟩,⟨(6503/6400:ℚ),(61/50:ℚ)⟩,⟨(6503/6400:ℚ),(61/50:ℚ)⟩]]
  powers := ![⟨![⟨(1940495819964,2039346933701),(2856380665455,2966924578745)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩],![⟨(5241803846207,5508827430000),(6104140456897,6340374927158)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩],⟨(13962988827008,13989170446255),(22908814171394,23015627819197)⟩⟩,⟨![⟨(3891247014953,4004150126855),(5129954300209,5234773988676)⟩,⟨(1339114124583,1423238436272),(2032420782726,2132960982902)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩],![⟨(6894770749722,7094820006553),(7687803715112,7844887607725)⟩,⟨(4529174473424,4813701145269),(5338254903764,5602328771325)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩],⟨(10604344842176,10607837276455),(17762655318387,17820014166962)⟩⟩,⟨![⟨(1349124375,1767352349),(56574447771,66179386667)⟩,⟨(48981947311,57548625390),(279225470937,311205528721)⟩,⟨(48046545373135,50461959341669),(61460839161106,65049234225869)⟩],![⟨(298864978093,391512991656),(1302172778364,1523249438533)⟩,⟨(1230308997954,1445483397867),(2442308197671,2722028944562)⟩,⟨(18014545623207,18920179624513),(19757156141859,20910678979507)⟩],⟨(141602924557068,143724783497980),(238004782281362,242276131894479)⟩⟩,⟨![⟨(3891247014953,4004150126855),(5129954300209,5234773988676)⟩,⟨(5123480925011,5228368392379),(6604549547636,6688096019046)⟩,⟨(1339114124583,1423238436272),(2032420782726,2132960982902)⟩],![⟨(6894770749722,7094820006553),(7687803715112,7844887607725)⟩,⟨(7683980619748,7841286419905),(8492374555268,8599801704214)⟩,⟨(4529174473424,4813701145269),(5338254903764,5602328771325)⟩],⟨(10604344842176,10607837276455),(17762655318387,17820014166962)⟩⟩,⟨![⟨(1349124375,1767352349),(56574447771,66179386667)⟩,⟨(48046545373135,50461959341669),(61460839161106,65049234225869)⟩,⟨(48981947311,57548625390),(279225470937,311205528721)⟩],![⟨(298864978093,391512991656),(1302172778364,1523249438533)⟩,⟨(18014545623207,18920179624513),(19757156141859,20910678979507)⟩,⟨(1230308997954,1445483397867),(2442308197671,2722028944562)⟩],⟨(141602924557068,143724783497980),(238004782281362,242276131894479)⟩⟩,⟨![⟨(36796485311025,38325496187254),(48105410156568,50525716619354)⟩,⟨(48981947311,57548625390),(279225470937,311205528721)⟩,⟨(48981947311,57548625390),(279225470937,311205528721)⟩],![⟨(16299616141051,16976916979635),(18022818980255,18929593189511)⟩,⟨(1230308997954,1445483397867),(2442308197671,2722028944562)⟩,⟨(1230308997954,1445483397867),(2442308197671,2722028944562)⟩],⟨(90520457470649,91646458948194),(157090595945845,159537429418595)⟩⟩,⟨![⟨(5162406707149,5266882920088),(10832782078901,10859895139172)⟩,⟨(10524175847872,10540991765814),(18895198477468,19274691745173)⟩,⟨(10524175847872,10540991765814),(18895198477468,19274691745173)⟩],![⟨(7706925771419,7862897678257),(10304513735623,10330304608175)⟩,⟨(10193434486224,10209721933369),(12694973446296,12949940704900)⟩,⟨(10193434486224,10209721933369),(12694973446296,12949940704900)⟩],⟨(50837513840904,51303521760149),(148184188496629,150443012950928)⟩⟩]
  eps := ![![(42/625:ℚ),(42/625:ℚ),(1241/25000:ℚ)],![(7249/100000:ℚ),(1293/25000:ℚ),(6889/100000:ℚ)],![(4109/10000:ℚ),(951/12500:ℚ),(7359/100000:ℚ)],![(1293/25000:ℚ),(7249/100000:ℚ),(6889/100000:ℚ)],![(951/12500:ℚ),(4109/10000:ℚ),(7359/100000:ℚ)],![(3977/50000:ℚ),(3977/50000:ℚ),(31571/100000:ℚ)],![(1451/12500:ℚ),(1451/12500:ℚ),(1053/10000:ℚ)]]

private def path79_11 : TransverseBlockModel where
  bounds := ![![⟨(-553/800:ℚ),(-3909/6400:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(149/200:ℚ),(2613/3200:ℚ)⟩,⟨(-989/1600:ℚ),(-27/50:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(43/800:ℚ),(1317/6400:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩,⟨(653/400:ℚ),(71/40:ℚ)⟩],![⟨(149/200:ℚ),(2613/3200:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-989/1600:ℚ),(-27/50:ℚ)⟩],![⟨(43/800:ℚ),(1317/6400:ℚ)⟩,⟨(653/400:ℚ),(71/40:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩],![⟨(149/100:ℚ),(2613/1600:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩],![⟨(639/800:ℚ),(6543/6400:ℚ)⟩,⟨(1623/1600:ℚ),(247/200:ℚ)⟩,⟨(1623/1600:ℚ),(247/200:ℚ)⟩]]
  powers := ![⟨![⟨(1965272595731,2064591945123),(2956623171640,3067838277169)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩],![⟨(5268068402745,5534301762658),(6187649251166,6420401287693)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩],⟨(13985889999151,14012243420729),(23804890856154,23921032540569)⟩⟩,⟨![⟨(3785434187550,3898522748978),(5123480925011,5228368392379)⟩,⟨(1308878721489,1392066657414),(2044333848956,2145083432423)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩],![⟨(6820294919238,7024048914873),(7683980619748,7841286419905)⟩,⟨(4488610156001,4773891143391),(5350559545629,5614247712708)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩],⟨(10359197777935,10361249457216),(18069076612419,18129164918037)⟩⟩,⟨![⟨(646024436,865388461),(54229942408,63518255684)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩,⟨(47987730129701,50398258159361),(62724144067336,66428520419577)⟩],![⟨(223610405495,299539542617),(1280641411437,1499985155716)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩,⟨(18006272899380,18910767140230),(19908476593480,21084235800700)⟩],⟨(141301742041834,143417374264582),(246693702220851,251171522114937)⟩⟩,⟨![⟨(3785434187550,3898522748978),(5123480925011,5228368392379)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(1308878721489,1392066657414),(2044333848956,2145083432423)⟩],![⟨(6820294919238,7024048914873),(7683980619748,7841286419905)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(4488610156001,4773891143391),(5350559545629,5614247712708)⟩],⟨(10359197777935,10361249457216),(18069076612419,18129164918037)⟩⟩,⟨![⟨(646024436,865388461),(54229942408,63518255684)⟩,⟨(47987730129701,50398258159361),(62724144067336,66428520419577)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩],![⟨(223610405495,299539542617),(1280641411437,1499985155716)⟩,⟨(18006272899380,18910767140230),(19908476593480,21084235800700)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩],⟨(141301742041834,143417374264582),(246693702220851,251171522114937)⟩⟩,⟨![⟨(35825813349343,37283329216708),(48046545373135,50461959341669)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩],![⟨(16137026867862,16793535974375),(18014545623207,18920179624513)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩],⟨(86528865384164,87583046866225),(157055193079644,159501273378646)⟩⟩,⟨![⟨(4763825829640,4872084228144),(10732730596117,10756473777923)⟩,⟨(10467315604053,10482265913478),(19648720019753,20067855262800)⟩,⟨(10467315604053,10482265913478),(19648720019753,20067855262800)⟩],![⟨(7466793358583,7636476953211),(10268720557655,10291437246286)⟩,⟨(10172747024301,10187276605855),(12882505872742,13157308110476)⟩,⟨(10172747024301,10187276605855),(12882505872742,13157308110476)⟩],⟨(49172030750716,49613497089466),(155766376233796,158185068985309)⟩⟩]
  eps := ![![(3597/50000:ℚ),(3597/50000:ℚ),(5399/100000:ℚ)],![(3917/50000:ℚ),(5643/100000:ℚ),(7411/100000:ℚ)],![(22233/50000:ℚ),(8229/100000:ℚ),(159/2000:ℚ)],![(5643/100000:ℚ),(3917/50000:ℚ),(7411/100000:ℚ)],![(8229/100000:ℚ),(22233/50000:ℚ),(159/2000:ℚ)],![(173/2000:ℚ),(173/2000:ℚ),(3353/10000:ℚ)],![(6289/50000:ℚ),(6289/50000:ℚ),(5663/50000:ℚ)]]

private def path79_12 : TransverseBlockModel where
  bounds := ![![⟨(-447/640:ℚ),(-981/1600:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩],![⟨(591/800:ℚ),(653/800:ℚ)⟩,⟨(-3963/6400:ℚ),(-429/800:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩],![⟨(129/3200:ℚ),(13/64:ℚ)⟩,⟨(1259/6400:ℚ),(571/1600:ℚ)⟩,⟨(2611/1600:ℚ),(1429/800:ℚ)⟩],![⟨(591/800:ℚ),(653/800:ℚ)⟩,⟨(2611/3200:ℚ),(1429/1600:ℚ)⟩,⟨(-3963/6400:ℚ),(-429/800:ℚ)⟩],![⟨(129/3200:ℚ),(13/64:ℚ)⟩,⟨(2611/1600:ℚ),(1429/800:ℚ)⟩,⟨(1259/6400:ℚ),(571/1600:ℚ)⟩],![⟨(591/400:ℚ),(653/400:ℚ)⟩,⟨(1259/6400:ℚ),(571/1600:ℚ)⟩,⟨(1259/6400:ℚ),(571/1600:ℚ)⟩],![⟨(2493/3200:ℚ),(1631/1600:ℚ)⟩,⟨(6481/6400:ℚ),(5/4:ℚ)⟩,⟨(6481/6400:ℚ),(5/4:ℚ)⟩]]
  powers := ![⟨![⟨(1990269013786,2090050978435),(3059291867247,3171087000337)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩],![⟨(5294363212240,5559795653388),(6271418949219,6500594244191)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩],⟨(14009253714097,14035782626435),(24730042585906,24856015627691)⟩⟩,⟨![⟨(3681643475648,3794826987272),(5117013245263,5221968186966)⟩,⟨(1279122408145,1361367494234),(2056295497384,2157253164440)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩],![⟨(6746006294115,6953396468326),(7680157963291,7837685507712)⟩,⟨(4448130260180,4734136395202),(5362870721018,5626170872867)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩],⟨(10120642493882,10121323590402),(18381917687323,18444822984950)⟩⟩,⟨![⟨(250006392,344672905),(51954018952,60931632024)⟩,⟨(46740246149,54992874321),(333659284719,369872124540)⟩,⟨(47928964403519,50334613044522),(64005187440463,67828060354303)⟩],![⟨(153840843189,212093655993),(1259193264109,1476780856588)⟩,⟨(1207812397172,1421068154949),(2619817044130,2904152050874)⟩,⟨(17998000808969,18901355736951),(20059988982540,21258122940115)⟩],⟨(141002680176954,143112133162563),(255648594023604,260341044003840)⟩⟩,⟨![⟨(3681643475648,3794826987272),(5117013245263,5221968186966)⟩,⟨(5110551258133,5215573369962),(6886688070371,6964968997523)⟩,⟨(1279122408145,1361367494234),(2056295497384,2157253164440)⟩],![⟨(6746006294115,6953396468326),(7680157963291,7837685507712)⟩,⟨(7676335745858,7834084871228),(8633480650070,8731617354234)⟩,⟨(4448130260180,4734136395202),(5362870721018,5626170872867)⟩],⟨(10120642493882,10121323590402),(18381917687323,18444822984950)⟩⟩,⟨![⟨(250006392,344672905),(51954018952,60931632024)⟩,⟨(47928964403519,50334613044522),(64005187440463,67828060354303)⟩,⟨(46740246149,54992874321),(333659284719,369872124540)⟩],![⟨(153840843189,212093655993),(1259193264109,1476780856588)⟩,⟨(17998000808969,18901355736951),(20059988982540,21258122940115)⟩,⟨(1207812397172,1421068154949),(2619817044130,2904152050874)⟩],⟨(141002680176954,143112133162563),(255648594023604,260341044003840)⟩⟩,⟨![⟨(34872892142202,36261078375786),(47987730129701,50398258159361)⟩,⟨(46740246149,54992874321),(333659284719,369872124540)⟩,⟨(46740246149,54992874321),(333659284719,369872124540)⟩],![⟨(15974710169611,16610615922785),(18006272899380,18910767140230)⟩,⟨(1207812397172,1421068154949),(2619817044130,2904152050874)⟩,⟨(1207812397172,1421068154949),(2619817044130,2904152050874)⟩],⟨(82681882541018,83667841027913),(157038122302908,159483839448198)⟩⟩,⟨![⟨(4387211692938,4498123348598),(10633316255462,10653740855221)⟩,⟨(10410666921595,10423768476520),(20422647511547,20883488281079)⟩,⟨(10410666921595,10423768476520),(20422647511547,20883488281079)⟩],![⟨(7228430175803,7411169741323),(10232948161401,10252603729386)⟩,⟨(10152066571732,10164842684809),(13070494407389,13365432499891)⟩,⟨(10152066571732,10164842684809),(13070494407389,13365432499891)⟩],⟨(47600541538538,48019145715940),(163742435396038,166331582897655)⟩⟩]
  eps := ![![(7663/100000:ℚ),(7663/100000:ℚ),(5831/100000:ℚ)],![(4211/50000:ℚ),(3057/50000:ℚ),(7933/100000:ℚ)],![(957/2000:ℚ),(8849/100000:ℚ),(1067/12500:ℚ)],![(3057/50000:ℚ),(4211/50000:ℚ),(7933/100000:ℚ)],![(8849/100000:ℚ),(957/2000:ℚ),(1067/12500:ℚ)],![(187/2000:ℚ),(187/2000:ℚ),(4429/12500:ℚ)],![(847/6250:ℚ),(847/6250:ℚ),(757/6250:ℚ)]]

private def path79_13 : TransverseBlockModel where
  bounds := ![![⟨(-1129/1600:ℚ),(-3939/6400:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(293/400:ℚ),(2611/3200:ℚ)⟩,⟨(-397/640:ℚ),(-213/400:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(43/1600:ℚ),(1283/6400:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩,⟨(261/160:ℚ),(719/400:ℚ)⟩],![⟨(293/400:ℚ),(2611/3200:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-397/640:ℚ),(-213/400:ℚ)⟩],![⟨(43/1600:ℚ),(1283/6400:ℚ)⟩,⟨(261/160:ℚ),(719/400:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩],![⟨(293/200:ℚ),(2611/1600:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩],![⟨(243/320:ℚ),(1301/1280:ℚ)⟩,⟨(647/640:ℚ),(253/200:ℚ)⟩,⟨(647/640:ℚ),(253/200:ℚ)⟩]]
  powers := ![⟨![⟨(2015486170441,2115725019531),(3164419598362,3276699913381)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩],![⟨(5320688193692,5585309042355),(6355447668644,6580952423665)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩],⟨(14033082991944,14059791118928),(25685012101294,25821339230395)⟩⟩,⟨![⟨(3579852853858,3693043412331),(5110551258133,5215573369962)⟩,⟨(1249840863960,1331137011017),(2068305839793,2169470279367)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩],![⟨(6671905981635,6882863469264),(7676335745858,7834084871228)⟩,⟨(4407735198786,4694437209603),(5375188421850,5638098245839)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩],⟨(9887900819987,9888522873639),(18701293444256,18767105673100)⟩⟩,⟨![⟨(65591861,94170553),(49745528807,58418363089)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩,⟨(47870248171838,50271023969251),(65304104277953,69248021067545)⟩],![⟨(90814043856,130382158778),(1237829096710,1453637167889)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩,⟨(17989729352167,18891945414966),(20211692341341,21432338940090)⟩],⟨(140705260169651,142808571445430),(264876059147102,269791557691914)⟩⟩,⟨![⟨(3579852853858,3693043412331),(5110551258133,5215573369962)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(1249840863960,1331137011017),(2068305839793,2169470279367)⟩],![⟨(6671905981635,6882863469264),(7676335745858,7834084871228)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(4407735198786,4694437209603),(5375188421850,5638098245839)⟩],⟨(9887900819987,9888522873639),(18701293444256,18767105673100)⟩⟩,⟨![⟨(65591861,94170553),(49745528807,58418363089)⟩,⟨(47870248171838,50271023969251),(65304104277953,69248021067545)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩],![⟨(90814043856,130382158778),(1237829096710,1453637167889)⟩,⟨(17989729352167,18891945414966),(20211692341341,21432338940090)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩],⟨(140705260169651,142808571445430),(264876059147102,269791557691914)⟩⟩,⟨![⟨(33937543141403,35258526733010),(47928964403519,50334613044522)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩],![⟨(15812667889621,16428159551311),(17998000808969,18901355736951)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩],⟨(78975426726412,79896620929206),(157039966571383,159485722950049)⟩⟩,⟨![⟨(4031863072093,4144385493584),(10534536837369,10551693773325)⟩,⟨(10354229370407,10365498951933),(21217278726109,21721946223532)⟩,⟨(10354229370407,10365498951933),(21217278726109,21721946223532)⟩],![⟨(6991867408125,7186998501971),(10197196595267,10213804126440)⟩,⟨(10131393138033,10142420183779),(13258934666130,13574307502715)⟩,⟨(10131393138033,10142420183779),(13258934666130,13574307502715)⟩],⟨(46118111905834,46515420163124),(172129205726923,174899986336184)⟩⟩]
  eps := ![![(254/3125:ℚ),(254/3125:ℚ),(313/5000:ℚ)],![(1803/20000:ℚ),(1317/20000:ℚ),(8453/100000:ℚ)],![(51237/100000:ℚ),(1893/20000:ℚ),(9119/100000:ℚ)],![(1317/20000:ℚ),(1803/20000:ℚ),(8453/100000:ℚ)],![(1893/20000:ℚ),(51237/100000:ℚ),(9119/100000:ℚ)],![(2011/20000:ℚ),(2011/20000:ℚ),(37281/100000:ℚ)],![(14529/100000:ℚ),(14529/100000:ℚ),(1289/10000:ℚ)]]

private def path79_14 : TransverseBlockModel where
  bounds := ![![⟨(-2281/3200:ℚ),(-1977/3200:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩],![⟨(581/800:ℚ),(261/320:ℚ)⟩,⟨(-3977/6400:ℚ),(-423/800:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩],![⟨(43/3200:ℚ),(633/3200:ℚ)⟩,⟨(1241/6400:ℚ),(601/1600:ℚ)⟩,⟨(2609/1600:ℚ),(1447/800:ℚ)⟩],![⟨(581/800:ℚ),(261/320:ℚ)⟩,⟨(2609/3200:ℚ),(1447/1600:ℚ)⟩,⟨(-3977/6400:ℚ),(-423/800:ℚ)⟩],![⟨(43/3200:ℚ),(633/3200:ℚ)⟩,⟨(2609/1600:ℚ),(1447/800:ℚ)⟩,⟨(1241/6400:ℚ),(601/1600:ℚ)⟩],![⟨(581/400:ℚ),(261/160:ℚ)⟩,⟨(1241/6400:ℚ),(601/1600:ℚ)⟩,⟨(1241/6400:ℚ),(601/1600:ℚ)⟩],![⟨(2367/3200:ℚ),(3243/3200:ℚ)⟩,⟨(6459/6400:ℚ),(32/25:ℚ)⟩,⟨(6459/6400:ℚ),(32/25:ℚ)⟩]]
  powers := ![⟨![⟨(2040925163268,2141615055063),(3272039312635,3384706241526)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩],![⟨(5347043266628,5610841870136),(6439733559677,6661474478324)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩],⟨(14057380878075,14084271979572),(26670555796620,26817779679679)⟩⟩,⟨![⟨(3480040352624,3593152627600),(5104094960787,5209183938892)⟩,⟨(1221029777394,1301371277543),(2080364988025,2181734877656)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩],![⟨(6597995105121,6812450732353),(7672513967566,7830484510539)⟩,⟨(4367425389584,4654793899407),(5387512640069,5650029825682)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩],⟨(9660825455785,9662685882775),(19027320478212,19096132034370)⟩⟩,⟨![⟨(6659642,10247530),(47603327870,55977299291)⟩,⟨(44571060213,52516259308),(395084339087,435726893558)⟩,⟨(47811581411914,50207490905645),(66621029747427,70688569912711)⟩],![⟨(36881962372,56752130885),(1216549686664,1430554731283)⟩,⟨(1185412083122,1396722627692),(2800147031894,3088199776596)⟩,⟨(17981458529170,18882536174565),(20363585713096,21606882358485)⟩],⟨(140409051207371,142506249360154),(274382822740654,279530053276871)⟩⟩,⟨![⟨(3480040352624,3593152627600),(5104094960787,5209183938892)⟩,⟨(5097644350391,5202799891279),(7177120038323,7249621871750)⟩,⟨(1221029777394,1301371277543),(2080364988025,2181734877656)⟩],![⟨(6597995105121,6812450732353),(7672513967566,7830484510539)⟩,⟨(7668692628535,7826884425729),(8775120986731,8863765506634)⟩,⟨(4367425389584,4654793899407),(5387512640069,5650029825682)⟩],⟨(9660825455785,9662685882775),(19027320478212,19096132034370)⟩⟩,⟨![⟨(6659642,10247530),(47603327870,55977299291)⟩,⟨(47811581411914,50207490905645),(66621029747427,70688569912711)⟩,⟨(44571060213,52516259308),(395084339087,435726893558)⟩],![⟨(36881962372,56752130885),(1216549686664,1430554731283)⟩,⟨(17981458529170,18882536174565),(20363585713096,21606882358485)⟩,⟨(1185412083122,1396722627692),(2800147031894,3088199776596)⟩],⟨(140409051207371,142506249360154),(274382822740654,279530053276871)⟩⟩,⟨![⟨(33019588100608,34275457906799),(47870248171838,50271023969251)⟩,⟨(44571060213,52516259308),(395084339087,435726893558)⟩,⟨(44571060213,52516259308),(395084339087,435726893558)⟩],![⟨(15650901899500,16246169625899),(17989729352167,18891945414966)⟩,⟨(1185412083122,1396722627692),(2800147031894,3088199776596)⟩,⟨(1185412083122,1396722627692),(2800147031894,3088199776596)⟩],⟨(75405497758388,76265251937578),(157061314665112,159507525193731)⟩⟩,⟨![⟨(3697084039072,3810258975185),(10436390123567,10450329936765)⟩,⟨(10298002520549,10307456836968),(22032912152242,22583585795554)⟩,⟨(10298002520549,10307456836968),(22032912152242,22583585795554)⟩],![⟨(6757137610191,6963986740276),(10161465907910,10175038506759)⟩,⟨(10110726732748,10120009116353),(13447822358546,13783926877170)⟩,⟨(10110726732748,10120009116353),(13447822358546,13783926877170)⟩],⟨(44720034330796,45097506832928),(180944074175409,183908283782330)⟩⟩]
  eps := ![![(2147/25000:ℚ),(2147/25000:ℚ),(3343/50000:ℚ)],![(9611/100000:ℚ),(441/6250:ℚ),(2243/25000:ℚ)],![(54623/100000:ℚ),(63/625:ℚ),(303/3125:ℚ)],![(441/6250:ℚ),(9611/100000:ℚ),(2243/25000:ℚ)],![(63/625:ℚ),(54623/100000:ℚ),(303/3125:ℚ)],![(10763/100000:ℚ),(10763/100000:ℚ),(19539/50000:ℚ)],![(15509/100000:ℚ),(15509/100000:ℚ),(6829/50000:ℚ)]]

private def path79_15 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-3969/6400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(2609/3200:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(0:ℚ),(1249/6400:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(163/100:ℚ),(91/50:ℚ)⟩],![⟨(18/25:ℚ),(2609/3200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩],![⟨(0:ℚ),(1249/6400:ℚ)⟩,⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(36/25:ℚ),(2609/1600:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(18/25:ℚ),(6467/6400:ℚ)⟩,⟨(403/400:ℚ),(259/200:ℚ)⟩,⟨(403/400:ℚ),(259/200:ℚ)⟩]]
  powers := ![⟨![⟨(2066587091089,2167722072434),(3382184058553,3495135269596)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩],![⟨(5373428351092,5636394077713),(6524274804310,6742159084868)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩],⟨(14082150443409,14109228315799),(27687443869315,27846127646201)⟩⟩,⟨![⟨(3382184058553,3495135269596),(5097644350391,5202799891279)⟩,⟨(1192684846010,1272066369130),(2092473053982,2194047059793)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩],![⟨(6524274804310,6742159084868),(7668692628535,7826884425729)⟩,⟨(4327201255368,4615206781419),(5399843367643,5661965606470)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩],⟨(9439944930239,9442981527471),(19360117093640,19432022883542)⟩⟩,⟨![⟨(0,2),(45526276580,53607294085)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩,⟨(47752964101000,50144013825810),(67956099185810,72149874557732)⟩],![⟨(0,2),(1195355829108,1407534203928)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩,⟨(17973188340170,18873128016038),(20515668151735,21781751768426)⟩],⟨(140113687827391,142204793871893),(284175735124323,289563652406408)⟩⟩,⟨![⟨(3382184058553,3495135269596),(5097644350391,5202799891279)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(1192684846010,1272066369130),(2092473053982,2194047059793)⟩],![⟨(6524274804310,6742159084868),(7668692628535,7826884425729)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(4327201255368,4615206781419),(5399843367643,5661965606470)⟩],⟨(9439944930239,9442981527471),(19360117093640,19432022883542)⟩⟩,⟨![⟨(0,2),(45526276580,53607294085)⟩,⟨(47752964101000,50144013825810),(67956099185810,72149874557732)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩],![⟨(0,2),(1195355829108,1407534203928)⟩,⟨(17973188340170,18873128016038),(20515668151735,21781751768426)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩],⟨(140113687827391,142204793871893),(284175735124323,289563652406408)⟩⟩,⟨![⟨(32118849077404,33311656068755),(47811581411914,50207490905645)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩],![⟨(15489414099828,16064648952911),(17981458529170,18882536174565)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩],⟨(71968176517980,72769684254967),(157102761418394,159549853714490)⟩⟩,⟨![⟨(3382184058553,3495135269596),(10338873897078,10349646752341)⟩,⟨(10241985942223,10249641629134),(22869846987498,23468764973763)⟩,⟨(10241985942223,10249641629134),(22869846987498,23468764973763)⟩],![⟨(6524274804310,6742159084868),(10125756148248,10136306939997)⟩,⟨(10090067365452,10097609496158),(13637153284833,13994284506053)⟩,⟨(10090067365452,10097609496158),(13637153284833,13994284506053)⟩],⟨(43401818341468,43760815881302),(190204985050283,193375063423340)⟩⟩]
  eps := ![![(9043/100000:ℚ),(9043/100000:ℚ),(711/10000:ℚ)],![(2553/25000:ℚ),(7527/100000:ℚ),(949/10000:ℚ)],![(29/50:ℚ),(2673/25000:ℚ),(1027/10000:ℚ)],![(7527/100000:ℚ),(2553/25000:ℚ),(949/10000:ℚ)],![(2673/25000:ℚ),(29/50:ℚ),(1027/10000:ℚ)],![(2869/25000:ℚ),(2869/25000:ℚ),(1633/4000:ℚ)],![(16493/100000:ℚ),(16493/100000:ℚ),(7209/50000:ℚ)]]

private def path79 : Fin 16 → TransverseBlockModel := ![path79_0,path79_1,path79_2,path79_3,path79_4,path79_5,path79_6,path79_7,path79_8,path79_9,path79_10,path79_11,path79_12,path79_13,path79_14,path79_15]

private def cell79 : TransverseTaylorCell 16 where
  path := path79
  rounded := ![![2088129094475,981716275152,716803697863,376672399644,708919737683,59383449642,381002607964],![981716275152,1963432550305,399514747861,-280747848576,387300579361,118766899285,-268533680077],![716803697863,399514747861,1280725343791,-80815538993,561646847068,654614218049,1324483275762],![376672399644,-280747848576,-80815538993,2505450366581,1195526294691,1879339240839,1915328850929],![708919737683,387300579361,561646847068,1195526294691,2502339811895,525657236978,2458633255637],![59383449642,118766899285,654614218049,1879339240839,525657236978,2533953458888,2008296221910],![381002607964,-268533680077,1324483275762,1915328850929,2458633255637,2008296221910,3984978796826]]

private theorem path79_0_valid : path79_0.Valid P K := by
  decide +kernel

private theorem path79_1_valid : path79_1.Valid P K := by
  decide +kernel

private theorem path79_2_valid : path79_2.Valid P K := by
  decide +kernel

private theorem path79_3_valid : path79_3.Valid P K := by
  decide +kernel

private theorem path79_4_valid : path79_4.Valid P K := by
  decide +kernel

private theorem path79_5_valid : path79_5.Valid P K := by
  decide +kernel

private theorem path79_6_valid : path79_6.Valid P K := by
  decide +kernel

private theorem path79_7_valid : path79_7.Valid P K := by
  decide +kernel

private theorem path79_8_valid : path79_8.Valid P K := by
  decide +kernel

private theorem path79_9_valid : path79_9.Valid P K := by
  decide +kernel

private theorem path79_10_valid : path79_10.Valid P K := by
  decide +kernel

private theorem path79_11_valid : path79_11.Valid P K := by
  decide +kernel

private theorem path79_12_valid : path79_12.Valid P K := by
  decide +kernel

private theorem path79_13_valid : path79_13.Valid P K := by
  decide +kernel

private theorem path79_14_valid : path79_14.Valid P K := by
  decide +kernel

private theorem path79_15_valid : path79_15.Valid P K := by
  decide +kernel


private def cell79StepRound : Fin 16 → Fin 7 → Fin 7 → ℤ := ![![![399706381055497,200094873393071,99703519769300,13980974057520,134679333876840,-35230581517546,85441559125780],![200094873393071,400189746786142,50491964194234,-120953127229325,14007193233515,-70461163035091,-84468356268607],![99703519769300,50491964194234,231481623837406,12652987100363,112110623690478,119019775331637,219304333077520],![13980974057520,-120953127229325,12652987100363,450148806699962,224550575107228,337686958194193,325531564523326],![134679333876840,14007193233515,112110623690478,224550575107228,449895645956877,124266017361345,435635809032701],![-35230581517546,-70461163035091,119019775331637,337686958194193,124266017361345,456706733525831,332440716164486],![85441559125780,-84468356268607,219304333077520,325531564523326,435635809032701,332440716164486,658070344760017]],![![341453318903725,170280723555183,90506655718949,20198864357123,114324594494698,-23996452033384,70363511447150],![170280723555183,340561447110366,46311339328442,-94304243395210,19964631014163,-47992904066768,-67957535080932],![90506655718949,46311339328442,201707562785196,7816304435272,96714765443197,103817909716158,194241208571126],![20198864357123,-94304243395210,7816304435272,389639673777673,193496803044810,291750020708636,285391281961990],![114324594494698,19964631014163,96714765443197,193496803044810,389182284028443,103073504189842,377975192459287],![-23996452033384,-47992904066768,103817909716158,291750020708636,103073504189842,395567930424794,292494426234951],![70363511447150,-67957535080932,194241208571126,285391281961990,377975192459287,292494426234951,578603206073552]],![![288889209726460,143234451649746,81770795764441,25106512278341,96161705066113,-14294160754079,57109988533771],![143234451649746,286468903299492,42370122732022,-70958444240180,24757555778262,-28588321508158,-53345877286420],![81770795764441,42370122732022,173748874423029,3583841715479,82243516601684,89498304370018,170164833926654],![25106512278341,-70958444240180,3583841715479,334176360984471,164993168426653,249925790931460,247842668663126],![96161705066113,24757555778262,82243516601684,164993168426653,333519471871151,84326638870017,324839092879564],![-14294160754079,-28588321508158,89498304370018,249925790931460,84326638870017,339424095301478,255097456431461],![57109988533771,-53345877286420,170164833926654,247842668663126,324839092879564,255097456431461,504290289432595]],![![241871081408511,118853416879546,73476215454360,28766964488450,80199846971633,-6056427283546,45710130060278],![118853416879546,237706833759092,38652823682364,-50765678249456,28433289627808,-12112854567092,-40546144194900],![73476215454360,38652823682364,148053551669253,-144587690780,68926138575086,76282877081115,147695566343114],![28766964488450,-50765678249456,-144587690780,284017772196119,139174943856201,212247097607981,213410981588865],![80199846971633,28433289627808,68926138575086,139174943856201,283296137490604,67762254594202,276775522952054],![-6056427283546,-12112854567092,76282877081115,212247097607981,67762254594202,288529974689097,220767720094895],![45710130060278,-40546144194900,147695566343114,213410981588865,276775522952054,220767720094895,436301602991297]],![![200005735613495,96994611569947,65603920976428,31286016711705,66232861996642,822750393962,35976146705721],![96994611569947,193989223139895,35140654658685,-33495153870762,31079465684882,1645500787924,-29433964896959],![65603920976428,35140654658685,124535502656075,-3428448457098,56737805360208,64138838159728,126841035008446],![31286016711705,-33495153870762,-3428448457098,238803258616563,115880555521851,178406594120216,181966040807290],![66232861996642,31079465684882,56737805360208,115880555521851,238120680649832,53178358673133,233465191053673],![822750393962,1645500787924,64138838159728,178406594120216,53178358673133,242545432279945,189367073606811],![35976146705721,-29433964896959,126841035008446,181966040807290,233465191053673,189367073606811,374309395583509]],![![162934115457096,77532168683878,58135934327422,32758326535628,54073012374552,6436072433898,27738616608045],![77532168683878,155064337367757,31813680225692,-18941535357896,32770468200405,12872144867797,-19898323332609],![58135934327422,31813680225692,103135241029057,-6248486398724,45667257669120,53046052010658,107573146214477],![32758326535628,-18941535357896,-6248486398724,198222077902164,94973618841048,148132888883764,153353621915655],![54073012374552,32770468200405,45667257669120,94973618841048,197650821523692,40446524637229,194581828925667],![6436072433898,12872144867797,53046052010658,148132888883764,40446524637229,201178940894422,160732416257193],![27738616608045,-19898323332609,107573146214477,153353621915655,194581828925667,160732416257193,317936713143656]],![![130330799307132,60356698683322,51054523996320,33266553907764,43546321766418,10860600428753,20840737749306],![60356698683322,120713397366645,28648570517308,-6927369659803,33566184445864,21721200857506,-11844983588359],![51054523996320,28648570517308,83803612330369,-8582305257978,35709831778351,42990166912993,89869317219170],![33266553907764,-6927369659803,-8582305257978,161997836811544,76336325253387,121184391394168,127437048225309],![43546321766418,33566184445864,35709831778351,76336325253387,161580448567391,29457174947210,159833043948204],![10860600428753,21721200857506,42990166912993,121184391394168,29457174947210,164174558307161,134717383359951],![20840737749306,-11844983588359,89869317219170,127437048225309,159833043948204,134717383359951,266840656980132]],![![101903856548592,45374735687177,44342113156655,32882290547999,34493951545225,14159081424330,15140122750467],![45374735687177,90749471374355,25618904032986,2699258815675,33512910219088,28318162848661,-5194747370427],![44342113156655,25618904032986,66501436569984,-10404491024065,26866894063976,33961871357057,73714635021710],![32882290547999,2699258815675,-10404491024065,129884519221902,59867055428733,97344954008975,104097556308870],![34493951545225,33512910219088,26866894063976,59867055428733,129638098478135,20114291764081,128961777126875],![14159081424330,28318162848661,33961871357057,97344954008975,20114291764081,131306825366032,111192533601951],![15140122750467,-5194747370427,73714635021710,104097556308870,128961777126875,111192533601951,220716340316005]],![![77393260262828,32510315111397,37982778663524,31667774750386,26771233996582,16380483756197,10507851245081],![32510315111397,65020630222795,22695487669335,10065479843058,32643866507698,32760967512394,117101004696],![37982778663524,22695487669335,51198910736498,-11687761008071,19146568623705,25957502673355,59101021130396],![31667774750386,10065479843058,-11687761008071,101667813855326,45482111660741,76426405792183,83234381212188],![26771233996582,32643866507698,19146568623705,45482111660741,101585511469339,12338593203700,101743270342546],![16380483756197,32760967512394,25957502673355,76426405792183,12338593203700,102383908465538,90045315261838],![10507851245081,117101004696,59101021130396,83234381212188,101743270342546,90045315261838,179292233527477]],![![56569730489385,21702382704039,31960186547565,29674907443605,20246783701730,17559733812553,6827599079596],![21702382704039,43404765408079,19845012916512,15274454708594,30978918434687,35119467625107,4140549190419],![31960186547565,19845012916512,37877348750288,-12398698360782,12564528485519,18979875036864,46026656106986],![29674907443605,15274454708594,-12398698360782,77162374156005,33114220921089,58264900442581,64761989077133],![20246783701730,30978918434687,12564528485519,33114220921089,77219567929138,6067439850967,77985346900874],![17559733812553,35119467625107,18979875036864,58264900442581,6067439850967,77244775479446,71177335628478],![6827599079596,4140549190419,46026656106986,64761989077133,77985346900874,71177335628478,142329463706649]],![![39234579333038,12906528362771,26259296604444,26947565405747,14803078900107,17718504109427,3996122472994],![12906528362771,25813056725542,17030235308124,18406772910730,28525460536541,35437008218855,6911547682314],![26259296604444,17030235308124,26527425592536,-12501313158779,7143789584173,13037762729341,34499951101503],![26947565405747,18406772910730,-12501313158779,56210316870149,22712473019319,42720654006954,48614158943971],![14803078900107,28525460536541,7143789584173,22712473019319,56368655911493,1250284647157,57529640373244],![17718504109427,35437008218855,13037762729341,42720654006954,1250284647157,55758416736295,54508132089138],![3996122472994,6911547682314,34499951101503,48614158943971,57529640373244,54508132089138,109626503353474]],![![25216906739494,6093569944184,20864936580837,23520518389223,10333852743242,16864521020630,1921158817474],![6093569944184,12187139888368,14208939212244,19520102829015,25277214946398,33729042041260,8451827094861],![20864936580837,14208939212244,17150950171254,-11953449000512,2916065462124,8147395505901,24536500396046],![23520518389223,19520102829015,-11953449000512,38682011408618,14243177950438,29678456743265,34740449145096],![10333852743242,25277214946398,2916065462124,14243177950438,38895179126607,-2145926939708,40248972160085],![16864521020630,33729042041260,8147395505901,29678456743265,-2145926939708,37825852249166,39971779188873],![1921158817474,8451827094861,24536500396046,34740449145096,40248972160085,39971779188873,81012885255188]],![![14374334315996,1250514087523,15762440661505,19420741892979,6744450129134,14991506490170,520958853034],![1250514087523,2501028175046,11333205258696,18649807721645,21214997766271,29983012980341,8768015214070],![15762440661505,11333205258696,9760783903368,-10707685868698,-77578211530,4332668321348,16162624138275],![19420741892979,18649807721645,-10707685868698,24474062742903,7689574423155,19045947160883,23108750343125],![6744450129134,21214997766271,-77578211530,7689574423155,24693435898984,-4140381393772,26048905331112],![14991506490170,29983012980341,4332668321348,19045947160883,-4140381393772,23378615482232,27518996876003],![520958853034,8768015214070,16162624138275,23108750343125,26048905331112,27518996876003,56352814168759]],![![6591518383615,-1619965609027,10937705431729,14668333129517,3951900186545,12080075541497,-274784113540],![-1619965609027,-3239931218053,8349447843709,15810703239284,16306759841582,24160151082994,7853391241412],![10937705431729,8349447843709,4381117624621,-8709883544401,-1786316109381,1625649947618,9414437030412],![14668333129517,15810703239284,-8709883544401,13508516330278,3051659516840,10753048653275,13703860109848],![3951900186545,16306759841582,-1786316109381,3051659516840,13690792305059,-4737127565954,14866962634097],![12080075541497,24160151082994,1625649947618,10753048653275,-4737127565954,12378698600893,17115826166847],![-274784113540,7853391241412,9414437030412,13703860109848,14866962634097,17115826166847,35543746037860]],![![1779457043470,-2498606942740,6376770735997,9275936169000,1882806738588,8096129523745,-527667878086],![-2498606942740,-4997213885480,5196964090742,10995294956748,10506604140419,16192259047490,5685654907070],![6376770735997,5196964090742,1048698626980,-5898344924289,-2148050087816,67680804214,4339712598940],![9275936169000,10995294956748,-5898344924289,5733450826768,347431936158,4752433004001,6528982774754],![1882806738588,10506604140419,-2148050087816,347431936158,5847069775762,-3924599858568,6672892658727],![8096129523745,16192259047490,67680804214,4752433004001,-3924599858568,4820113808215,8744713666783],![-527667878086,5685654907070,4339712598940,6528982774754,6672892658727,8744713666783,18516383301113]],![![-125190113486,-1350142607708,2065903473439,3250119579263,474003194924,2991612295850,-289443493118],![-1350142607708,-2700285215416,1807396190026,4175828401674,3755058983891,5983224591700,2228165607808],![2065903473439,1807396190026,-187296914842,-2203217549831,-1088993860560,-290111908835,998297877693],![3250119579263,4175828401674,-2203217549831,1121514180139,-387400216232,1018699186146,1605515328346],![474003194924,3755058983891,-1088993860560,-387400216232,1156010912381,-1675810002760,1469806857869],![2991612295850,5983224591700,-290111908835,1018699186146,-1675810002760,728587277311,2404397280071],![-289443493118,2228165607808,998297877693,1605515328346,1469806857869,2404397280071,5236218195213]]]

private theorem cell79StepRound0_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (0 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 16) * (cell79.path (0 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 16) * (cell79.path (0 : Fin 16)).matrix K a b) ≤ (cell79StepRound (0 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound1_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (1 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 16) * (cell79.path (1 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 16) * (cell79.path (1 : Fin 16)).matrix K a b) ≤ (cell79StepRound (1 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound2_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (2 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 16) * (cell79.path (2 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 16) * (cell79.path (2 : Fin 16)).matrix K a b) ≤ (cell79StepRound (2 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound3_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (3 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 16) * (cell79.path (3 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 16) * (cell79.path (3 : Fin 16)).matrix K a b) ≤ (cell79StepRound (3 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound4_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (4 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 16) * (cell79.path (4 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 16) * (cell79.path (4 : Fin 16)).matrix K a b) ≤ (cell79StepRound (4 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound5_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (5 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 16) * (cell79.path (5 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 16) * (cell79.path (5 : Fin 16)).matrix K a b) ≤ (cell79StepRound (5 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound6_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (6 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 16) * (cell79.path (6 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 16) * (cell79.path (6 : Fin 16)).matrix K a b) ≤ (cell79StepRound (6 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound7_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (7 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 16) * (cell79.path (7 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 16) * (cell79.path (7 : Fin 16)).matrix K a b) ≤ (cell79StepRound (7 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound8_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (8 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 16) * (cell79.path (8 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 16) * (cell79.path (8 : Fin 16)).matrix K a b) ≤ (cell79StepRound (8 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound9_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (9 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 16) * (cell79.path (9 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 16) * (cell79.path (9 : Fin 16)).matrix K a b) ≤ (cell79StepRound (9 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound10_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (10 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 16) * (cell79.path (10 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 16) * (cell79.path (10 : Fin 16)).matrix K a b) ≤ (cell79StepRound (10 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound11_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (11 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 16) * (cell79.path (11 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 16) * (cell79.path (11 : Fin 16)).matrix K a b) ≤ (cell79StepRound (11 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound12_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (12 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 16) * (cell79.path (12 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 16) * (cell79.path (12 : Fin 16)).matrix K a b) ≤ (cell79StepRound (12 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound13_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (13 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 16) * (cell79.path (13 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 16) * (cell79.path (13 : Fin 16)).matrix K a b) ≤ (cell79StepRound (13 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound14_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (14 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (14 : Fin 16) * (cell79.path (14 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (14 : Fin 16) * (cell79.path (14 : Fin 16)).matrix K a b) ≤ (cell79StepRound (14 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79StepRound15_valid :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound (15 : Fin 16) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (15 : Fin 16) * (cell79.path (15 : Fin 16)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (15 : Fin 16) * (cell79.path (15 : Fin 16)).matrix K a b) ≤ (cell79StepRound (15 : Fin 16) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell79Step_valid (i : Fin 16) :
    ∀ (a b : Fin 7), a≤b → (cell79StepRound i a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell79.path i).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell79.path i).matrix K a b) ≤ (cell79StepRound i a b : ℚ) + 1 := by
  fin_cases i
  · exact cell79StepRound0_valid
  · exact cell79StepRound1_valid
  · exact cell79StepRound2_valid
  · exact cell79StepRound3_valid
  · exact cell79StepRound4_valid
  · exact cell79StepRound5_valid
  · exact cell79StepRound6_valid
  · exact cell79StepRound7_valid
  · exact cell79StepRound8_valid
  · exact cell79StepRound9_valid
  · exact cell79StepRound10_valid
  · exact cell79StepRound11_valid
  · exact cell79StepRound12_valid
  · exact cell79StepRound13_valid
  · exact cell79StepRound14_valid
  · exact cell79StepRound15_valid

private theorem cell79Step_bounds : ∀ (a b : Fin 7), a≤b →
    1000 * ((cell79.rounded a b : ℚ) - 1) ≤ (∑ i : Fin 16, (cell79StepRound i a b : ℚ)) ∧
    (∑ i : Fin 16, (cell79StepRound i a b : ℚ)) + 16 ≤ 1000 * ((cell79.rounded a b : ℚ) + 1) := by
  decide +kernel

private theorem cell79_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*cell79.matrix K 0 b-(cell79.rounded 0 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell79Step_bounds 0 b hb
  exact transverse_round_of_weighted_steps cell79 K 0 b (fun i => cell79StepRound i 0 b)
    (fun i => cell79Step_valid i 0 b hb) hRound.1 hRound.2

private theorem cell79_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*cell79.matrix K 1 b-(cell79.rounded 1 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell79Step_bounds 1 b hb
  exact transverse_round_of_weighted_steps cell79 K 1 b (fun i => cell79StepRound i 1 b)
    (fun i => cell79Step_valid i 1 b hb) hRound.1 hRound.2

private theorem cell79_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*cell79.matrix K 2 b-(cell79.rounded 2 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell79Step_bounds 2 b hb
  exact transverse_round_of_weighted_steps cell79 K 2 b (fun i => cell79StepRound i 2 b)
    (fun i => cell79Step_valid i 2 b hb) hRound.1 hRound.2

private theorem cell79_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*cell79.matrix K 3 b-(cell79.rounded 3 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell79Step_bounds 3 b hb
  exact transverse_round_of_weighted_steps cell79 K 3 b (fun i => cell79StepRound i 3 b)
    (fun i => cell79Step_valid i 3 b hb) hRound.1 hRound.2

private theorem cell79_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*cell79.matrix K 4 b-(cell79.rounded 4 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell79Step_bounds 4 b hb
  exact transverse_round_of_weighted_steps cell79 K 4 b (fun i => cell79StepRound i 4 b)
    (fun i => cell79Step_valid i 4 b hb) hRound.1 hRound.2

private theorem cell79_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*cell79.matrix K 5 b-(cell79.rounded 5 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell79Step_bounds 5 b hb
  exact transverse_round_of_weighted_steps cell79 K 5 b (fun i => cell79StepRound i 5 b)
    (fun i => cell79Step_valid i 5 b hb) hRound.1 hRound.2

private theorem cell79_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*cell79.matrix K 6 b-(cell79.rounded 6 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell79Step_bounds 6 b hb
  exact transverse_round_of_weighted_steps cell79 K 6 b (fun i => cell79StepRound i 6 b)
    (fun i => cell79Step_valid i 6 b hb) hRound.1 hRound.2

private theorem cell79_valid : (cell79).ShiftValid P K 0 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact path79_0_valid
    · exact path79_1_valid
    · exact path79_2_valid
    · exact path79_3_valid
    · exact path79_4_valid
    · exact path79_5_valid
    · exact path79_6_valid
    · exact path79_7_valid
    · exact path79_8_valid
    · exact path79_9_valid
    · exact path79_10_valid
    · exact path79_11_valid
    · exact path79_12_valid
    · exact path79_13_valid
    · exact path79_14_valid
    · exact path79_15_valid
  · decide +kernel
  · decide +kernel
  · intro a
    fin_cases a
    · exact cell79_round0
    · exact cell79_round1
    · exact cell79_round2
    · exact cell79_round3
    · exact cell79_round4
    · exact cell79_round5
    · exact cell79_round6
  · decide +kernel

private def spatial79 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-18/25:ℚ),(-249/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial79_matches : ∀ a b, spatial79 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 79) M) D a b := by
  decide +kernel

private theorem cell79_path_matches : ∀ (j : Fin 16) (r : Fin 7) (l : Fin 3),
    ((cell79).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial79 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed79_slack : SeedSlack 79 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial79 a b).Contains (Y a b) := by
    rw [spatial79_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell79) (P:=P) (K:=K)
    (by norm_num) cell79_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell79_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((16:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((16:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

end HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.Hlawka320StrongSlice2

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
    (((-121/200:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-117/200:ℚ):ℝ)) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((219 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    tripleDeficit p k (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)-((0:ℚ):ℝ)≤tripleDeficit p k Y := by
  intro hp0 hp1 hk0 hk1 hb hm hd hSeed
  have hp : P.Contains p := ⟨hp0,hp1⟩
  have hk : K.Contains k := ⟨hk0,hk1⟩
  have hmean : M.Contains (averageOffDiagonal Y) := ⟨le_of_eq hm.symm,le_of_eq hm⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 79 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 79) Y).mp hSeed
    exact seed79_slack hp hk hs hmean hd hb

#print axioms solution
