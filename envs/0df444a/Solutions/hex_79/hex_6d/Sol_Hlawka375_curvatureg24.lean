-- Prove2me | solution 1 for Hlawka375.curvatureg24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:16:02.836729+00:00
-- url     : https://prove2.me/submissions/5c6c6aac-720b-4a3e-a9cd-9a9a1c491454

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

open HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem crossMatrix_swap {n : ℕ} (s : Bool) (a b c d e g : ℚ)
    (f h : Fin n → ℚ) (i j : Fin n) :
    crossMatrix s a b c d e g f h i j=crossMatrix s a b c d e g f h j i := by
  simp only [crossMatrix,rankOne]
  ring

private theorem transverseTaylorCell_matrix_swap {n : ℕ} (c : TransverseTaylorCell n)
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
  unfold TransverseBlockModel.part
  exact crossMatrix_swap _ _ _ _ _ _ _ _ _ _ _

theorem TransverseTaylorCell.valid_of_upper_rounding {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} (hPath : ∀ i, (c.path i).Valid P K)
    (hSymm : ∀ a b,c.rounded a b=c.rounded b a)
    (hRound : ∀ a b,a≤b → |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1)
    (hCheck : check 7 (fun a b => c.rounded a b-(if a=b then (7:ℤ) else 0))=true) : c.Valid P K := by
  refine ⟨hPath,hSymm,?_,hCheck⟩
  intro a b
  rcases le_total a b with hab | hba
  · exact hRound a b hab
  · rw [transverseTaylorCell_matrix_swap c K a b,hSymm a b]
    exact hRound b a hba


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

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
set_option Elab.async false

def seamIntegratedP : RatInterval := ⟨(15/4:ℚ),(199/50:ℚ)⟩
def seamIntegratedK (i : Fin 2) : RatInterval := RatInterval.point (![(17111/12500:ℚ),(147/100:ℚ)] i)
def seamIntegratedKRange : RatInterval := ⟨(17111/12500:ℚ),(147/100:ℚ)⟩
def seamIntegratedMean : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedGrowth (i : Fin 104) := SeamIntegratedGrowthOn ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ))
  seamIntegratedP seamIntegratedMean seamIntegratedK (seedBox i)

end HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
set_option Elab.async false


local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)


private def seamIntegratedPath78Step0 : TransverseBlockModel where
  bounds := ![![⟨(-469/720:ℚ),(-133/240:ℚ)⟩,⟨(983/1200:ℚ),(167/200:ℚ)⟩,⟨(983/1200:ℚ),(167/200:ℚ)⟩],![⟨(241/300:ℚ),(41/50:ℚ)⟩,⟨(-77/120:ℚ),(-791/1440:ℚ)⟩,⟨(241/300:ℚ),(41/50:ℚ)⟩],![⟨(547/3600:ℚ),(319/1200:ℚ)⟩,⟨(107/600:ℚ),(2057/7200:ℚ)⟩,⟨(649/400:ℚ),(397/240:ℚ)⟩],![⟨(983/1200:ℚ),(167/200:ℚ)⟩,⟨(983/1200:ℚ),(167/200:ℚ)⟩,⟨(-77/120:ℚ),(-791/1440:ℚ)⟩],![⟨(151/900:ℚ),(61/225:ℚ)⟩,⟨(983/600:ℚ),(167/100:ℚ)⟩,⟨(107/600:ℚ),(2057/7200:ℚ)⟩],![⟨(649/400:ℚ),(397/240:ℚ)⟩,⟨(107/600:ℚ),(2057/7200:ℚ)⟩,⟨(1199/7200:ℚ),(1943/7200:ℚ)⟩],![⟨(437/450:ℚ),(157/144:ℚ)⟩,⟨(599/600:ℚ),(8069/7200:ℚ)⟩,⟨(7097/7200:ℚ),(1591/1440:ℚ)⟩]]
  powers := ![⟨![⟨(954308493282,1093078865091),(1815869266199,2004016525869)⟩,⟨(4520866074041,4733103693885),(4878790533011,5085390214997)⟩,⟨(4520866074041,4733103693885),(4878790533011,5085390214997)⟩],![⟨(3107477483922,3559350027088),(4279606964862,4723028932448)⟩,⟨(6737163671138,7053448108376),(6997440615313,7293757703749)⟩,⟨(6737163671138,7053448108376),(6997440615313,7293757703749)⟩],⟨(9993077122799,9993138108064),(14064803215108,14107519470613)⟩⟩,⟨![⟨(4182974679101,4399053101780),(4539198056317,4751185057787)⟩,⟨(921424351781,1057553794329),(1710376523911,1894133332349)⟩,⟨(4182974679101,4399053101780),(4539198056317,4751185057787)⟩],![⟨(6481770649939,6816597151567),(6750740714333,7066009901526)⟩,⟨(3053737504981,3504890747711),(4154060034464,4600357562120)⟩,⟨(6481770649939,6816597151567),(6750740714333,7066009901526)⟩],⟨(8787249298651,8797266129514),(12543078842341,12568371949365)⟩⟩,⟨![⟨(5534846815,8537251901),(51279709860,69548119040)⟩,⟨(10469006238,15564027068),(68310764401,91123781129)⟩,⟨(61403431976849,68633339003884),(66019501987500,74121717662759)⟩],![⟨(239737490316,369784279947),(725649140639,984161824421)⟩,⟨(329185277872,489392064272),(836923099211,1116421371953)⟩,⟨(23325084974384,26071481883048),(24127577197240,27088623983244)⟩],⟨(232485975546975,239080885740335),(323247742834890,333392777883353)⟩⟩,⟨![⟨(4520866074041,4733103693885),(4878790533011,5085390214997)⟩,⟨(4520866074041,4733103693885),(4878790533011,5085390214997)⟩,⟨(921424351781,1057553794329),(1710376523911,1894133332349)⟩],![⟨(6737163671138,7053448108376),(6997440615313,7293757703749)⟩,⟨(6737163671138,7053448108376),(6997440615313,7293757703749)⟩,⟨(3053737504981,3504890747711),(4154060034464,4600357562120)⟩],⟨(9935659057188,9936224234461),(13845500239449,13885610253179)⟩⟩,⟨![⟨(8211888852,12380954912),(55453162780,74869069981)⟩,⟨(63680798867377,71338015597689),(68420582431291,76985964512481)⟩,⟨(10469006238,15564027068),(68310764401,91123781129)⟩],![⟨(291725361678,439830423103),(754452127335,1018609693016)⟩,⟨(23724876918039,26577644592010),(24533178827239,27604419130296)⟩,⟨(329185277872,489392064272),(836923099211,1116421371953)⟩],⟨(247648404740677,254816518975620),(345197820012365,356239770830241)⟩⟩,⟨![⟨(61403431976849,68633339003884),(66019501987500,74121717662759)⟩,⟨(10469006238,15564027068),(68310764401,91123781129)⟩,⟨(7971077155,12038574787),(54442543974,73582771349)⟩],![⟨(23325084974384,26071481883048),(24127577197240,27088623983244)⟩,⟨(329185277872,489392064272),(836923099211,1116421371953)⟩,⟨(287437640763,434111910658),(747580220449,1010405106165)⟩],⟨(232501959996681,239097469767377),(323278175955547,333424445212414)⟩⟩,⟨![⟨(8898776808737,8958977832065),(13828158574615,14105805721966)⟩,⟨(9933831213316,9937643089961),(15331232555127,15738347555564)⟩,⟨(9442660795835,9474006055743),(14534624901725,14871836303765)⟩],![⟨(9436098548818,9499934601915),(11632954529726,11866525516277)⟩,⟨(9967026950298,9970851565035),(12206822606527,12530970099100)⟩,⟨(9718735693871,9750997394559),(11906618900160,12182859097622)⟩],⟨(60595218205018,61573622609100),(134112399722362,137243826025078)⟩⟩]
  eps := ![![(1459/25000:ℚ),(1459/25000:ℚ),(309/25000:ℚ)],![(357/6250:ℚ),(53/4000:ℚ),(357/6250:ℚ)],![(7677/25000:ℚ),(41/1000:ℚ),(3901/100000:ℚ)],![(309/25000:ℚ),(701/12500:ℚ),(701/12500:ℚ)],![(941/25000:ℚ),(14287/50000:ℚ),(773/20000:ℚ)],![(3901/100000:ℚ),(19/500:ℚ),(7163/25000:ℚ)],![(6671/100000:ℚ),(1657/25000:ℚ),(53/800:ℚ)]]

private def seamIntegratedPath78Step1 : TransverseBlockModel where
  bounds := ![![⟨(-119/180:ℚ),(-203/360:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(59/75:ℚ),(983/1200:ℚ)⟩,⟨(-917/1440:ℚ),(-49/90:ℚ)⟩,⟨(59/75:ℚ),(983/1200:ℚ)⟩],![⟨(113/900:ℚ),(919/3600:ℚ)⟩,⟨(1313/7200:ℚ),(11/36:ℚ)⟩,⟨(321/200:ℚ),(1001/600:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(-917/1440:ℚ),(-49/90:ℚ)⟩],![⟨(283/1800:ℚ),(199/720:ℚ)⟩,⟨(491/300:ℚ),(17/10:ℚ)⟩,⟨(1313/7200:ℚ),(11/36:ℚ)⟩],![⟨(321/200:ℚ),(1001/600:ℚ)⟩,⟨(1313/7200:ℚ),(11/36:ℚ)⟩,⟨(557/3600:ℚ),(493/1800:ℚ)⟩],![⟨(1699/1800:ℚ),(3941/3600:ℚ)⟩,⟨(7211/7200:ℚ),(52/45:ℚ)⟩,⟨(3503/3600:ℚ),(2023/1800:ℚ)⟩]]
  powers := ![⟨![⟨(1022704761270,1166744505339),(1926159894794,2118503623147)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩],![⟨(3216349269838,3669346208155),(4407003784434,4847081236490)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩],⟨(10048381539056,10048812728425),(15740261743304,15803872079018)⟩⟩,⟨![⟨(3848107341690,4066448775659),(4520866074041,4733103693885)⟩,⟨(889396079946,1022882832497),(1659385295951,1840880779905)⟩,⟨(3848107341690,4066448775659),(4520866074041,4733103693885)⟩],![⟨(6218214247920,6571035438977),(6737163671138,7053448108376)⟩,⟨(3000461577497,3450791729788),(4091980451267,4539541348750)⟩,⟨(6218214247920,6571035438977),(6737163671138,7053448108376)⟩],⟨(7659189134584,7677209736819),(12372990598721,12396435897565)⟩⟩,⟨![⟨(2590401108,4174791137),(43642717227,59744618163)⟩,⟨(11442219480,16923721164),(89260421615,117243342552)⟩,⟨(58956458514500,65734088659024),(68164868559429,76680626380847)⟩],![⟨(164321787065,264827380371),(669708422818,916796124110)⟩,⟨(344069213505,508898770833),(956045507563,1255763404507)⟩,⟨(22886601843731,25517643912239),(24490347496054,27549898150906)⟩],⟨(216654089469337,222660238188867),(342918271839188,353866461018850)⟩⟩,⟨![⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(889396079946,1022882832497),(1659385295951,1840880779905)⟩],![⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(3000461577497,3450791729788),(4091980451267,4539541348750)⟩],⟨(9816367400199,9817970799777),(15161812007569,15218018037684)⟩⟩,⟨![⟨(6340528266,9703473835),(59875879859,80482632811)⟩,⟨(63438205620925,71049617605770),(73144799732710,82639314703214)⟩,⟨(11442219480,16923721164),(89260421615,117243342552)⟩],![⟨(256506031874,392553973966),(783809906811,1053564224354)⟩,⟨(23682656475969,26524137466327),(25309619284674,28594918582428)⟩,⟨(344069213505,508898770833),(956045507563,1255763404507)⟩],⟨(246009868621034,253115616786219),(390471431132335,403403311203500)⟩⟩,⟨![⟨(58956458514500,65734088659024),(68164868559429,76680626380847)⟩,⟨(11442219480,16923721164),(89260421615,117243342552)⟩,⟨(5948667895,9137399306),(57749226073,77786468171)⟩],![⟨(22886601843731,25517643912239),(24490347496054,27549898150906)⟩,⟨(344069213505,508898770833),(956045507563,1255763404507)⟩,⟨(248493100516,381695654112),(769834446887,1036943813259)⟩],⟨(216675475909345,222682412929322),(343057813620283,354011738366549)⟩⟩,⟨![⟨(7946668153168,8052917995789),(14040732095740,14336054974505)⟩,⟨(10057412126240,10060944112271),(17197511636135,17779007078317)⟩,⟨(8969903967346,9026432463298),(15495752324799,15917653371476)⟩],![⟨(8919557921675,9038815654244),(11716068027304,11962495557866)⟩,⟨(10026751426724,10030272645257),(12879053647623,13314530078992)⟩,⟨(9473544955986,9533247406496),(12267778073740,12601791440839)⟩],⟨(55843355460505,56703848543445),(151820718114332,155537026207380)⟩⟩]
  eps := ![![(6503/100000:ℚ),(6503/100000:ℚ),(49/2000:ℚ)],![(653/10000:ℚ),(2613/100000:ℚ),(653/10000:ℚ)],![(35521/100000:ℚ),(5499/100000:ℚ),(2631/50000:ℚ)],![(49/2000:ℚ),(6341/100000:ℚ),(6341/100000:ℚ)],![(1271/25000:ℚ),(32183/100000:ℚ),(2583/50000:ℚ)],![(2631/50000:ℚ),(259/5000:ℚ),(32353/100000:ℚ)],![(8389/100000:ℚ),(8423/100000:ℚ),(331/4000:ℚ)]]

private def seamIntegratedPath78Step2 : TransverseBlockModel where
  bounds := ![![⟨(-161/240:ℚ),(-413/720:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(77/100:ℚ),(491/600:ℚ)⟩,⟨(-91/144:ℚ),(-259/480:ℚ)⟩,⟨(77/100:ℚ),(491/600:ℚ)⟩],![⟨(119/1200:ℚ),(881/3600:ℚ)⟩,⟨(671/3600:ℚ),(781/2400:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-91/144:ℚ),(-259/480:ℚ)⟩],![⟨(11/75:ℚ),(169/600:ℚ)⟩,⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(671/3600:ℚ),(781/2400:ℚ)⟩],![⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(671/3600:ℚ),(781/2400:ℚ)⟩,⟨(343/2400:ℚ),(667/2400:ℚ)⟩],![⟨(11/12:ℚ),(1319/1200:ℚ)⟩,⟨(3617/3600:ℚ),(2857/2400:ℚ)⟩,⟨(461/480:ℚ),(2743/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1094706936095,1243986971960),(2041391229640,2237715544252)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩],![⟨(3327076289783,3780774034341),(4536249945114,4972509368809)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩],⟨(10110225051640,10111210448377),(17581961221707,17670389193809)⟩⟩,⟨![⟨(3533727743498,3752668652266),(4502589581675,4715072842965)⟩,⟨(858208746348,989052796302),(1609540921834,1788734468592)⟩,⟨(3533727743498,3752668652266),(4502589581675,4715072842965)⟩],![⟨(5960073778882,6329345002977),(6723600156807,7040895895849)⟩,⟨(2947649783976,3397053774806),(4030363549712,4479072327098)⟩,⟨(5960073778882,6329345002977),(6723600156807,7040895895849)⟩],⟨(6659463786834,6683364705681),(12206162528717,12227815848102)⟩⟩,⟨![⟨(1012827644,1723341843),(36890977460,50994727886)⟩,⟨(12481640713,18368558375),(114685991303,148473593759)⟩,⟨(56581766529481,62927526494241),(70360922259416,79305113337615)⟩],![⟨(102992148121,175242726646),(615989553587,851487865774)⟩,⟨(359278838808,528731316178),(1083005814979,1402069804533)⟩,⟨(22451689862277,24969692452301),(24855435535164,28015026933623)⟩],⟨(201752434025190,207214152433155),(363646773283266,375452610549168)⟩⟩,⟨![⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(858208746348,989052796302),(1609540921834,1788734468592)⟩],![⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(2947649783976,3397053774806),(4030363549712,4479072327098)⟩],⟨(9699335828157,9701945473926),(16605661104885,16680704214816)⟩⟩,⟨![⟨(4808383060,7477266017),(64557560041,86398848303)⟩,⟨(63196290783980,70762093466442),(78103929939336,88597912719477)⟩,⟨(12481640713,18368558375),(114685991303,148473593759)⟩],![⟨(223530204323,347600176337),(813722265164,1089022981989)⟩,⟨(23640468267347,26470683712162),(26096404804482,29602697290080)⟩,⟨(359278838808,528731316178),(1083005814979,1402069804533)⟩],⟨(244383199520054,251427132923031),(440751382348668,455839087729286)⟩⟩,⟨![⟨(56581766529481,62927526494241),(70360922259416,79305113337615)⟩,⟨(12481640713,18368558375),(114685991303,148473593759)⟩,⟨(4337403800,6785170947),(61204038119,82163649406)⟩],![⟨(22451689862277,24969692452301),(24855435535164,28015026933623)⟩,⟨(359278838808,528731316178),(1083005814979,1402069804533)⟩,⟨(212355786245,332196488251),(792411724213,1063776853489)⟩],⟨(201772977147162,207235439280748),(363893919443897,375710049732224)⟩⟩,⟨![⟨(7072965303634,7215939721560),(14255692227617,14569106802064)⟩,⟨(10178236315363,10189270968682),(19225216757474,20011609274101)⟩,⟨(8515096190038,8594563606525),(16502685458927,17017586714056)⟩],![⟨(8417413253912,8587564627311),(11799434984327,12058848195225)⟩,⟨(10082785171084,10093716341810),(13566669577114,14121603628865)⟩,⟨(9231455537028,9317608400786),(12633552525165,13027732737116)⟩],⟨(51581049181538,52338906118478),(171883711282794,176285547439952)⟩⟩]
  eps := ![![(3577/50000:ℚ),(3577/50000:ℚ),(729/20000:ℚ)],![(1841/25000:ℚ),(3929/100000:ℚ),(1841/25000:ℚ)],![(20173/50000:ℚ),(6909/100000:ℚ),(3309/50000:ℚ)],![(729/20000:ℚ),(7071/100000:ℚ),(7071/100000:ℚ)],![(6383/100000:ℚ),(8907/25000:ℚ),(6441/100000:ℚ)],![(3309/50000:ℚ),(3283/50000:ℚ),(359/1000:ℚ)],![(10093/100000:ℚ),(10231/100000:ℚ),(989/10000:ℚ)]]

private def seamIntegratedPath78Step3 : TransverseBlockModel where
  bounds := ![![⟨(-49/72:ℚ),(-7/12:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(113/150:ℚ),(327/400:ℚ)⟩,⟨(-301/480:ℚ),(-77/144:ℚ)⟩,⟨(113/150:ℚ),(327/400:ℚ)⟩],![⟨(131/1800:ℚ),(281/1200:ℚ)⟩,⟨(457/2400:ℚ),(1243/3600:ℚ)⟩,⟨(157/100:ℚ),(509/300:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(-301/480:ℚ),(-77/144:ℚ)⟩],![⟨(49/360:ℚ),(1033/3600:ℚ)⟩,⟨(49/30:ℚ),(44/25:ℚ)⟩,⟨(457/2400:ℚ),(1243/3600:ℚ)⟩],![⟨(157/100:ℚ),(509/300:ℚ)⟩,⟨(457/2400:ℚ),(1243/3600:ℚ)⟩,⟨(59/450:ℚ),(203/720:ℚ)⟩],![⟨(1601/1800:ℚ),(3973/3600:ℚ)⟩,⟨(2419/2400:ℚ),(4411/3600:ℚ)⟩,⟨(853/900:ℚ),(4183/3600:ℚ)⟩]]
  powers := ![⟨![⟨(1170439149777,1324914879182),(2161708163909,2361774550359)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩],![⟨(3439657909553,3893627400041),(4667344907000,5099308316974)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩],⟨(10178935221255,10180540339259),(19603187400466,19720851069914)⟩⟩,⟨![⟨(3238985427048,3457020394166),(4484368467504,4697092415132)⟩,⟨(827847549639,956050590438),(1560826132439,1737679662816)⟩,⟨(3238985427048,3457020394166),(4484368467504,4697092415132)⟩],![⟨(5707351563050,6091546626104),(6710050171616,7028353266383)⟩,⟨(2895302207679,3343677693252),(3969209400715,4418951162931)⟩,⟨(5707351563050,6091546626104),(6710050171616,7028353266383)⟩],⟨(5775529387943,5803536407128),(12042529324622,12062444884435)⟩⟩,⟨![⟨(295634548,540126476),(30953502202,43223410053)⟩,⟨(13590196437,19901856655),(145181453119,185409658730)⟩,⟨(54277982483992,60211662214606),(72608418695261,81996285686601)⟩],![⟨(55815858024,101975979025),(564494410816,788258893306)⟩,⟨(374814011498,548887925376),(1217794149206,1555231696290)⟩,⟨(22020358831591,24427628794113),(25222836420167,28484009679576)⟩],⟨(187732860481078,192691626971134),(385483670204995,398204846064938)⟩⟩,⟨![⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(827847549639,956050590438),(1560826132439,1737679662816)⟩],![⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(2895302207679,3343677693252),(3969209400715,4418951162931)⟩],⟨(9584514204424,9588099105556),(18187424625515,18284400697150)⟩⟩,⟨![⟨(3571876589,5650682714),(69508085488,92627902071)⟩,⟨(62955053148026,70475441418642),(83305275369358,94872515948621)⟩,⟨(13590196437,19901856655),(145181453119,185409658730)⟩],![⟨(192801002135,305009779076),(844188992618,1124983586956)⟩,⟨(23598312300384,26417283330604),(26893490240623,30627749208621)⟩,⟨(374814011498,548887925376),(1217794149206,1555231696290)⟩],⟨(242768061145377,249750716820409),(496492797810654,514032582771236)⟩⟩,⟨![⟨(54277982483992,60211662214606),(72608418695261,81996285686601)⟩,⟨(13590196437,19901856655),(145181453119,185409658730)⟩,⟨(3077550594,4910753300),(64811324231,86718804198)⟩],![⟨(22020358831591,24427628794113),(25222836420167,28484009679576)⟩,⟨(374814011498,548887925376),(1217794149206,1555231696290)⟩,⟨(179030162463,285672951131),(815311958116,1090903154538)⟩],⟨(187749534480355,192708893561049),(385837188680122,398573279062540)⟩⟩,⟨![⟨(6273254845468,6444594562797),(14473055952400,14804983778093)⟩,⟨(10300121553961,10318819461089),(21422965519424,22447787211113)⟩,⟨(8077778801852,8178044256834),(17556789992312,18173465379180)⟩],![⟨(7929672975048,8146253993917),(11883055144190,12155583397351)⟩,⟨(10138952691566,10157358027349),(14269556479760,14952176773295)⟩,⟨(8992468248057,9104087288689),(13003922922904,13460680633329)⟩],⟨(47773230692672,48442101474409),(194583797639543,199787179526199)⟩⟩]
  eps := ![![(7791/100000:ℚ),(7791/100000:ℚ),(4819/100000:ℚ)],![(4107/50000:ℚ),(2637/50000:ℚ),(4107/50000:ℚ)],![(22571/50000:ℚ),(8331/100000:ℚ),(797/10000:ℚ)],![(4819/100000:ℚ),(7797/100000:ℚ),(7797/100000:ℚ)],![(7663/100000:ℚ),(38917/100000:ℚ),(961/12500:ℚ)],![(797/10000:ℚ),(1989/25000:ℚ),(19649/50000:ℚ)],![(1473/12500:ℚ),(6027/50000:ℚ),(717/6250:ℚ)]]

private def seamIntegratedPath78Step4 : TransverseBlockModel where
  bounds := ![![⟨(-497/720:ℚ),(-427/720:ℚ)⟩,⟨(979/1200:ℚ),(179/200:ℚ)⟩,⟨(979/1200:ℚ),(179/200:ℚ)⟩],![⟨(221/300:ℚ),(49/60:ℚ)⟩,⟨(-28/45:ℚ),(-763/1440:ℚ)⟩,⟨(221/300:ℚ),(49/60:ℚ)⟩],![⟨(167/3600:ℚ),(161/720:ℚ)⟩,⟨(7/36:ℚ),(2629/7200:ℚ)⟩,⟨(621/400:ℚ),(2053/1200:ℚ)⟩],![⟨(979/1200:ℚ),(179/200:ℚ)⟩,⟨(979/1200:ℚ),(179/200:ℚ)⟩,⟨(-28/45:ℚ),(-763/1440:ℚ)⟩],![⟨(113/900:ℚ),(263/900:ℚ)⟩,⟨(979/600:ℚ),(179/100:ℚ)⟩,⟨(7/36:ℚ),(2629/7200:ℚ)⟩],![⟨(621/400:ℚ),(2053/1200:ℚ)⟩,⟨(7/36:ℚ),(2629/7200:ℚ)⟩,⟨(859/7200:ℚ),(2059/7200:ℚ)⟩],![⟨(194/225:ℚ),(3989/3600:ℚ)⟩,⟨(91/90:ℚ),(9073/7200:ℚ)⟩,⟨(6733/7200:ℚ),(8503/7200:ℚ)⟩]]
  powers := ![⟨![⟨(1250027613465,1409638230794),(2287257663399,2490804238854)⟩,⟨(4448091927446,4661282469507),(6430661958393,6596846556232)⟩,⟨(4448091927446,4661282469507),(6430661958393,6596846556232)⟩],![⟨(3554093505811,4007900327667),(4800288138110,5227473158556)⟩,⟨(6682990789754,7003296766404),(8028041519794,8235506452648)⟩,⟨(6682990789754,7003296766404),(8028041519794,8235506452648)⟩],⟨(10254790131665,10257084243147),(21818039099200,21969895592715)⟩⟩,⟨![⟨(2963047785608,3178822813190),(4466202619925,4679162320565)⟩,⟨(798297818573,923863207783),(1513223788338,1687701711756)⟩,⟨(2963047785608,3178822813190),(4466202619925,4679162320565)⟩],![⟨(5460049972457,5857661661043),(6696513715839,7015820222420)⟩,⟨(2843418932639,3290664304791),(3908518075749,4359178528448)⟩,⟨(5460049972457,5857661661043),(6696513715839,7015820222420)⟩],⟨(4995850838996,5026496622936),(11882026865775,11900257319760)⟩⟩,⟨![⟨(49241082,99782044),(25762241720,36358015757)⟩,⟨(14770875791,21526988173),(181377410358,228674551663)⟩,⟨(52043744149639,57584526911148),(74908118261579,84755259754990)⟩],![⟨(22882299271,46368649612),(515224956930,727132262163)⟩,⟨(390674592393,569366870814),(1360401235106,1715148219958)⟩,⟨(21592618689252,23891454243154),(25592545307906,28956845742521)⟩],⟨(174549974553499,179044593106126),(408481597594093,422179165676173)⟩⟩,⟨![⟨(4448091927446,4661282469507),(6430661958393,6596846556232)⟩,⟨(4448091927446,4661282469507),(6430661958393,6596846556232)⟩,⟨(798297818573,923863207783),(1513223788338,1687701711756)⟩],![⟨(6682990789754,7003296766404),(8028041519794,8235506452648)⟩,⟨(6682990789754,7003296766404),(8028041519794,8235506452648)⟩,⟨(2843418932639,3290664304791),(3908518075749,4359178528448)⟩],⟨(9471853415476,9476383536950),(19918148904320,20040542776139)⟩⟩,⟨![⟨(2590401108,4174791137),(74737521508,99180123889)⟩,⟨(62714491505470,70189659703063),(88756233937812,101474066158559)⟩,⟨(14770875791,21526988173),(181377410358,228674551663)⟩],![⟨(164321787065,264827380371),(875209883371,1161443715376)⟩,⟨(23556188583302,26363936322740),(27700831415314,31670068399414)⟩,⟨(390674592393,569366870814),(1360401235106,1715148219958)⟩],⟨(241164140715921,248086042392012),(558183531454214,578504746752918)⟩⟩,⟨![⟨(52043744149639,57584526911148),(74908118261579,84755259754990)⟩,⟨(14770875791,21526988173),(181377410358,228674551663)⟩,⟨(2114021773,3447287487),(68575490669,91456470750)⟩],![⟨(21592618689252,23891454243154),(25592545307906,28956845742521)⟩,⟨(390674592393,569366870814),(1360401235106,1715148219958)⟩,⟨(148521087806,242189978111),(838535055666,1118321663341)⟩],⟨(174561974793680,179057011789953),(408940557335543,422657735312345)⟩⟩,⟨![⟨(5543249966415,5735510039864),(14692840303821,15043708565666)⟩,⟨(10423073752746,10449597291992),(23799566913844,25099512679069)⟩,⟨(7657499018023,7776522674526),(18659448773193,19387148501809)⟩],![⟨(7456345773987,7714958969287),(11966928251584,12252701133371)⟩,⟨(10195253882048,10221197689305),(14987604537127,15806235948339)⟩,⟨(8756583911093,8892691096105),(13378870333639,13900632815979)⟩],⟨(44375197983161,44966985444239),(220231889720917,226370184756457)⟩⟩]
  eps := ![![(4207/50000:ℚ),(4207/50000:ℚ),(2987/50000:ℚ)],![(4541/50000:ℚ),(6649/100000:ℚ),(4541/50000:ℚ)],![(12467/25000:ℚ),(1953/20000:ℚ),(4659/50000:ℚ)],![(2987/50000:ℚ),(8519/100000:ℚ),(8519/100000:ℚ)],![(8923/100000:ℚ),(21027/50000:ℚ),(8911/100000:ℚ)],![(4659/50000:ℚ),(187/2000:ℚ),(5319/12500:ℚ)],![(13461/100000:ℚ),(1389/10000:ℚ),(13021/100000:ℚ)]]

private def seamIntegratedPath78Step5 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-217/360:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(979/1200:ℚ)⟩,⟨(-889/1440:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(979/1200:ℚ)⟩],![⟨(1/50:ℚ),(767/3600:ℚ)⟩,⟨(1429/7200:ℚ),(77/200:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-889/1440:ℚ),(-21/40:ℚ)⟩],![⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(1429/7200:ℚ),(77/200:ℚ)⟩],![⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(1429/7200:ℚ),(77/200:ℚ)⟩,⟨(43/400:ℚ),(29/100:ℚ)⟩],![⟨(167/200:ℚ),(89/80:ℚ)⟩,⟨(7303/7200:ℚ),(259/200:ℚ)⟩,⟨(369/400:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(1333600616734,1498268414321),(2418188765938,2624929538545)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(3670382465732,4123586962898),(4935079114160,5356999058254)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(10338080013680,10341136447780),(24241463203746,24433056061897)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4448091927446,4661282469507)⟩,⟨(769545012035,892477729600),(1466716879818,1638786049518)⟩,⟨(2705100071017,2917405931604),(4448091927446,4661282469507)⟩],![⟨(5218171433290,5627712059419),(6682990789754,7003296766404)⟩,⟨(2792000043667,3238014438454),(3848289646855,4299755102395)⟩,⟨(5218171433290,5627712059419),(6682990789754,7003296766404)⟩],⟨(4309839425229,4341924963358),(11724592198997,11741188676463)⟩⟩,⟨![⟨(1730211,4254638),(21252087505,30328311842)⟩,⟨(16026730526,23247379024),(223941046531,278918766347)⟩,⟨(49877700638822,55044173065593),(77260786129780,87583161042086)⟩],![⟨(4325530626,10636591795),(468183246804,668132365995)⟩,⟨(406860445285,590166469973),(1510818327085,1881725527713)⟩,⟨(21168479512279,23361170119829),(25964557405512,29433534481694)⟩],⟨(162160971970977,166227738355540),(432695485127648,447434036355973)⟩⟩,⟨![⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(769545012035,892477729600),(1466716879818,1638786049518)⟩],![⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(2792000043667,3238014438454),(3848289646855,4299755102395)⟩],⟨(9361305351116,9366751585045),(21809578337671,21961300213109)⟩⟩,⟨![⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(62474604649644,69904746562160),(94464298746530,108413689434378)⟩,⟨(16026730526,23247379024),(223941046531,278918766347)⟩],![⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(23514097124333,26310642689662),(28518385082275,32729649026199)⟩,⟨(406860445285,590166469973),(1510818327085,1881725527713)⟩],⟨(239571148683676,246432807734843),(626345909347227,649813926191315)⟩⟩,⟨![⟨(49877700638822,55044173065593),(77260786129780,87583161042086)⟩,⟨(16026730526,23247379024),(223941046531,278918766347)⟩,⟨(1396386647,2332285656),(72501005815,96381236156)⟩],![⟨(21168479512279,23361170119829),(25964557405512,29433534481694)⟩,⟨(406860445285,590166469973),(1510818327085,1881725527713)⟩,⟨(120833890634,201820283753),(862080925279,1146031345477)⟩],⟨(162168828923874,166235863956278),(433259284758403,448022226894577)⟩⟩,⟨![⟨(4878790533011,5085390214997),(14915062367139,15285303917477)⟩,⟨(10547098836498,10581612187852),(26364019947581,27979095993668)⟩,⟨(7253809932636,7389650620375),(19812061739148,20660525294255)⟩],![⟨(6997440615313,7293757703749),(12051054052479,12350201372536)⟩,⟨(10251688636828,10285235315150),(15720707769759,16683767978217)⟩,⟨(8523803359418,8683426967046),(13758376207741,14347587009900)⟩],⟨(41346425826651,41871496289651),(249169604487711,256395708307431)⟩⟩]
  eps := ![![(4511/50000:ℚ),(4511/50000:ℚ),(711/10000:ℚ)],![(9967/100000:ℚ),(1007/12500:ℚ),(9967/100000:ℚ)],![(27241/50000:ℚ),(1121/10000:ℚ),(5331/50000:ℚ)],![(711/10000:ℚ),(9237/100000:ℚ),(9237/100000:ℚ)],![(2033/20000:ℚ),(45049/100000:ℚ),(2527/25000:ℚ)],![(5331/50000:ℚ),(43/400:ℚ),(9133/20000:ℚ)],![(15123/100000:ℚ),(15741/100000:ℚ),(14539/100000:ℚ)]]

private def seamIntegratedPath78 : Fin 6 → TransverseBlockModel := ![seamIntegratedPath78Step0,seamIntegratedPath78Step1,seamIntegratedPath78Step2,seamIntegratedPath78Step3,seamIntegratedPath78Step4,seamIntegratedPath78Step5]

private theorem seamIntegratedPath78Step0_valid :
    seamIntegratedPath78Step0.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath78Step1_valid :
    seamIntegratedPath78Step1.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath78Step2_valid :
    seamIntegratedPath78Step2.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath78Step3_valid :
    seamIntegratedPath78Step3.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath78Step4_valid :
    seamIntegratedPath78Step4.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath78Step5_valid :
    seamIntegratedPath78Step5.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath78_valid : ∀ i,(seamIntegratedPath78 i).Valid seamIntegratedP seamIntegratedKRange := by
  intro i
  fin_cases i
  · exact seamIntegratedPath78Step0_valid
  · exact seamIntegratedPath78Step1_valid
  · exact seamIntegratedPath78Step2_valid
  · exact seamIntegratedPath78Step3_valid
  · exact seamIntegratedPath78Step4_valid
  · exact seamIntegratedPath78Step5_valid

def seamIntegratedSpatialBox78 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩]]

theorem seamIntegratedPath78_geometry :
    ∀ (i : Fin 6) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath78 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox78 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell78KRange : TransverseTaylorCell 6 where
  path := seamIntegratedPath78
  rounded := ![![222471956973,106589835866,76206910051,51549351598,66610009418,7481752770,27518759742],![106589835866,212856356348,36448460647,-11858188039,53567894810,24160769303,-23173206133],![76206910051,36448460647,219902942222,-974665680,106465667889,115064149173,227611447041],![51549351598,-11858188039,-974665680,319898500323,158791741185,212350492149,275453528998],![66610009418,53567894810,106465667889,158791741185,323246831719,48554828191,321540907488],![7481752770,24160769303,115064149173,212350492149,48554828191,332617573403,282021773159],![27518759742,-23173206133,227611447041,275453528998,321540907488,282021773159,558637222631]]

private theorem seamIntegratedCell78KRange_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*seamIntegratedCell78KRange.matrix seamIntegratedKRange 0 b-(seamIntegratedCell78KRange.rounded 0 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell78KRange_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*seamIntegratedCell78KRange.matrix seamIntegratedKRange 1 b-(seamIntegratedCell78KRange.rounded 1 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell78KRange_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*seamIntegratedCell78KRange.matrix seamIntegratedKRange 2 b-(seamIntegratedCell78KRange.rounded 2 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell78KRange_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*seamIntegratedCell78KRange.matrix seamIntegratedKRange 3 b-(seamIntegratedCell78KRange.rounded 3 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell78KRange_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*seamIntegratedCell78KRange.matrix seamIntegratedKRange 4 b-(seamIntegratedCell78KRange.rounded 4 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell78KRange_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*seamIntegratedCell78KRange.matrix seamIntegratedKRange 5 b-(seamIntegratedCell78KRange.rounded 5 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell78KRange_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*seamIntegratedCell78KRange.matrix seamIntegratedKRange 6 b-(seamIntegratedCell78KRange.rounded 6 b:ℚ)|≤1 := by
  decide +kernel

theorem seamIntegratedCell78KRange_valid : seamIntegratedCell78KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath78_valid ?_ ?_ ?_
  · decide +kernel
  · intro a
    fin_cases a
    · exact seamIntegratedCell78KRange_round0
    · exact seamIntegratedCell78KRange_round1
    · exact seamIntegratedCell78KRange_round2
    · exact seamIntegratedCell78KRange_round3
    · exact seamIntegratedCell78KRange_round4
    · exact seamIntegratedCell78KRange_round5
    · exact seamIntegratedCell78KRange_round6
  · decide +kernel


theorem seamIntegratedCell78K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox78 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell78KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell78KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath78 i).bounds r j).Contains _
    rw [seamIntegratedPath78_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((6:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((6:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell78K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox78 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell78KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell78KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath78 i).bounds r j).Contains _
    rw [seamIntegratedPath78_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((6:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((6:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed78_matches :
    ∀ a b,seamIntegratedSpatialBox78 a b=(transverseMeanContractBox (seedBox 78) seamIntegratedMean) a b := by
  decide +kernel

theorem seed78_growth : SeedGrowth 78 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox78 a b).Contains (Y a b) := by
    rw [seed78_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell78K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell78K1_growth hp hLeaf hM hBox

private def seamIntegratedPath79Step0 : TransverseBlockModel where
  bounds := ![![⟨(-623/960:ℚ),(-133/240:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(323/400:ℚ),(41/50:ℚ)⟩,⟨(-77/120:ℚ),(-1057/1920:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(761/4800:ℚ),(319/1200:ℚ)⟩,⟨(107/600:ℚ),(539/1920:ℚ)⟩,⟨(1311/800:ℚ),(133/80:ℚ)⟩],![⟨(323/400:ℚ),(41/50:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-77/120:ℚ),(-1057/1920:ℚ)⟩],![⟨(761/4800:ℚ),(319/1200:ℚ)⟩,⟨(1311/800:ℚ),(133/80:ℚ)⟩,⟨(107/600:ℚ),(539/1920:ℚ)⟩],![⟨(323/200:ℚ),(41/25:ℚ)⟩,⟨(107/600:ℚ),(539/1920:ℚ)⟩,⟨(107/600:ℚ),(539/1920:ℚ)⟩],![⟨(4637/4800:ℚ),(1303/1200:ℚ)⟩,⟨(599/600:ℚ),(427/384:ℚ)⟩,⟨(599/600:ℚ),(427/384:ℚ)⟩]]
  powers := ![⟨![⟨(954308493282,1093078865091),(1789051812127,1976118805414)⟩,⟨(4525443863065,4737619295756),(4792167616897,5000273028779)⟩,⟨(4525443863065,4737619295756),(4792167616897,5000273028779)⟩],![⟨(3107477483922,3559350027088),(4248046783561,4692231425812)⟩,⟨(6740556663616,7056587658575),(6935354796346,7236530586055)⟩,⟨(6740556663616,7056587658575),(6935354796346,7236530586055)⟩],⟨(10009008496278,10009088623665),(13670431454151,13708483320331)⟩⟩,⟨![⟨(4269994084729,4485227655020),(4539198056317,4751185057787)⟩,⟨(929564563258,1066354472404),(1710376523911,1894133332349)⟩,⟨(4525443863065,4737619295756),(4792167616897,5000273028779)⟩],![⟨(6548505722825,6878590083325),(6750740714333,7066009901526)⟩,⟨(3067128998099,3518471824157),(4154060034464,4600357562120)⟩,⟨(6740556663616,7056587658575),(6935354796346,7236530586055)⟩],⟨(9524062301079,9528155839173),(13022069780447,13052677061737)⟩⟩,⟨![⟨(6554971520,10012391499),(51279709860,69548119040)⟩,⟨(10469006238,15564027068),(63706595254,85325386035)⟩,⟨(63741553322187,71410251841679),(67275386643021,75619078867184)⟩],![⟨(260785818246,398337307912),(725649140639,984161824421)⟩,⟨(329185277872,489392064272),(808368389026,1082687664829)⟩,⟨(23735437064071,26591029712604),(24340690514744,27359494869693)⟩],⟨(248046785928949,255230078520818),(334580965809164,345187429287354)⟩⟩,⟨![⟨(4269994084729,4485227655020),(4539198056317,4751185057787)⟩,⟨(4525443863065,4737619295756),(4792167616897,5000273028779)⟩,⟨(929564563258,1066354472404),(1710376523911,1894133332349)⟩],![⟨(6548505722825,6878590083325),(6750740714333,7066009901526)⟩,⟨(6740556663616,7056587658575),(6935354796346,7236530586055)⟩,⟨(3067128998099,3518471824157),(4154060034464,4600357562120)⟩],⟨(9524062301079,9528155839173),(13022069780447,13052677061737)⟩⟩,⟨![⟨(6554971520,10012391499),(51279709860,69548119040)⟩,⟨(63741553322187,71410251841679),(67275386643021,75619078867184)⟩,⟨(10469006238,15564027068),(63706595254,85325386035)⟩],![⟨(260785818246,398337307912),(725649140639,984161824421)⟩,⟨(23735437064071,26591029712604),(24340690514744,27359494869693)⟩,⟨(329185277872,489392064272),(808368389026,1082687664829)⟩],⟨(248046785928949,255230078520818),(334580965809164,345187429287354)⟩⟩,⟨![⟨(60345789707233,67379325029665),(63924071732776,71627289205021)⟩,⟨(10469006238,15564027068),(63706595254,85325386035)⟩,⟨(10469006238,15564027068),(63706595254,85325386035)⟩],![⟨(23136726972263,25833402037657),(23767129585356,26631205088126)⟩,⟨(329185277872,489392064272),(808368389026,1082687664829)⟩,⟨(329185277872,489392064272),(808368389026,1082687664829)⟩],⟨(225622583089674,231960993078681),(304738579180608,314137985120070)⟩⟩,⟨![⟨(8715323596170,8784852408524),(13617954733720,13878336560636)⟩,⟨(9933831213316,9937643089961),(14888894066987,15256842734917)⟩,⟨(9933831213316,9937643089961),(14888894066987,15256842734917)⟩],![⟨(9338815594929,9413318480558),(11550094749502,11770938101587)⟩,⟨(9967026950298,9970851565035),(12041182497252,12338755778401)⟩,⟨(9967026950298,9970851565035),(12041182497252,12338755778401)⟩],⟨(61742825698300,62750226121437),(132432692061252,135509713066281)⟩⟩]
  eps := ![![(1107/20000:ℚ),(1107/20000:ℚ),(1/100:ℚ)],![(2719/50000:ℚ),(1/100:ℚ),(5363/100000:ℚ)],![(29059/100000:ℚ),(731/20000:ℚ),(877/25000:ℚ)],![(1/100:ℚ),(2719/50000:ℚ),(5363/100000:ℚ)],![(731/20000:ℚ),(29059/100000:ℚ),(877/25000:ℚ)],![(449/12500:ℚ),(449/12500:ℚ),(13659/50000:ℚ)],![(1619/25000:ℚ),(1619/25000:ℚ),(3109/50000:ℚ)]]

private def seamIntegratedPath79Step1 : TransverseBlockModel where
  bounds := ![![⟨(-21/32:ℚ),(-539/960:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(159/200:ℚ),(1311/1600:ℚ)⟩,⟨(-245/384:ℚ),(-35/64:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(111/800:ℚ),(619/2400:ℚ)⟩,⟨(1741/9600:ℚ),(473/1600:ℚ)⟩,⟨(131/80:ℚ),(337/200:ℚ)⟩],![⟨(159/200:ℚ),(1311/1600:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-245/384:ℚ),(-35/64:ℚ)⟩],![⟨(111/800:ℚ),(619/2400:ℚ)⟩,⟨(131/80:ℚ),(337/200:ℚ)⟩,⟨(1741/9600:ℚ),(473/1600:ℚ)⟩],![⟨(159/100:ℚ),(1311/800:ℚ)⟩,⟨(1741/9600:ℚ),(473/1600:ℚ)⟩,⟨(1741/9600:ℚ),(473/1600:ℚ)⟩],![⟨(747/800:ℚ),(5171/4800:ℚ)⟩,⟨(9607/9600:ℚ),(1821/1600:ℚ)⟩,⟨(9607/9600:ℚ),(1821/1600:ℚ)⟩]]
  powers := ![⟨![⟨(1005272443720,1147996979931),(1870405967060,2060677060524)⟩,⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩,⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩],![⟨(3188957370151,3641712704774),(4343074172949,4784882789061)⟩,⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩,⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩],⟨(10049823739618,10050267814391),(14882551898096,14935253989086)⟩⟩,⟨![⟨(4012926192316,4230354208410),(4525443863065,4737619295756)⟩,⟨(905304168418,1040112375813),(1672024907969,1854089630441)⟩,⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩],![⟨(6349315600358,6693333663082),(6740556663616,7056587658575)⟩,⟨(3027041529668,3477796156183),(4107456973420,4554712878736)⟩,⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩],⟨(9024508478834,9032674836688),(13421813276449,13456977048775)⟩⟩,⟨![⟨(3855558590,6072586634),(45466135413,62093734076)⟩,⟨(11192822110,16575943885),(78261795824,103580819527)⟩,⟨(63559417367394,71193707260021),(70753779618090,79775148762243)⟩],![⟨(200272502122,315433442477),(683485375567,933445492292)⟩,⟨(340317690562,503991476401),(895503923549,1185214692707)⟩,⟨(23703762668336,26550884357797),(24920103062662,28097508567389)⟩],⟨(246806568240622,253942627900178),(367112300062654,379062609435656)⟩⟩,⟨![⟨(4012926192316,4230354208410),(4525443863065,4737619295756)⟩,⟨(4511720898604,4724081959922),(5055548021194,5258806133450)⟩,⟨(905304168418,1040112375813),(1672024907969,1854089630441)⟩],![⟨(6349315600358,6693333663082),(6740556663616,7056587658575)⟩,⟨(6730380222847,7047170804382),(7122433792595,7408790967182)⟩,⟨(3027041529668,3477796156183),(4107456973420,4554712878736)⟩],⟨(9024508478834,9032674836688),(13421813276449,13456977048775)⟩⟩,⟨![⟨(3855558590,6072586634),(45466135413,62093734076)⟩,⟨(63559417367394,71193707260021),(70753779618090,79775148762243)⟩,⟨(11192822110,16575943885),(78261795824,103580819527)⟩],![⟨(200272502122,315433442477),(683485375567,933445492292)⟩,⟨(23703762668336,26550884357797),(24920103062662,28097508567389)⟩,⟨(340317690562,503991476401),(895503923549,1185214692707)⟩],⟨(246806568240622,253942627900178),(367112300062654,379062609435656)⟩⟩,⟨![⟨(56916635025662,63322864825299),(63741553322187,71410251841679)⟩,⟨(11192822110,16575943885),(78261795824,103580819527)⟩,⟨(11192822110,16575943885),(78261795824,103580819527)⟩],![⟨(22513601133523,25047610784898),(23735437064071,26591029712604)⟩,⟨(340317690562,503991476401),(895503923549,1185214692707)⟩,⟨(340317690562,503991476401),(895503923549,1185214692707)⟩],⟨(203881265915741,209420156844797),(303411680288752,312758025090819)⟩⟩,⟨![⟨(7612334206641,7733299063014),(13220560760618,13448892914696)⟩,⟨(10027371176619,10029052378438),(16244724925694,16735398312798)⟩,⟨(10027371176619,10029052378438),(16244724925694,16735398312798)⟩],![⟨(8730851818251,8869590634433),(11391561934186,11588305470399)⟩,⟨(10012763905630,10014442658375),(12541007728727,12919810002580)⟩,⟨(10012763905630,10014442658375),(12541007728727,12919810002580)⟩],⟨(58353871034000,59276219221635),(145774723045195,149289088419421)⟩⟩]
  eps := ![![(151/2500:ℚ),(151/2500:ℚ),(923/50000:ℚ)],![(6047/100000:ℚ),(1897/100000:ℚ),(2957/50000:ℚ)],![(2041/6250:ℚ),(233/5000:ℚ),(4491/100000:ℚ)],![(1897/100000:ℚ),(6047/100000:ℚ),(2957/50000:ℚ)],![(233/5000:ℚ),(2041/6250:ℚ),(4491/100000:ℚ)],![(4653/100000:ℚ),(4653/100000:ℚ),(29341/100000:ℚ)],![(977/12500:ℚ),(977/12500:ℚ),(3709/50000:ℚ)]]

private def seamIntegratedPath79Step2 : TransverseBlockModel where
  bounds := ![![⟨(-637/960:ℚ),(-91/160:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(313/400:ℚ),(131/160:ℚ)⟩,⟨(-203/320:ℚ),(-1043/1920:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(571/4800:ℚ),(1/4:ℚ)⟩,⟨(59/320:ℚ),(2981/9600:ℚ)⟩,⟨(1309/800:ℚ),(683/400:ℚ)⟩],![⟨(313/400:ℚ),(131/160:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-203/320:ℚ),(-1043/1920:ℚ)⟩],![⟨(571/4800:ℚ),(1/4:ℚ)⟩,⟨(1309/800:ℚ),(683/400:ℚ)⟩,⟨(59/320:ℚ),(2981/9600:ℚ)⟩],![⟨(313/200:ℚ),(131/80:ℚ)⟩,⟨(59/320:ℚ),(2981/9600:ℚ)⟩,⟨(59/320:ℚ),(2981/9600:ℚ)⟩],![⟨(4327/4800:ℚ),(171/160:ℚ)⟩,⟨(321/320:ℚ),(11177/9600:ℚ)⟩,⟨(321/320:ℚ),(11177/9600:ℚ)⟩]]
  powers := ![⟨![⟨(1058247400814,1204911879601),(1954498912832,2147858898244)⟩,⟨(4498029115788,4710573012352),(5329620090018,5527009201241)⟩,⟨(4498029115788,4710573012352),(5329620090018,5527009201241)⟩],![⟨(3271480915454,3724881550266),(4439141970103,4878309483033)⟩,⟨(6720211392142,7037759339975),(7311977040427,7582785207784)⟩,⟨(6720211392142,7037759339975),(7311977040427,7582785207784)⟩],⟨(10094317104284,10095159617783),(16184596120690,16254024451489)⟩⟩,⟨![⟨(3767625242579,3986266210210),(4511720898604,4724081959922)⟩,⟨(881520988988,1014346999711),(1634320834522,1814670267067)⟩,⟨(4498029115788,4710573012352),(5329620090018,5527009201241)⟩],![⟨(6153171297174,6510249095464),(6730380222847,7047170804382)⟩,⟨(2987215113318,3437323359887),(4061114160865,4509263397499)⟩,⟨(6720211392142,7037759339975),(7311977040427,7582785207784)⟩],⟨(8556593337707,8568355446188),(13847186413541,13887316347533)⟩⟩,⟨![⟨(2089640543,3409814600),(40160696352,55242717282)⟩,⟨(11953472660,17635290782),(95174621229,124549011838)⟩,⟨(63377663358021,70977654716080),(74362275590341,84099930164830)⟩],![⟨(147666453415,240957819250),(642571141659,883883476485)⟩,⟨(351633323914,518774425727),(987051177929,1291691495641)⟩,⟨(23672106401607,26510769024163),(25505347595451,28845243567101)⟩],⟨(245578061963188,252667391416208),(402333963880169,415769326074606)⟩⟩,⟨![⟨(3767625242579,3986266210210),(4511720898604,4724081959922)⟩,⟨(4498029115788,4710573012352),(5329620090018,5527009201241)⟩,⟨(881520988988,1014346999711),(1634320834522,1814670267067)⟩],![⟨(6153171297174,6510249095464),(6730380222847,7047170804382)⟩,⟨(6720211392142,7037759339975),(7311977040427,7582785207784)⟩,⟨(2987215113318,3437323359887),(4061114160865,4509263397499)⟩],⟨(8556593337707,8568355446188),(13847186413541,13887316347533)⟩⟩,⟨![⟨(2089640543,3409814600),(40160696352,55242717282)⟩,⟨(63377663358021,70977654716080),(74362275590341,84099930164830)⟩,⟨(11953472660,17635290782),(95174621229,124549011838)⟩],![⟨(147666453415,240957819250),(642571141659,883883476485)⟩,⟨(23672106401607,26510769024163),(25505347595451,28845243567101)⟩,⟨(351633323914,518774425727),(987051177929,1291691495641)⟩],⟨(245578061963188,252667391416208),(402333963880169,415769326074606)⟩⟩,⟨![⟨(53632591462580,59452083720130),(63559417367394,71193707260021)⟩,⟨(11953472660,17635290782),(95174621229,124549011838)⟩,⟨(11953472660,17635290782),(95174621229,124549011838)⟩],![⟨(21897780507131,24273835078497),(23703762668336,26550884357797)⟩,⟨(351633323914,518774425727),(987051177929,1291691495641)⟩,⟨(351633323914,518774425727),(987051177929,1291691495641)⟩],⟨(183941066796946,188765430162821),(302130613179189,311425780506257)⟩⟩,⟨![⟨(6617344095679,6777136248371),(12831737865807,13029477144050)⟩,⟨(10117691958487,10124955316447),(17688970884264,18318714375510)⟩,⟨(10117691958487,10124955316447),(17688970884264,18318714375510)⟩],![⟨(8143149395292,8339785893674),(11233969062776,11407086450110)⟩,⟨(10054751570240,10061969744123),(13049519819105,13514094622453)⟩,⟨(10054751570240,10061969744123),(13049519819105,13514094622453)⟩],⟨(55408949419736,56258842501497),(160885282073876,164908476138500)⟩⟩]
  eps := ![![(817/12500:ℚ),(817/12500:ℚ),(2751/100000:ℚ)],![(833/12500:ℚ),(1417/50000:ℚ),(6463/100000:ℚ)],![(36271/100000:ℚ),(5659/100000:ℚ),(273/5000:ℚ)],![(1417/50000:ℚ),(833/12500:ℚ),(6463/100000:ℚ)],![(5659/100000:ℚ),(36271/100000:ℚ),(273/5000:ℚ)],![(2863/50000:ℚ),(2863/50000:ℚ),(15609/50000:ℚ)],![(4581/50000:ℚ),(4581/50000:ℚ),(1717/20000:ℚ)]]

private def seamIntegratedPath79Step3 : TransverseBlockModel where
  bounds := ![![⟨(-161/240:ℚ),(-553/960:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(77/100:ℚ),(1309/1600:ℚ)⟩,⟨(-1211/1920:ℚ),(-259/480:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(119/1200:ℚ),(581/2400:ℚ)⟩,⟨(1799/9600:ℚ),(781/2400:ℚ)⟩,⟨(327/200:ℚ),(173/100:ℚ)⟩],![⟨(77/100:ℚ),(1309/1600:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-1211/1920:ℚ),(-259/480:ℚ)⟩],![⟨(119/1200:ℚ),(581/2400:ℚ)⟩,⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(1799/9600:ℚ),(781/2400:ℚ)⟩],![⟨(77/50:ℚ),(1309/800:ℚ)⟩,⟨(1799/9600:ℚ),(781/2400:ℚ)⟩,⟨(1799/9600:ℚ),(781/2400:ℚ)⟩],![⟨(1043/1200:ℚ),(5089/4800:ℚ)⟩,⟨(9653/9600:ℚ),(2857/2400:ℚ)⟩,⟨(9653/9600:ℚ),(2857/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1113285403776,1263869165388),(2041391229640,2237715544252)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩],![⟨(3355047850524,3808853967087),(4536249945114,4972509368809)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩],⟨(10142599323381,10143876194946),(17581961221707,17670389193809)⟩⟩,⟨![⟨(3533727743498,3752668652266),(4498029115788,4710573012352)⟩,⟨(858208746348,989052796302),(1597256997643,1775869012252)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩],![⟨(5960073778882,6329345002977),(6720211392142,7037759339975)⟩,⟨(2947649783976,3397053774806),(4015031626628,4464009398270)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩],⟨(8118418036978,8133344576109),(14299415301125,14344953784960)⟩⟩,⟨![⟨(1012827644,1723341843),(35332979781,48963036140)⟩,⟨(12752182593,18743458919),(114685991303,148473593759)⟩,⟨(63196290783980,70762093466442),(78103929939336,88597912719477)⟩],![⟨(102992148121,175242726646),(602907218384,835484810619)⟩,⟨(363132117402,533740155767),(1083005814979,1402069804533)⟩,⟨(23640468267347,26470683712162),(26096404804482,29602697290080)⟩],⟨(244359578701031,251402615227877),(440429481117442,455503208470772)⟩⟩,⟨![⟨(3533727743498,3752668652266),(4498029115788,4710573012352)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(858208746348,989052796302),(1597256997643,1775869012252)⟩],![⟨(5960073778882,6329345002977),(6720211392142,7037759339975)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(2947649783976,3397053774806),(4015031626628,4464009398270)⟩],⟨(8118418036978,8133344576109),(14299415301125,14344953784960)⟩⟩,⟨![⟨(1012827644,1723341843),(35332979781,48963036140)⟩,⟨(63196290783980,70762093466442),(78103929939336,88597912719477)⟩,⟨(12752182593,18743458919),(114685991303,148473593759)⟩],![⟨(102992148121,175242726646),(602907218384,835484810619)⟩,⟨(23640468267347,26470683712162),(26096404804482,29602697290080)⟩,⟨(363132117402,533740155767),(1083005814979,1402069804533)⟩],⟨(244359578701031,251402615227877),(440429481117442,455503208470772)⟩⟩,⟨![⟨(50489689877183,55761245910644),(63377663358021,70977654716080)⟩,⟨(12752182593,18743458919),(114685991303,148473593759)⟩,⟨(12752182593,18743458919),(114685991303,148473593759)⟩],![⟨(21289294095623,23512078727714),(23672106401607,26510769024163)⟩,⟨(363132117402,533740155767),(1083005814979,1402069804533)⟩,⟨(363132117402,533740155767),(1083005814979,1402069804533)⟩],⟨(165678001532526,169865370902279),(300898706284739,310144707407691)⟩⟩,⟨![⟨(5723084896076,5910666884606),(12451367476415,12619932433441)⟩,⟨(10208607920977,10221543262940),(19225216757474,20011609274101)⟩,⟨(10208607920977,10221543262940),(19225216757474,20011609274101)⟩],![⟨(7575722596012,7824027336360),(11077318007751,11227281265801)⟩,⟨(10096814513846,10109608202219),(13566669577114,14121603628865)⟩,⟨(10096814513846,10109608202219),(13566669577114,14121603628865)⟩],⟨(52885709876898,53674654179926),(177961443140210,182575321943618)⟩⟩]
  eps := ![![(439/6250:ℚ),(439/6250:ℚ),(729/20000:ℚ)],![(7291/100000:ℚ),(1887/50000:ℚ),(701/10000:ℚ)],![(39887/100000:ℚ),(133/2000:ℚ),(6413/100000:ℚ)],![(1887/50000:ℚ),(7291/100000:ℚ),(701/10000:ℚ)],![(133/2000:ℚ),(39887/100000:ℚ),(6413/100000:ℚ)],![(6811/100000:ℚ),(6811/100000:ℚ),(32963/100000:ℚ)],![(2103/20000:ℚ),(2103/20000:ℚ),(4861/50000:ℚ)]]

private def seamIntegratedPath79Step4 : TransverseBlockModel where
  bounds := ![![⟨(-217/320:ℚ),(-7/12:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(303/400:ℚ),(327/400:ℚ)⟩,⟨(-301/480:ℚ),(-343/640:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(127/1600:ℚ),(281/1200:ℚ)⟩,⟨(457/2400:ℚ),(1089/3200:ℚ)⟩,⟨(1307/800:ℚ),(701/400:ℚ)⟩],![⟨(303/400:ℚ),(327/400:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-301/480:ℚ),(-343/640:ℚ)⟩],![⟨(127/1600:ℚ),(281/1200:ℚ)⟩,⟨(1307/800:ℚ),(701/400:ℚ)⟩,⟨(457/2400:ℚ),(1089/3200:ℚ)⟩],![⟨(303/200:ℚ),(327/200:ℚ)⟩,⟨(457/2400:ℚ),(1089/3200:ℚ)⟩,⟨(457/2400:ℚ),(1089/3200:ℚ)⟩],![⟨(1339/1600:ℚ),(631/600:ℚ)⟩,⟨(2419/2400:ℚ),(3893/3200:ℚ)⟩,⟨(2419/2400:ℚ),(3893/3200:ℚ)⟩]]
  powers := ![⟨![⟨(1170439149777,1324914879182),(2131144153619,2330298648171)⟩,⟨(4470738906675,4683640130373),(5910980998712,6093335851473)⟩,⟨(4470738906675,4683640130373),(5910980998712,6093335851473)⟩],![⟨(3439657909553,3893627400041),(4634397870641,5067480336654)⟩,⟨(6699896561386,7018952584636),(7698453684824,7935952399248)⟩,⟨(6699896561386,7018952584636),(7698453684824,7935952399248)⟩],⟨(10194784672788,10196533334199),(19080293419472,19190205278568)⟩⟩,⟨![⟨(3310875849317,3529270039906),(4484368467504,4697092415132)⟩,⟨(835361203040,964224245646),(1560826132439,1737679662816)⟩,⟨(4470738906675,4683640130373),(5910980998712,6093335851473)⟩],![⟨(5770024026956,6150630182061),(6710050171616,7028353266383)⟩,⟨(2908345576807,3356987743340),(3969209400715,4418951162931)⟩,⟨(6699896561386,7018952584636),(7698453684824,7935952399248)⟩],⟨(7708187224517,7725888940783),(14779787026871,14831211530451)⟩⟩,⟨![⟨(417581526,747849176),(30953502202,43223410053)⟩,⟨(13590196437,19901856655),(137048424635,175607124031)⟩,⟨(63015299135478,70547022768253),(81981828391031,93273644425130)⟩],![⟨(66278672577,118698858382),(564494410816,788258893306)⟩,⟨(374814011498,548887925376),(1183363704897,1516304163651)⟩,⟨(23608848269019,26430628422252),(26693255696599,30369867192011)⟩],⟨(243149690629380,250146816257792),(481592304154072,498470636754646)⟩⟩,⟨![⟨(3310875849317,3529270039906),(4484368467504,4697092415132)⟩,⟨(4470738906675,4683640130373),(5910980998712,6093335851473)⟩,⟨(835361203040,964224245646),(1560826132439,1737679662816)⟩],![⟨(5770024026956,6150630182061),(6710050171616,7028353266383)⟩,⟨(6699896561386,7018952584636),(7698453684824,7935952399248)⟩,⟨(2908345576807,3356987743340),(3969209400715,4418951162931)⟩],⟨(7708187224517,7725888940783),(14779787026871,14831211530451)⟩⟩,⟨![⟨(417581526,747849176),(30953502202,43223410053)⟩,⟨(63015299135478,70547022768253),(81981828391031,93273644425130)⟩,⟨(13590196437,19901856655),(137048424635,175607124031)⟩],![⟨(66278672577,118698858382),(564494410816,788258893306)⟩,⟨(23608848269019,26430628422252),(26693255696599,30369867192011)⟩,⟨(374814011498,548887925376),(1183363704897,1516304163651)⟩],⟨(243149690629380,250146816257792),(481592304154072,498470636754646)⟩⟩,⟨![⟨(47484008400287,52244704689844),(63196290783980,70762093466442)⟩,⟨(13590196437,19901856655),(137048424635,175607124031)⟩,⟨(13590196437,19901856655),(137048424635,175607124031)⟩],![⟨(20688171486580,22762345604394),(23640468267347,26470683712162)⟩,⟨(374814011498,548887925376),(1183363704897,1516304163651)⟩,⟨(374814011498,548887925376),(1183363704897,1516304163651)⟩],⟨(148974826548244,152595797740535),(299719402354724,308918380374403)⟩⟩,⟨![⟨(4922538998988,5128344940692),(12079331728197,12220103191058)⟩,⟨(10300121553961,10318819461089),(20857108253625,21819008580710)⟩,⟨(10300121553961,10318819461089),(20857108253625,21819008580710)⟩],![⟨(7028586221820,7322443681663),(10921610660388,11048890144392)⟩,⟨(10138952691566,10157358027349),(14092409173566,14742331148782)⟩,⟨(10138952691566,10157358027349),(14092409173566,14742331148782)⟩],⟨(50738998285044,51476949909313),(197219392583471,202517475427832)⟩⟩]
  eps := ![![(469/6250:ℚ),(469/6250:ℚ),(4527/100000:ℚ)],![(7927/100000:ℚ),(2357/50000:ℚ),(1511/20000:ℚ)],![(21743/50000:ℚ),(7633/100000:ℚ),(7351/100000:ℚ)],![(2357/50000:ℚ),(7927/100000:ℚ),(1511/20000:ℚ)],![(7633/100000:ℚ),(21743/50000:ℚ),(7351/100000:ℚ)],![(7909/100000:ℚ),(7909/100000:ℚ),(34591/100000:ℚ)],![(19/160:ℚ),(19/160:ℚ),(10831/100000:ℚ)]]

private def seamIntegratedPath79Step5 : TransverseBlockModel where
  bounds := ![![⟨(-329/480:ℚ),(-189/320:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(149/200:ℚ),(1307/1600:ℚ)⟩,⟨(-399/640:ℚ),(-511/960:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(143/2400:ℚ),(181/800:ℚ)⟩,⟨(619/3200:ℚ),(341/960:ℚ)⟩,⟨(653/400:ℚ),(71/40:ℚ)⟩],![⟨(149/200:ℚ),(1307/1600:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-399/640:ℚ),(-511/960:ℚ)⟩],![⟨(143/2400:ℚ),(181/800:ℚ)⟩,⟨(653/400:ℚ),(71/40:ℚ)⟩,⟨(619/3200:ℚ),(341/960:ℚ)⟩],![⟨(149/100:ℚ),(1307/800:ℚ)⟩,⟨(619/3200:ℚ),(341/960:ℚ)⟩,⟨(619/3200:ℚ),(341/960:ℚ)⟩],![⟨(1931/2400:ℚ),(1669/1600:ℚ)⟩,⟨(3233/3200:ℚ),(1193/960:ℚ)⟩,⟨(3233/3200:ℚ),(1193/960:ℚ)⟩]]
  powers := ![⟨![⟨(1229761993783,1388095502068),(2223819576693,2425660282407)⟩,⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩,⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩],![⟨(3525310830141,3979199334052),(4733585521847,5163220305304)⟩,⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩,⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩],⟨(10250991118423,10253250603247),(20685496172207,20819601105100)⟩⟩,⟨![⟨(3098717362365,3315782406119),(4470738906675,4683640130373)⟩,⟨(812972162770,939855855704),(1525021015053,1700096042416)⟩,⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩],![⟨(5583023039260,5974113609510),(6699896561386,7018952584636)⟩,⟨(2869302527220,3317125610792),(3923647513307,4374088975405)⟩,⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩],⟨(7324204337620,7344330603190),(15289651810381,15347477378185)⟩⟩,⟨![⟨(133351124,255104422),(26993710117,37993316418)⟩,⟨(14468778540,21111909482),(162526027699,206210985285)⟩,⟨(62834687903012,70332441879213),(85999086918612,98131731619871)⟩],![⟨(37561860512,71856885991),(527333551353,742215515592)⟩,⟨(386678947649,564217008195),(1288120906496,1634351648481)⟩,⟨(23577246410093,26390603154892),(27295881584958,31146750762110)⟩],⟨(241947228657373,248898780224108),(526026213659644,544889183854106)⟩⟩,⟨![⟨(3098717362365,3315782406119),(4470738906675,4683640130373)⟩,⟨(4457140386261,4670216120204),(6218849971510,6391920377961)⟩,⟨(812972162770,939855855704),(1525021015053,1700096042416)⟩],![⟨(5583023039260,5974113609510),(6699896561386,7018952584636)⟩,⟨(6689750561568,7009557295766),(7895385799973,8115114147778)⟩,⟨(2869302527220,3317125610792),(3923647513307,4374088975405)⟩],⟨(7324204337620,7344330603190),(15289651810381,15347477378185)⟩⟩,⟨![⟨(133351124,255104422),(26993710117,37993316418)⟩,⟨(62834687903012,70332441879213),(85999086918612,98131731619871)⟩,⟨(14468778540,21111909482),(162526027699,206210985285)⟩],![⟨(37561860512,71856885991),(527333551353,742215515592)⟩,⟨(23577246410093,26390603154892),(27295881584958,31146750762110)⟩,⟨(386678947649,564217008195),(1288120906496,1634351648481)⟩],⟨(241947228657373,248898780224108),(526026213659644,544889183854106)⟩⟩,⟨![⟨(44611672625044,48896902475950),(63015299135478,70547022768253)⟩,⟨(14468778540,21111909482),(162526027699,206210985285)⟩,⟨(14468778540,21111909482),(162526027699,206210985285)⟩],![⟨(20094442874214,22024639645039),(23608848269019,26430628422252)⟩,⟨(386678947649,564217008195),(1288120906496,1634351648481)⟩,⟨(386678947649,564217008195),(1288120906496,1634351648481)⟩],⟨(133720773029278,136839497292819),(298596258327141,307750492421864)⟩⟩,⟨![⟨(4208939737036,4424776819166),(11715513466951,11829835048729)⟩,⟨(10392235351761,10416787161651),(22588351637328,23745945040942)⟩,⟨(10392235351761,10416787161651),(22588351637328,23745945040942)⟩],![⟨(6501755646266,6835169773121),(10766848931111,10871913314678)⟩,⟨(10181166058653,10205219214213),(14626692074936,15376271439315)⟩,⟨(10181166058653,10205219214213),(14626692074936,15376271439315)⟩],⟨(48928763061845,49624355721371),(218895687321075,224984566460975)⟩⟩]
  eps := ![![(319/4000:ℚ),(319/4000:ℚ),(5399/100000:ℚ)],![(8573/100000:ℚ),(1131/20000:ℚ),(4049/50000:ℚ)],![(47051/100000:ℚ),(269/3125:ℚ),(331/4000:ℚ)],![(1131/20000:ℚ),(8573/100000:ℚ),(4049/50000:ℚ)],![(269/3125:ℚ),(47051/100000:ℚ),(331/4000:ℚ)],![(9021/100000:ℚ),(9021/100000:ℚ),(2257/6250:ℚ)],![(13239/100000:ℚ),(13239/100000:ℚ),(11911/100000:ℚ)]]

private def seamIntegratedPath79Step6 : TransverseBlockModel where
  bounds := ![![⟨(-133/192:ℚ),(-287/480:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(293/400:ℚ),(653/800:ℚ)⟩,⟨(-119/192:ℚ),(-203/384:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(191/4800:ℚ),(131/600:ℚ)⟩,⟨(943/4800:ℚ),(3553/9600:ℚ)⟩,⟨(261/160:ℚ),(719/400:ℚ)⟩],![⟨(293/400:ℚ),(653/800:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-119/192:ℚ),(-203/384:ℚ)⟩],![⟨(191/4800:ℚ),(131/600:ℚ)⟩,⟨(261/160:ℚ),(719/400:ℚ)⟩,⟨(943/4800:ℚ),(3553/9600:ℚ)⟩],![⟨(293/200:ℚ),(653/400:ℚ)⟩,⟨(943/4800:ℚ),(3553/9600:ℚ)⟩,⟨(943/4800:ℚ),(3553/9600:ℚ)⟩],![⟨(3707/4800:ℚ),(2483/2400:ℚ)⟩,⟨(4861/4800:ℚ),(12181/9600:ℚ)⟩,⟨(4861/4800:ℚ),(12181/9600:ℚ)⟩]]
  powers := ![⟨![⟨(1291307948384,1453457952953),(2319480046438,2523852941009)⟩,⟨(4443572859256,4656820346779),(6538570872760,6701096741041)⟩,⟨(4443572859256,4656820346779),(6538570872760,6701096741041)⟩],![⟨(3612006353214,4065567293037),(4833812676348,5259727221286)⟩,⟨(6679612172279,7000167400804),(8094779603426,8295987345789)⟩,⟨(6679612172279,7000167400804),(8094779603426,8295987345789)⟩],⟨(10311340468616,10314151506689),(22403738456483,22564985346178)⟩⟩,⟨![⟨(2896905734905,3111921326017),(4457140386261,4670216120204)⟩,⟨(791035470417,915942162386),(1489834462670,1663112001580)⟩,⟨(4443572859256,4656820346779),(6538570872760,6701096741041)⟩],![⟨(5399071830597,5799804449237),(6689750561568,7009557295766)⟩,⟨(2830520670872,3277467725415),(3878345994768,4329423121687)⟩,⟨(6679612172279,7000167400804),(8094779603426,8295987345789)⟩],⟨(6964867048093,6987102650122),(15830425188546,15895207065814)⟩⟩,⟨![⟨(26740693,56133290),(23425980646,33242996953)⟩,⟨(15389213057,22375059952),(191394484475,240555285773)⟩,⟨(62654456577373,70118350057577),(90158851644938,103176838965845)⟩],![⟨(16888396518,35451631573),(491425501617,697364891474)⟩,⟨(398726868240,579726692132),(1397273650870,1756171622742)⟩,⟨(23545662694040,26350607910542),(27904264080249,31933345522265)⟩],⟨(240751280854057,247657559946803),(573945728948529,594988069505009)⟩⟩,⟨![⟨(2896905734905,3111921326017),(4457140386261,4670216120204)⟩,⟨(4443572859256,4656820346779),(6538570872760,6701096741041)⟩,⟨(791035470417,915942162386),(1489834462670,1663112001580)⟩],![⟨(5399071830597,5799804449237),(6689750561568,7009557295766)⟩,⟨(6679612172279,7000167400804),(8094779603426,8295987345789)⟩,⟨(2830520670872,3277467725415),(3878345994768,4329423121687)⟩],⟨(6964867048093,6987102650122),(15830425188546,15895207065814)⟩⟩,⟨![⟨(26740693,56133290),(23425980646,33242996953)⟩,⟨(62654456577373,70118350057577),(90158851644938,103176838965845)⟩,⟨(15389213057,22375059952),(191394484475,240555285773)⟩],![⟨(16888396518,35451631573),(491425501617,697364891474)⟩,⟨(23545662694040,26350607910542),(27904264080249,31933345522265)⟩,⟨(398726868240,579726692132),(1397273650870,1756171622742)⟩],⟨(240751280854057,247657559946803),(573945728948529,594988069505009)⟩⟩,⟨![⟨(41868855801562,45712370841585),(62834687903012,70332441879213)⟩,⟨(15389213057,22375059952),(191394484475,240555285773)⟩,⟨(15389213057,22375059952),(191394484475,240555285773)⟩],![⟨(19508139082137,21298964852980),(23577246410093,26390603154892)⟩,⟨(398726868240,579726692132),(1397273650870,1756171622742)⟩,⟨(398726868240,579726692132),(1397273650870,1756171622742)⟩],⟨(119811287449512,122485938555965),(297532945643162,306644855367352)⟩⟩,⟨![⟨(3575771574477,3794722806634),(11359796249962,11448974862117)⟩,⟨(10484951813153,10515449622963),(24422713401419,25797558527309)⟩,⟨(10484951813153,10515449622963),(24422713401419,25797558527309)⟩],![⟨(5995246860590,6362347124090),(10613034749836,10696351007357)⟩,⟨(10223454570491,10253191757523),(15169472981518,16023418882131)⟩,⟨(10223454570491,10253191757523),(15169472981518,16023418882131)⟩],⟨(47419463647602,48080204056418),(243248562341731,250249437715105)⟩⟩]
  eps := ![![(8439/100000:ℚ),(8439/100000:ℚ),(313/5000:ℚ)],![(2307/25000:ℚ),(1649/25000:ℚ),(8639/100000:ℚ)],![(10113/20000:ℚ),(1197/12500:ℚ),(1837/20000:ℚ)],![(1649/25000:ℚ),(2307/25000:ℚ),(8639/100000:ℚ)],![(1197/12500:ℚ),(10113/20000:ℚ),(1837/20000:ℚ)],![(2029/20000:ℚ),(2029/20000:ℚ),(37537/100000:ℚ)],![(14609/100000:ℚ),(14609/100000:ℚ),(3241/25000:ℚ)]]

private def seamIntegratedPath79Step7 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-581/960:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(261/320:ℚ)⟩,⟨(-1183/1920:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(1/50:ℚ),(101/480:ℚ)⟩,⟨(383/1920:ℚ),(77/200:ℚ)⟩,⟨(163/100:ℚ),(91/50:ℚ)⟩],![⟨(18/25:ℚ),(261/320:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-1183/1920:ℚ),(-21/40:ℚ)⟩],![⟨(1/50:ℚ),(101/480:ℚ)⟩,⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(383/1920:ℚ),(77/200:ℚ)⟩],![⟨(36/25:ℚ),(261/160:ℚ)⟩,⟨(383/1920:ℚ),(77/200:ℚ)⟩,⟨(383/1920:ℚ),(77/200:ℚ)⟩],![⟨(37/50:ℚ),(197/192:ℚ)⟩,⟨(1949/1920:ℚ),(259/200:ℚ)⟩,⟨(1949/1920:ℚ),(259/200:ℚ)⟩]]
  powers := ![⟨![⟨(1355131683637,1521049587204),(2418188765938,2624929538545)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(3699744222941,4152728838836),(4935079114160,5356999058254)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(10375958531721,10379363648974),(24241463203746,24433056061897)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4443572859256,4656820346779)⟩,⟨(769545012035,892477729600),(1455259333524,1626721417748)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(5218171433290,5627712059419),(6679612172279,7000167400804)⟩,⟨(2792000043667,3238014438454),(3833304875641,4284953889871)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(6628662849763,6652724998237),(16403590232831,16475926629800)⟩⟩,⟨![⟨(1730211,4254638),(20223622167,28943464306)⟩,⟨(16352803950,23692767615),(223941046531,278918766347)⟩,⟨(62474604649644,69904746562160),(94464298746530,108413689434378)⟩],![⟨(4325530626,10636591795),(456771154562,653717691979)⟩,⟨(410957716568,595416278860),(1510818327085,1881725527713)⟩,⟨(23514097124333,26310642689662),(28518385082275,32729649026199)⟩],⟨(239561191252446,246422474047340),(625576529055237,649008626499712)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4443572859256,4656820346779)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(769545012035,892477729600),(1455259333524,1626721417748)⟩],![⟨(5218171433290,5627712059419),(6679612172279,7000167400804)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(2792000043667,3238014438454),(3833304875641,4284953889871)⟩],⟨(6628662849763,6652724998237),(16403590232831,16475926629800)⟩⟩,⟨![⟨(1730211,4254638),(20223622167,28943464306)⟩,⟨(62474604649644,69904746562160),(94464298746530,108413689434378)⟩,⟨(16352803950,23692767615),(223941046531,278918766347)⟩],![⟨(4325530626,10636591795),(456771154562,653717691979)⟩,⟨(23514097124333,26310642689662),(28518385082275,32729649026199)⟩,⟨(410957716568,595416278860),(1510818327085,1881725527713)⟩],⟨(239561191252446,246422474047340),(625576529055237,649008626499712)⟩⟩,⟨![⟨(39251779035587,42685730543451),(62654456577373,70118350057577)⟩,⟨(16352803950,23692767615),(223941046531,278918766347)⟩,⟨(16352803950,23692767615),(223941046531,278918766347)⟩],![⟨(18929291587377,20585325300662),(23545662694040,26350607910542)⟩,⟨(410957716568,595416278860),(1510818327085,1881725527713)⟩,⟨(410957716568,595416278860),(1510818327085,1881725527713)⟩],⟨(107147778445255,109430994599535),(296533251017919,305605400677905)⟩⟩,⟨![⟨(3016770305034,3233098596079),(11012064347454,11077370710924)⟩,⟨(10578273441361,10614810110942),(26364019947581,27979095993668)⟩,⟨(10578273441361,10614810110942),(26364019947581,27979095993668)⟩],![⟨(5509076524899,5904124536300),(10460170066338,10522203455062)⟩,⟨(10265818182597,10301275652004),(15720707769759,16683767978217)⟩,⟨(10265818182597,10301275652004),(15720707769759,16683767978217)⟩],⟨(46179529213378,46811963788105),(270559289200067,278609635241077)⟩⟩]
  eps := ![![(1779/20000:ℚ),(1779/20000:ℚ),(711/10000:ℚ)],![(4947/50000:ℚ),(7539/100000:ℚ),(9177/100000:ℚ)],![(5401/10000:ℚ),(2107/20000:ℚ),(10081/100000:ℚ)],![(7539/100000:ℚ),(4947/50000:ℚ),(9177/100000:ℚ)],![(2107/20000:ℚ),(5401/10000:ℚ),(10081/100000:ℚ)],![(5641/50000:ℚ),(5641/50000:ℚ),(311/800:ℚ)],![(3197/20000:ℚ),(3197/20000:ℚ),(13991/100000:ℚ)]]

private def seamIntegratedPath79 : Fin 8 → TransverseBlockModel := ![seamIntegratedPath79Step0,seamIntegratedPath79Step1,seamIntegratedPath79Step2,seamIntegratedPath79Step3,seamIntegratedPath79Step4,seamIntegratedPath79Step5,seamIntegratedPath79Step6,seamIntegratedPath79Step7]

private theorem seamIntegratedPath79Step0_valid :
    seamIntegratedPath79Step0.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath79Step1_valid :
    seamIntegratedPath79Step1.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath79Step2_valid :
    seamIntegratedPath79Step2.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath79Step3_valid :
    seamIntegratedPath79Step3.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath79Step4_valid :
    seamIntegratedPath79Step4.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath79Step5_valid :
    seamIntegratedPath79Step5.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath79Step6_valid :
    seamIntegratedPath79Step6.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath79Step7_valid :
    seamIntegratedPath79Step7.Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

private theorem seamIntegratedPath79_valid : ∀ i,(seamIntegratedPath79 i).Valid seamIntegratedP seamIntegratedKRange := by
  intro i
  fin_cases i
  · exact seamIntegratedPath79Step0_valid
  · exact seamIntegratedPath79Step1_valid
  · exact seamIntegratedPath79Step2_valid
  · exact seamIntegratedPath79Step3_valid
  · exact seamIntegratedPath79Step4_valid
  · exact seamIntegratedPath79Step5_valid
  · exact seamIntegratedPath79Step6_valid
  · exact seamIntegratedPath79Step7_valid

def seamIntegratedSpatialBox79 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩]]

theorem seamIntegratedPath79_geometry :
    ∀ (i : Fin 8) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath79 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox79 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell79KRange : TransverseTaylorCell 8 where
  path := seamIntegratedPath79
  rounded := ![![403411809677,190725660892,145753419931,94967172204,120147614882,31067539417,55668091719],![190725660892,381451321784,81853787144,-19718708309,95547062581,62135078835,-33411983746],![145753419931,81853787144,393177689117,-13558323251,180933416400,195852705001,394737003117],![94967172204,-19718708309,-13558323251,576828732280,275861488034,379503748165,483459974647],![120147614882,95547062581,180933416400,275861488034,572388382484,76977189918,554994525968],![31067539417,62135078835,195852705001,379503748165,76977189918,575356453167,498379263249],![55668091719,-33411983746,394737003117,483459974647,554994525968,498379263249,993790455815]]

private theorem seamIntegratedCell79KRange_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*seamIntegratedCell79KRange.matrix seamIntegratedKRange 0 b-(seamIntegratedCell79KRange.rounded 0 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell79KRange_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*seamIntegratedCell79KRange.matrix seamIntegratedKRange 1 b-(seamIntegratedCell79KRange.rounded 1 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell79KRange_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*seamIntegratedCell79KRange.matrix seamIntegratedKRange 2 b-(seamIntegratedCell79KRange.rounded 2 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell79KRange_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*seamIntegratedCell79KRange.matrix seamIntegratedKRange 3 b-(seamIntegratedCell79KRange.rounded 3 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell79KRange_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*seamIntegratedCell79KRange.matrix seamIntegratedKRange 4 b-(seamIntegratedCell79KRange.rounded 4 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell79KRange_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*seamIntegratedCell79KRange.matrix seamIntegratedKRange 5 b-(seamIntegratedCell79KRange.rounded 5 b:ℚ)|≤1 := by
  decide +kernel

private theorem seamIntegratedCell79KRange_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*seamIntegratedCell79KRange.matrix seamIntegratedKRange 6 b-(seamIntegratedCell79KRange.rounded 6 b:ℚ)|≤1 := by
  decide +kernel

theorem seamIntegratedCell79KRange_valid : seamIntegratedCell79KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath79_valid ?_ ?_ ?_
  · decide +kernel
  · intro a
    fin_cases a
    · exact seamIntegratedCell79KRange_round0
    · exact seamIntegratedCell79KRange_round1
    · exact seamIntegratedCell79KRange_round2
    · exact seamIntegratedCell79KRange_round3
    · exact seamIntegratedCell79KRange_round4
    · exact seamIntegratedCell79KRange_round5
    · exact seamIntegratedCell79KRange_round6
  · decide +kernel


theorem seamIntegratedCell79K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox79 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell79KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell79KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath79 i).bounds r j).Contains _
    rw [seamIntegratedPath79_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((8:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((8:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell79K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox79 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell79KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell79KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath79 i).bounds r j).Contains _
    rw [seamIntegratedPath79_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((8:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((8:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed79_matches :
    ∀ a b,seamIntegratedSpatialBox79 a b=(transverseMeanContractBox (seedBox 79) seamIntegratedMean) a b := by
  decide +kernel

theorem seed79_growth : SeedGrowth 79 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox79 a b).Contains (Y a b) := by
    rw [seed79_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell79K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell79K1_growth hp hLeaf hM hBox


end HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

private theorem seamPublicOrbit (Y : Triple) : orbitAverage Y=(fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  funext i j
  exact orbitAverage_apply Y i j

private theorem seamPublicSeed_iff (code : Fin 512) (Y : Triple) :
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(7/10:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if (code.val:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) ↔
    (∀ i j,(seamTransverseGridCell ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) code i j).Contains (Y i j)) := by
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

theorem solution (r : Fin 2) (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((15/4:ℚ):ℝ)≤p → p≤((199/50:ℚ):ℝ) →
    (∀ i j, if i=j then -((7/10:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) →
    (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(7/10:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((112343 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    (tripleDeficit p ((17111/12500:ℚ):ℝ) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)≤tripleDeficit p ((17111/12500:ℚ):ℝ) Y) ∧
    (tripleDeficit p ((147/100:ℚ):ℝ) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)≤tripleDeficit p ((147/100:ℚ):ℝ) Y) := by
  intro hlo hhi hBox hM hSeed
  have hp : seamIntegratedP.Contains p := ⟨hlo,hhi⟩
  have hmean : seamIntegratedMean.Contains (averageOffDiagonal Y) :=
    ⟨le_of_eq hM.symm,le_of_eq hM⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 78 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 78) Y).mp hSeed
    exact ⟨seed78_growth hp hs hmean hBox 0,seed78_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 79 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 79) Y).mp hSeed
    exact ⟨seed79_growth hp hs hmean hBox 0,seed79_growth hp hs hmean hBox 1⟩

#print axioms solution
