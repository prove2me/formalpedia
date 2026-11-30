-- Prove2me | solution 1 for Hlawka320.strongSlice2g65
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:29:12.669136+00:00
-- url     : https://prove2.me/submissions/6d176b3e-f691-4a2c-b3c5-d6500c6e3a69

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


private def path100_0 : TransverseBlockModel where
  bounds := ![![⟨(-1163/1920:ℚ),(-233/400:ℚ)⟩,⟨(979/1200:ℚ),(41/50:ℚ)⟩,⟨(787/960:ℚ),(659/800:ℚ)⟩],![⟨(787/960:ℚ),(659/800:ℚ)⟩,⟨(-1163/1920:ℚ),(-233/400:ℚ)⟩,⟨(979/1200:ℚ),(41/50:ℚ)⟩],![⟨(137/640:ℚ),(193/800:ℚ)⟩,⟨(2017/9600:ℚ),(1139/4800:ℚ)⟩,⟨(2617/1600:ℚ),(7889/4800:ℚ)⟩],![⟨(787/960:ℚ),(659/800:ℚ)⟩,⟨(787/960:ℚ),(659/800:ℚ)⟩,⟨(-1163/1920:ℚ),(-233/400:ℚ)⟩],![⟨(137/640:ℚ),(193/800:ℚ)⟩,⟨(2617/1600:ℚ),(7889/4800:ℚ)⟩,⟨(137/640:ℚ),(193/800:ℚ)⟩],![⟨(787/480:ℚ),(659/400:ℚ)⟩,⟨(137/640:ℚ),(193/800:ℚ)⟩,⟨(2017/9600:ℚ),(1139/4800:ℚ)⟩],![⟨(397/384:ℚ),(213/200:ℚ)⟩,⟨(9887/9600:ℚ),(5093/4800:ℚ)⟩,⟨(9887/9600:ℚ),(5093/4800:ℚ)⟩]]
  powers := ![⟨![⟨(1680647245341,1773972875343),(1912136994170,2010440179728)⟩,⟨(5108398526959,5213442961290),(5195001925547,5299126995064)⟩,⟨(5190647632355,5294819965640),(5273815242447,5377066014036)⟩],![⟨(4953186819701,5228235186774),(5211491476820,5479414860570)⟩,⟨(7675061770961,7832884720350),(7726058782790,7880914626804)⟩,⟨(7723507082174,7878511969979),(7772022619379,7924183302936)⟩],⟨(13563667170131,13586887561621),(14941597105935,14975305145566)⟩⟩,⟨![⟨(5190647632355,5294819965640),(5273815242447,5377066014036)⟩,⟨(1680647245341,1773972875343),(1912136994170,2010440179728)⟩,⟨(5108398526959,5213442961290),(5195001925547,5299126995064)⟩],![⟨(7723507082174,7878511969979),(7772022619379,7924183302936)⟩,⟨(4953186819701,5228235186774),(5211491476820,5479414860570)⟩,⟨(7675061770961,7832884720350),(7726058782790,7880914626804)⟩],⟨(13563667170131,13586887561621),(14941597105935,14975305145566)⟩⟩,⟨![⟨(61770904042,72065913846),(91652045628,105656307904)⟩,⟨(58081041446,67887673944),(86782509819,100208360666)⟩,⟨(48282301974400,50717325303782),(49034110316388,51531925666270)⟩],![⟨(1348039975289,1572710230210),(1574735139282,1815351742533)⟩,⟨(1315724812035,1537876987235),(1541229214863,1779667969395)⟩,⟨(18047642848793,18957840365899),(18152517429324,19077213245798)⟩],⟨(143122911273888,145276250603659),(160158794642734,162671074717077)⟩⟩,⟨![⟨(5190647632355,5294819965640),(5273815242447,5377066014036)⟩,⟨(5190647632355,5294819965640),(5273815242447,5377066014036)⟩,⟨(1680647245341,1773972875343),(1912136994170,2010440179728)⟩],![⟨(7723507082174,7878511969979),(7772022619379,7924183302936)⟩,⟨(7723507082174,7878511969979),(7772022619379,7924183302936)⟩,⟨(4953186819701,5228235186774),(5211491476820,5479414860570)⟩],⟨(13721184891729,13745565548136),(15096823276391,15131759092477)⟩⟩,⟨![⟨(61770904042,72065913846),(91652045628,105656307904)⟩,⟨(48282301974400,50717325303782),(49034110316388,51531925666270)⟩,⟨(61770904042,72065913846),(91652045628,105656307904)⟩],![⟨(1348039975289,1572710230210),(1574735139282,1815351742533)⟩,⟨(18047642848793,18957840365899),(18152517429324,19077213245798)⟩,⟨(1348039975289,1572710230210),(1574735139282,1815351742533)⟩],⟨(143141323649649,145295044886261),(160187254669817,162700143401389)⟩⟩,⟨![⟨(48657207876278,51123494673743),(49413015080249,51942625382033)⟩,⟨(61770904042,72065913846),(91652045628,105656307904)⟩,⟨(58081041446,67887673944),(86782509819,100208360666)⟩],![⟨(18100067479473,19017505191301),(18204992649551,19136964456483)⟩,⟨(1348039975289,1572710230210),(1574735139282,1815351742533)⟩,⟨(1315724812035,1537876987235),(1541229214863,1779667969395)⟩],⟨(144998615706400,147190930035934),(162310057995613,164868427175681)⟩⟩,⟨![⟨(11124223444920,11161321854943),(12232599158628,12309876777891)⟩,⟨(10988503822039,11020921111311),(12087703654068,12159537265095)⟩,⟨(10988503822039,11020921111311),(12087703654068,12159537265095)⟩],![⟨(10407613095027,10442321665910),(10784984600610,10853117130985)⟩,⟨(10359814075846,10390376661540),(10736900452669,10800706643888)⟩,⟨(10359814075846,10390376661540),(10736900452669,10800706643888)⟩],⟨(75376678589527,76235940643705),(89423943592060,90530113600342)⟩⟩]
  eps := ![![(143/10000:ℚ),(177/12500:ℚ),(1/100:ℚ)],![(177/12500:ℚ),(1/100:ℚ),(143/10000:ℚ)],![(7377/100000:ℚ),(1/100:ℚ),(1/100:ℚ)],![(1/100:ℚ),(177/12500:ℚ),(177/12500:ℚ)],![(1/100:ℚ),(7313/100000:ℚ),(1/100:ℚ)],![(1/100:ℚ),(1/100:ℚ),(7377/100000:ℚ)],![(1717/100000:ℚ),(1717/100000:ℚ),(43/2500:ℚ)]]

private def path100_1 : TransverseBlockModel where
  bounds := ![![⟨(-2911/4800:ℚ),(-29/50:ℚ)⟩,⟨(487/600:ℚ),(787/960:ℚ)⟩,⟨(1967/2400:ℚ),(331/400:ℚ)⟩],![⟨(1967/2400:ℚ),(331/400:ℚ)⟩,⟨(-2911/4800:ℚ),(-29/50:ℚ)⟩,⟨(487/600:ℚ),(787/960:ℚ)⟩],![⟨(341/1600:ℚ),(99/400:ℚ)⟩,⟨(197/960:ℚ),(23/96:ℚ)⟩,⟨(261/160:ℚ),(3953/2400:ℚ)⟩],![⟨(1967/2400:ℚ),(331/400:ℚ)⟩,⟨(1967/2400:ℚ),(331/400:ℚ)⟩,⟨(-2911/4800:ℚ),(-29/50:ℚ)⟩],![⟨(341/1600:ℚ),(99/400:ℚ)⟩,⟨(261/160:ℚ),(3953/2400:ℚ)⟩,⟨(341/1600:ℚ),(99/400:ℚ)⟩],![⟨(1967/1200:ℚ),(331/200:ℚ)⟩,⟨(341/1600:ℚ),(99/400:ℚ)⟩,⟨(197/960:ℚ),(23/96:ℚ)⟩],![⟨(4957/4800:ℚ),(43/40:ℚ)⟩,⟨(4919/4800:ℚ),(2561/2400:ℚ)⟩,⟨(4919/4800:ℚ),(2561/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1656961351905,1749724123128),(1919743450532,2018194869470)⟩,⟨(5022806478514,5128716280594),(5190647632355,5294819965640)⟩,⟨(5186295883495,5290515343541),(5353458101882,5455789527480)⟩],![⟨(4925568822552,5201320223327),(5219648507494,5487331046935)⟩,⟨(7624142835974,7784903849211),(7723507082174,7878511969979)⟩,⟨(7720955576089,7876109435268),(7818049272107,7967491391980)⟩],⟨(13347272144420,13368915470283),(15105270891624,15140273784796)⟩⟩,⟨![⟨(5186295883495,5290515343541),(5353458101882,5455789527480)⟩,⟨(1656961351905,1749724123128),(1919743450532,2018194869470)⟩,⟨(5022806478514,5128716280594),(5190647632355,5294819965640)⟩],![⟨(7720955576089,7876109435268),(7818049272107,7967491391980)⟩,⟨(4925568822552,5201320223327),(5219648507494,5487331046935)⟩,⟨(7624142835974,7784903849211),(7723507082174,7878511969979)⟩],⟨(13347272144420,13368915470283),(15105270891624,15140273784796)⟩⟩,⟨![⟨(60882644458,71060796046),(99723651144,114667580904)⟩,⟨(53733295540,62954093973),(89579119603,103338256401)⟩,⟨(47870248171838,50271023969251),(49373035903877,51899286784325)⟩],![⟨(1340370050282,1564448515867),(1627975123288,1871932756293)⟩,⟨(1276008275690,1494975212035),(1560607119617,1800312610546)⟩,⟨(17989729352167,18891945414966),(18199467753587,19130672825234)⟩],⟨(141046870423329,143157236242328),(162146234210701,164701087819921)⟩⟩,⟨![⟨(5186295883495,5290515343541),(5353458101882,5455789527480)⟩,⟨(5186295883495,5290515343541),(5353458101882,5455789527480)⟩,⟨(1656961351905,1749724123128),(1919743450532,2018194869470)⟩],![⟨(7720955576089,7876109435268),(7818049272107,7967491391980)⟩,⟨(7720955576089,7876109435268),(7818049272107,7967491391980)⟩,⟨(4925568822552,5201320223327),(5219648507494,5487331046935)⟩],⟨(13659066564474,13682988434172),(15428002361454,15465587732569)⟩⟩,⟨![⟨(60882644458,71060796046),(99723651144,114667580904)⟩,⟨(47870248171838,50271023969251),(49373035903877,51899286784325)⟩,⟨(60882644458,71060796046),(99723651144,114667580904)⟩],![⟨(1340370050282,1564448515867),(1627975123288,1871932756293)⟩,⟨(17989729352167,18891945414966),(18199467753587,19130672825234)⟩,⟨(1340370050282,1564448515867),(1627975123288,1871932756293)⟩],⟨(141082334748591,143193433207880),(162205718909695,164761848919101)⟩⟩,⟨![⟨(48617650177677,51080633623365),(50136451643393,52727040273686)⟩,⟨(60882644458,71060796046),(99723651144,114667580904)⟩,⟨(53733295540,62954093973),(89579119603,103338256401)⟩],![⟨(18094547904132,19011222646377),(18304488510835,19250295369224)⟩,⟨(1340370050282,1564448515867),(1627975123288,1871932756293)⟩,⟨(1276008275690,1494975212035),(1560607119617,1800312610546)⟩],⟨(144773983582201,146961622950587),(166515722411742,169164664749988)⟩⟩,⟨![⟨(11084818357405,11120552098163),(12603962013539,12695445107836)⟩,⟨(10815183005049,10841701131638),(12309337448831,12389520861978)⟩,⟨(10815183005049,10841701131638),(12309337448831,12389520861978)⟩],![⟨(10393772766332,10427278807617),(10906619373532,10985782678496)⟩,⟨(10298232729698,10323483327773),(10810306415727,10880725093352)⟩,⟨(10298232729698,10323483327773),(10810306415727,10880725093352)⟩],⟨(73899170820352,74733287299619),(92934931748955,94104867489217)⟩⟩]
  eps := ![![(1793/100000:ℚ),(1773/100000:ℚ),(1/100:ℚ)],![(1773/100000:ℚ),(1/100:ℚ),(1793/100000:ℚ)],![(9299/100000:ℚ),(177/12500:ℚ),(709/50000:ℚ)],![(1/100:ℚ),(1773/100000:ℚ),(1773/100000:ℚ)],![(177/12500:ℚ),(457/5000:ℚ),(177/12500:ℚ)],![(141/10000:ℚ),(353/25000:ℚ),(9299/100000:ℚ)],![(1163/50000:ℚ),(1163/50000:ℚ),(1167/50000:ℚ)]]

private def path100_2 : TransverseBlockModel where
  bounds := ![![⟨(-1943/3200:ℚ),(-231/400:ℚ)⟩,⟨(323/400:ℚ),(1967/2400:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩],![⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-1943/3200:ℚ),(-231/400:ℚ)⟩,⟨(323/400:ℚ),(1967/2400:ℚ)⟩],![⟨(679/3200:ℚ),(203/800:ℚ)⟩,⟨(641/3200:ℚ),(387/1600:ℚ)⟩,⟨(2603/1600:ℚ),(2641/1600:ℚ)⟩],![⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(1311/1600:ℚ),(133/160:ℚ)⟩,⟨(-1943/3200:ℚ),(-231/400:ℚ)⟩],![⟨(679/3200:ℚ),(203/800:ℚ)⟩,⟨(2603/1600:ℚ),(2641/1600:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩],![⟨(1311/800:ℚ),(133/80:ℚ)⟩,⟨(679/3200:ℚ),(203/800:ℚ)⟩,⟨(641/3200:ℚ),(387/1600:ℚ)⟩],![⟨(3301/3200:ℚ),(217/200:ℚ)⟩,⟨(3263/3200:ℚ),(1717/1600:ℚ)⟩,⟨(3263/3200:ℚ),(1717/1600:ℚ)⟩]]
  powers := ![⟨![⟨(1633509115282,1725704229088),(1927370970691,2025970098598)⟩,⟨(4938219070584,5044941088647),(5186295883495,5290515343541)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩],![⟨(4897986515343,5174428452501),(5227808480947,5495249137113)⟩,⟨(7573302258178,7736972214661),(7720955576089,7876109435268)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩],⟨(13134636946140,13154749923077),(15271298059882,15307624673009)⟩⟩,⟨![⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(1633509115282,1725704229088),(1927370970691,2025970098598)⟩,⟨(4938219070584,5044941088647),(5186295883495,5290515343541)⟩],![⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(4897986515343,5174428452501),(5227808480947,5495249137113)⟩,⟨(7573302258178,7736972214661),(7720955576089,7876109435268)⟩],⟨(13134636946140,13154749923077),(15271298059882,15307624673009)⟩⟩,⟨![⟨(60003326353,70065358274),(108277935851,124193641978)⟩,⟨(49617693146,58272783559),(92437936429,106534713815)⟩,⟨(47460618485655,49827467207009),(49713568605626,52268469227399)⟩],![⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩,⟨(1236575012800,1452277675594),(1580040711115,1820996784138)⟩,⟨(17931846911956,18826103461689),(18246438273341,19184166901507)⟩],⟨(138996345808099,141064438095385),(164156325830738,166754380239150)⟩⟩,⟨![⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(5181946678127,5286213128030),(5433935416477,5535301822896)⟩,⟨(1633509115282,1725704229088),(1927370970691,2025970098598)⟩],![⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(7718404264570,7873707022696),(7864138541570,8010838750982)⟩,⟨(4897986515343,5174428452501),(5227808480947,5495249137113)⟩],⟨(13597519727114,13620988605948),(15765349625121,15805675242879)⟩⟩,⟨![⟨(60003326353,70065358274),(108277935851,124193641978)⟩,⟨(47460618485655,49827467207009),(49713568605626,52268469227399)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩],![⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩,⟨(17931846911956,18826103461689),(18246438273341,19184166901507)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩],⟨(139047558475651,141116704462283),(164249514538583,166849575190140)⟩⟩,⟨![⟨(48578114594635,51037797624234),(50867136786963,53519673843803)⟩,⟨(60003326353,70065358274),(108277935851,124193641978)⟩,⟨(49617693146,58272783559),(92437936429,106534713815)⟩],![⟨(18089028609393,19004940580531),(18404074590794,19363780462454)⟩,⟨(1332710240228,1556194066718),(1681620008870,1928800283068)⟩,⟨(1236575012800,1452277675594),(1580040711115,1820996784138)⟩],⟨(144550812019894,146733808800963),(170812303583381,173554405868303)⟩⟩,⟨![⟨(11045509340112,11079886250986),(12983003141777,13089351670285)⟩,⟨(10643750985001,10664522504821),(12533749193837,12622518947055)⟩,⟨(10643750985001,10664522504821),(12533749193837,12622518947055)⟩],![⟨(10379935508582,10412240955698),(11028480657289,11118818977073)⟩,⟨(10236712696719,10256689872150),(10883795548989,10960879574687)⟩,⟨(10236712696719,10256689872150),(10883795548989,10960879574687)⟩],⟨(72448247614287,73257835011682),(96561873064958,97798476217556)⟩⟩]
  eps := ![![(1079/50000:ℚ),(2129/100000:ℚ),(1/100:ℚ)],![(2129/100000:ℚ),(1/100:ℚ),(1079/50000:ℚ)],![(11209/100000:ℚ),(1847/100000:ℚ),(1851/100000:ℚ)],![(1/100:ℚ),(2129/100000:ℚ),(2129/100000:ℚ)],![(1847/100000:ℚ),(437/4000:ℚ),(1847/100000:ℚ)],![(917/50000:ℚ),(919/50000:ℚ),(11209/100000:ℚ)],![(733/25000:ℚ),(733/25000:ℚ),(737/25000:ℚ)]]

private def path100_3 : TransverseBlockModel where
  bounds := ![![⟨(-1459/2400:ℚ),(-23/40:ℚ)⟩,⟨(241/300:ℚ),(1311/1600:ℚ)⟩,⟨(983/1200:ℚ),(167/200:ℚ)⟩],![⟨(983/1200:ℚ),(167/200:ℚ)⟩,⟨(-1459/2400:ℚ),(-23/40:ℚ)⟩,⟨(241/300:ℚ),(1311/1600:ℚ)⟩],![⟨(169/800:ℚ),(13/50:ℚ)⟩,⟨(469/2400:ℚ),(293/1200:ℚ)⟩,⟨(649/400:ℚ),(397/240:ℚ)⟩],![⟨(983/1200:ℚ),(167/200:ℚ)⟩,⟨(983/1200:ℚ),(167/200:ℚ)⟩,⟨(-1459/2400:ℚ),(-23/40:ℚ)⟩],![⟨(169/800:ℚ),(13/50:ℚ)⟩,⟨(649/400:ℚ),(397/240:ℚ)⟩,⟨(169/800:ℚ),(13/50:ℚ)⟩],![⟨(983/600:ℚ),(167/100:ℚ)⟩,⟨(169/800:ℚ),(13/50:ℚ)⟩,⟨(469/2400:ℚ),(293/1200:ℚ)⟩],![⟨(2473/2400:ℚ),(219/200:ℚ)⟩,⟨(487/480:ℚ),(259/240:ℚ)⟩,⟨(487/480:ℚ),(259/240:ℚ)⟩]]
  powers := ![⟨![⟨(1610289227035,1701912009985),(1935019587577,2033765896750)⟩,⟨(4854629603867,4962111527140),(5181946678127,5286213128030)⟩,⟨(5177600015410,5281913318374),(5515252105540,5615607191671)⟩],![⟨(4870440006158,5147559954583),(5235971394705,5503169129274)⟩,⟨(7522540320381,7689090019845),(7718404264570,7873707022696)⟩,⟨(7715853147652,7871304732287),(7910290229897,8054225238152)⟩],⟨(12925704630113,12944332857151),(15439707513891,15477387271462)⟩⟩,⟨![⟨(5177600015410,5281913318374),(5515252105540,5615607191671)⟩,⟨(1610289227035,1701912009985),(1935019587577,2033765896750)⟩,⟨(4854629603867,4962111527140),(5181946678127,5286213128030)⟩],![⟨(7715853147652,7871304732287),(7910290229897,8054225238152)⟩,⟨(4870440006158,5147559954583),(5235971394705,5503169129274)⟩,⟨(7522540320381,7689090019845),(7718404264570,7873707022696)⟩],⟨(12925704630113,12944332857151),(15439707513891,15477387271462)⟩⟩,⟨![⟨(59132898627,69079549457),(117330804445,134250129565)⟩,⟨(45727060398,53836537845),(95359734932,109798497648)⟩,⟨(47053405116194,49386645451714),(50055712569392,52639478088366)⟩],![⟨(1325060576392,1547946908433),(1735662787671,1985948662190)⟩,⟨(1197429853023,1409788362388),(1599529619494,1841720190234)⟩,⟨(17873995594955,18760314605793),(18293428953910,19237695422787)⟩],⟨(136971061045365,138997570200971),(166189350906997,168831242516765)⟩⟩,⟨![⟨(5177600015410,5281913318374),(5515252105540,5615607191671)⟩,⟨(5177600015410,5281913318374),(5515252105540,5615607191671)⟩,⟨(1610289227035,1701912009985),(1935019587577,2033765896750)⟩],![⟨(7715853147652,7871304732287),(7910290229897,8054225238152)⟩,⟨(7715853147652,7871304732287),(7910290229897,8054225238152)⟩,⟨(4870440006158,5147559954583),(5235971394705,5503169129274)⟩],⟨(13536539450568,13559561061582),(16108956255244,16152114945130)⟩⟩,⟨![⟨(59132898627,69079549457),(117330804445,134250129565)⟩,⟨(47053405116194,49386645451714),(50055712569392,52639478088366)⟩,⟨(59132898627,69079549457),(117330804445,134250129565)⟩],![⟨(1325060576392,1547946908433),(1735662787671,1985948662190)⟩,⟨(17873995594955,18760314605793),(18293428953910,19237695422787)⟩,⟨(1325060576392,1547946908433),(1735662787671,1985948662190)⟩],⟨(137036774029869,139064629725632),(166319039993212,168963732886370)⟩⟩,⟨![⟨(48538601120406,50994986668071),(51605109947039,54320574543409)⟩,⟨(59132898627,69079549457),(117330804445,134250129565)⟩,⟨(45727060398,53836537845),(95359734932,109798497648)⟩],![⟨(18083509595313,18998658993848),(18503750563676,19477419248955)⟩,⟨(1325060576392,1547946908433),(1735662787671,1985948662190)⟩,⟨(1197429853023,1409788362388),(1599529619494,1841720190234)⟩],⟨(144329062363596,146507448091844),(175201404331251,178039312394622)⟩⟩,⟨![⟨(11006296265141,11039324163556),(13369808333588,13491697439635)⟩,⟨(10474196478526,10489372023221),(12760957773745,12858553726965)⟩,⟨(10474196478526,10489372023221),(12760957773745,12858553726965)⟩],![⟨(10366101324505,10397208114042),(11150566780166,11252223631397)⟩,⟨(10175254222315,10189996644377),(10957367477642,11041169551336)⟩,⟨(10175254222315,10189996644377),(10957367477642,11041169551336)⟩],⟨(71023510477835,71809172830025),(100307829567758,101614104995290)⟩⟩]
  eps := ![![(631/25000:ℚ),(497/20000:ℚ),(157/12500:ℚ)],![(497/20000:ℚ),(157/12500:ℚ),(631/25000:ℚ)],![(6553/50000:ℚ),(2277/100000:ℚ),(571/25000:ℚ)],![(309/25000:ℚ),(497/20000:ℚ),(497/20000:ℚ)],![(2277/100000:ℚ),(1267/10000:ℚ),(2277/100000:ℚ)],![(141/6250:ℚ),(2263/100000:ℚ),(6553/50000:ℚ)],![(707/20000:ℚ),(707/20000:ℚ),(1781/50000:ℚ)]]

private def path100_4 : TransverseBlockModel where
  bounds := ![![⟨(-5843/9600:ℚ),(-229/400:ℚ)⟩,⟨(959/1200:ℚ),(983/1200:ℚ)⟩,⟨(3931/4800:ℚ),(671/800:ℚ)⟩],![⟨(3931/4800:ℚ),(671/800:ℚ)⟩,⟨(-5843/9600:ℚ),(-229/400:ℚ)⟩,⟨(959/1200:ℚ),(983/1200:ℚ)⟩],![⟨(673/3200:ℚ),(213/800:ℚ)⟩,⟨(1829/9600:ℚ),(1183/4800:ℚ)⟩,⟨(2589/1600:ℚ),(7957/4800:ℚ)⟩],![⟨(3931/4800:ℚ),(671/800:ℚ)⟩,⟨(3931/4800:ℚ),(671/800:ℚ)⟩,⟨(-5843/9600:ℚ),(-229/400:ℚ)⟩],![⟨(673/3200:ℚ),(213/800:ℚ)⟩,⟨(2589/1600:ℚ),(7957/4800:ℚ)⟩,⟨(673/3200:ℚ),(213/800:ℚ)⟩],![⟨(3931/2400:ℚ),(671/400:ℚ)⟩,⟨(673/3200:ℚ),(213/800:ℚ)⟩,⟨(1829/9600:ℚ),(1183/4800:ℚ)⟩],![⟨(9881/9600:ℚ),(221/200:ℚ)⟩,⟨(9691/9600:ℚ),(5209/4800:ℚ)⟩,⟨(9691/9600:ℚ),(5209/4800:ℚ)⟩]]
  powers := ![⟨![⟨(1587300380428,1678346283606),(1942689334132,2041582293569)⟩,⟨(4772031389424,4880221743809),(5177600015410,5281913318374)⟩,⟨(5173255894505,5277615913838),(5597413095039,5696709929066)⟩],![⟨(4842929403875,5120714810487),(5244137246298,5511091021593)⟩,⟨(7471857307883,7641257469801),(7715853147652,7871304732287)⟩,⟨(7713302225369,7868902564068),(7956504140728,8097650712845)⟩],⟨(12720418951606,12737606930945),(15610528457640,15649591350958)⟩⟩,⟨![⟨(5173255894505,5277615913838),(5597413095039,5696709929066)⟩,⟨(1587300380428,1678346283606),(1942689334132,2041582293569)⟩,⟨(4772031389424,4880221743809),(5177600015410,5281913318374)⟩],![⟨(7713302225369,7868902564068),(7956504140728,8097650712845)⟩,⟨(4842929403875,5120714810487),(5244137246298,5511091021593)⟩,⟨(7471857307883,7641257469801),(7715853147652,7871304732287)⟩],⟨(12720418951606,12737606930945),(15610528457640,15649591350958)⟩⟩,⟨![⟨(58271310252,68103318566),(126898279601,144852759347)⟩,⟨(42054275845,49638187114),(98345291950,113130374089)⟩,⟨(46648600267988,48948549145736),(50399471944712,53012318463377)⟩],![⟨(1317421090271,1539707066884),(1790096738858,2043372478590)⟩,⟨(1158577831013,1367511436181),(1619073480800,1862482533971)⟩,⟨(17816175468284,18694578947461),(18340439760756,19291258337434)⟩],⟨(134970742405282,136956349363484),(168245594118382,170931968599005)⟩⟩,⟨![⟨(5173255894505,5277615913838),(5597413095039,5696709929066)⟩,⟨(5173255894505,5277615913838),(5597413095039,5696709929066)⟩,⟨(1587300380428,1678346283606),(1942689334132,2041582293569)⟩],![⟨(7713302225369,7868902564068),(7956504140728,8097650712845)⟩,⟨(7713302225369,7868902564068),(7956504140728,8097650712845)⟩,⟨(4842929403875,5120714810487),(5244137246298,5511091021593)⟩],⟨(13476120842095,13498700836370),(16458914409428,16505001165655)⟩⟩,⟨![⟨(58271310252,68103318566),(126898279601,144852759347)⟩,⟨(46648600267988,48948549145736),(50399471944712,53012318463377)⟩,⟨(58271310252,68103318566),(126898279601,144852759347)⟩],![⟨(1317421090271,1539707066884),(1790096738858,2043372478590)⟩,⟨(17816175468284,18694578947461),(18340439760756,19291258337434)⟩,⟨(1317421090271,1539707066884),(1790096738858,2043372478590)⟩],⟨(135049762037234,137036981572111),(168414699351626,171104738534877)⟩⟩,⟨![⟨(48499109748243,50952200746599),(52350410595293,55129790889147)⟩,⟨(58271310252,68103318566),(126898279601,144852759347)⟩,⟨(42054275845,49638187114),(98345291950,113130374089)⟩],![⟨(18077990861948,18992377886413),(18603516106366,19591211245231)⟩,⟨(1317421090271,1539707066884),(1790096738858,2043372478590)⟩,⟨(1158577831013,1367511436181),(1619073480800,1862482533971)⟩],⟨(144108696323503,146282501703197),(179684649124455,182621068880888)⟩⟩,⟨![⟨(10967179004624,10998865686070),(13764463537507,13902583669871)⟩,⟨(10306508213546,10316236499018),(12990982094489,13097647445888)⟩,⟨(10306508213546,10316236499018),(12990982094489,13097647445888)⟩],![⟨(10352270216836,10382180286552),(11272876097956,11385994283386)⟩,⟨(10113857554117,10123403997148),(11031021830654,11121594491852)⟩,⟨(10113857554117,10123403997148),(11031021830654,11121594491852)⟩],⟨(69624565417245,70386894497901),(104175922792054,105554981263141)⟩⟩]
  eps := ![![(723/25000:ℚ),(2841/100000:ℚ),(49/3125:ℚ)],![(2841/100000:ℚ),(49/3125:ℚ),(723/25000:ℚ)],![(937/6250:ℚ),(677/25000:ℚ),(1359/50000:ℚ)],![(1541/100000:ℚ),(2841/100000:ℚ),(2841/100000:ℚ)],![(677/25000:ℚ),(1797/12500:ℚ),(677/25000:ℚ)],![(2677/100000:ℚ),(2687/100000:ℚ),(937/6250:ℚ)],![(827/20000:ℚ),(827/20000:ℚ),(167/4000:ℚ)]]

private def path100_5 : TransverseBlockModel where
  bounds := ![![⟨(-39/64:ℚ),(-57/100:ℚ)⟩,⟨(159/200:ℚ),(3931/4800:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩],![⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-39/64:ℚ),(-57/100:ℚ)⟩,⟨(159/200:ℚ),(3931/4800:ℚ)⟩],![⟨(67/320:ℚ),(109/400:ℚ)⟩,⟨(297/1600:ℚ),(199/800:ℚ)⟩,⟨(1291/800:ℚ),(1329/800:ℚ)⟩],![⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(131/160:ℚ),(337/400:ℚ)⟩,⟨(-39/64:ℚ),(-57/100:ℚ)⟩],![⟨(67/320:ℚ),(109/400:ℚ)⟩,⟨(1291/800:ℚ),(1329/800:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩],![⟨(131/80:ℚ),(337/200:ℚ)⟩,⟨(67/320:ℚ),(109/400:ℚ)⟩,⟨(297/1600:ℚ),(199/800:ℚ)⟩],![⟨(329/320:ℚ),(223/200:ℚ)⟩,⟨(1607/1600:ℚ),(873/800:ℚ)⟩,⟨(1607/1600:ℚ),(873/800:ℚ)⟩]]
  powers := ![⟨![⟨(1564541270427,1655005868764),(1950380243307,2049419318709)⟩,⟨(4690417748714,4799265892454),(5173255894505,5277615913838)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩],![⟨(4815454818183,5093893101763),(5252306033262,5519014812248)⟩,⟨(7421253508508,7593474771494),(7713302225369,7868902564068)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩],⟨(12518724360656,12534515518249),(15783790397969,15824266993978)⟩⟩,⟨![⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(1564541270427,1655005868764),(1950380243307,2049419318709)⟩,⟨(4690417748714,4799265892454),(5173255894505,5277615913838)⟩],![⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(4815454818183,5093893101763),(5252306033262,5519014812248)⟩,⟨(7421253508508,7593474771494),(7713302225369,7868902564068)⟩],⟨(12518724360656,12534515518249),(15783790397969,15824266993978)⟩⟩,⟨![⟨(57418510265,67136614615),(136996499974,156017322753)⟩,⟨(38592271369,45670597489),(101395386516,116531110767)⟩,⟨(46246196149779,48513168739176),(50744850882903,53386995451859)⟩],![⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩,⟨(1120024200586,1325451252901),(1638671936842,1883283525423)⟩,⟨(17758386599389,18628896587334),(18387470659472,19344855593994)⟩],⟨(132995118794671,134940495136228),(170325343440919,173056855860096)⟩⟩,⟨![⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(5168914314569,5273320913690),(5680423317587,5778614334203)⟩,⟨(1564541270427,1655005868764),(1950380243307,2049419318709)⟩],![⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(7710751497756,7866500518062),(8002780079194,8141115035550)⟩,⟨(4815454818183,5093893101763),(5252306033262,5519014812248)⟩],⟨(13416259044995,13438403002485),(16815317221115,16864429241833)⟩⟩,⟨![⟨(57418510265,67136614615),(136996499974,156017322753)⟩,⟨(46246196149779,48513168739176),(50744850882903,53386995451859)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩],![⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩,⟨(17758386599389,18628896587334),(18387470659472,19344855593994)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩],⟨(133086304545257,135033534068104),(170536902382168,173273014569773)⟩⟩,⟨![⟨(48459640471404,50909439851543),(53103078238870,55947371463070)⟩,⟨(57418510265,67136614615),(136996499974,156017322753)⟩,⟨(38592271369,45670597489),(101395386516,116531110767)⟩],![⟨(18072472409356,18986097258312),(18703370898350,19705155971461)⟩,⟨(1309791813602,1531474568154),(1844915410826,2101066546609)⟩,⟨(1120024200586,1325451252901),(1638671936842,1883283525423)⟩],⟨(143889675978454,146058930892758),(184263684268404,187301382767611)⟩⟩,⟨![⟨(10928157430717,10958510668771),(14167054859198,14322111892770)⟩,⟨(10140674929319,10145102764280),(13223841083182,13339822385395)⟩,⟨(10140674929319,10145102764280),(13223841083182,13339822385395)⟩],![⟨(10338442188315,10367157477132),(11395406993262,11520128611290)⟩,⟨(10052522942004,10056912286189),(11104758240713,11202153869821)⟩,⟨(10052522942004,10056912286189),(11104758240713,11202153869821)⟩],⟨(68251022907517,68990598418700),(108169334501314,109624395461922)⟩⟩]
  eps := ![![(1631/50000:ℚ),(639/20000:ℚ),(47/2500:ℚ)],![(639/20000:ℚ),(47/2500:ℚ),(1631/50000:ℚ)],![(527/3125:ℚ),(1569/50000:ℚ),(197/6250:ℚ)],![(923/50000:ℚ),(639/20000:ℚ),(639/20000:ℚ)],![(1569/50000:ℚ),(4011/25000:ℚ),(1569/50000:ℚ)],![(619/20000:ℚ),(3109/100000:ℚ),(527/3125:ℚ)],![(4733/100000:ℚ),(4733/100000:ℚ),(4787/100000:ℚ)]]

private def path100_6 : TransverseBlockModel where
  bounds := ![![⟨(-5857/9600:ℚ),(-227/400:ℚ)⟩,⟨(949/1200:ℚ),(131/160:ℚ)⟩,⟨(3929/4800:ℚ),(677/800:ℚ)⟩],![⟨(3929/4800:ℚ),(677/800:ℚ)⟩,⟨(-5857/9600:ℚ),(-227/400:ℚ)⟩,⟨(949/1200:ℚ),(131/160:ℚ)⟩],![⟨(667/3200:ℚ),(223/800:ℚ)⟩,⟨(347/1920:ℚ),(241/960:ℚ)⟩,⟨(103/64:ℚ),(7991/4800:ℚ)⟩],![⟨(3929/4800:ℚ),(677/800:ℚ)⟩,⟨(3929/4800:ℚ),(677/800:ℚ)⟩,⟨(-5857/9600:ℚ),(-227/400:ℚ)⟩],![⟨(667/3200:ℚ),(223/800:ℚ)⟩,⟨(103/64:ℚ),(7991/4800:ℚ)⟩,⟨(667/3200:ℚ),(223/800:ℚ)⟩],![⟨(3929/2400:ℚ),(677/400:ℚ)⟩,⟨(667/3200:ℚ),(223/800:ℚ)⟩,⟨(347/1920:ℚ),(241/960:ℚ)⟩],![⟨(9859/9600:ℚ),(9/8:ℚ)⟩,⟨(9593/9600:ℚ),(5267/4800:ℚ)⟩,⟨(9593/9600:ℚ),(5267/4800:ℚ)⟩]]
  powers := ![⟨![⟨(1542010593706,1631889585305),(1958092348069,2057277001829)⟩,⟨(4609782013637,4719238132970),(5168914314569,5273320913690)⟩,⟨(5164575274765,5269028317195),(5764287712415,5861324710047)⟩],![⟨(4788016359587,5067094910606),(5260477753138,5526940499423)⟩,⟨(7370729212645,7545742133837),(7710751497756,7866500518062)⟩,⟨(7708200964848,7864098594294),(8049117851905,8184618067872)⟩],⟨(12320565996466,12335002702323),(15959523146598,16001444596815)⟩⟩,⟨![⟨(5164575274765,5269028317195),(5764287712415,5861324710047)⟩,⟨(1542010593706,1631889585305),(1958092348069,2057277001829)⟩,⟨(4609782013637,4719238132970),(5168914314569,5273320913690)⟩],![⟨(7708200964848,7864098594294),(8049117851905,8184618067872)⟩,⟨(4788016359587,5067094910606),(5260477753138,5526940499423)⟩,⟨(7370729212645,7545742133837),(7710751497756,7866500518062)⟩],⟨(12320565996466,12335002702323),(15959523146598,16001444596815)⟩⟩,⟨![⟨(56574447771,66179386667),(147641718291,167759685539)⟩,⟨(35334033143,41926671670),(104510799834,120001476741)⟩,⟨(45846184974515,48080494689876),(51091853537053,53763514156506)⟩],![⟨(1302172778364,1523249438533),(1900112604463,2159025895229)⟩,⟨(1081774450284,1283612374800),(1658324635046,1904122879481)⟩,⟨(17700629056047,18563267626519),(18434521615782,19398487141200)⟩],⟨(131043921740796,132949729804157),(172428890170503,175206205126380)⟩⟩,⟨![⟨(5164575274765,5269028317195),(5764287712415,5861324710047)⟩,⟨(5164575274765,5269028317195),(5764287712415,5861324710047)⟩,⟨(1542010593706,1631889585305),(1958092348069,2057277001829)⟩],![⟨(7708200964848,7864098594294),(8049117851905,8184618067872)⟩,⟨(7708200964848,7864098594294),(8049117851905,8184618067872)⟩,⟨(4788016359587,5067094910606),(5260477753138,5526940499423)⟩],⟨(13356949238381,13378662668739),(17178258805633,17230495528487)⟩⟩,⟨![⟨(56574447771,66179386667),(147641718291,167759685539)⟩,⟨(45846184974515,48080494689876),(51091853537053,53763514156506)⟩,⟨(56574447771,66179386667),(147641718291,167759685539)⟩],![⟨(1302172778364,1523249438533),(1900112604463,2159025895229)⟩,⟨(17700629056047,18563267626519),(18434521615782,19398487141200)⟩,⟨(1302172778364,1523249438533),(1900112604463,2159025895229)⟩],⟨(131146185017541,133054062766375),(172686064593514,175468989385077)⟩⟩,⟨![⟨(48420193283141,50866703974625),(53863152420258,56773364912437)⟩,⟨(56574447771,66179386667),(147641718291,167759685539)⟩,⟨(35334033143,41926671670),(104510799834,120001476741)⟩],![⟨(18066954237595,18979817109629),(18803314621682,19819252951461)⟩,⟨(1302172778364,1523249438533),(1900112604463,2159025895229)⟩,⟨(1081774450284,1283612374800),(1658324635046,1904122879481)⟩],⟨(143671963778688,145836697298816),(188940178093539,192081984585362)⟩⟩,⟨![⟨(10889231415608,10918258961956),(14577668560318,14750383916143)⟩,⟨(9975957671032,9976685376488),(13459553688028,13585100864303)⟩,⟨(9975957671032,9976685376488),(13459553688028,13585100864303)⟩],![⟨(10324617241686,10352139689697),(11518157874819,11654624328805)⟩,⟨(9990521870292,9991250638146),(11178576344169,11282847163791)⟩,⟨(9990521870292,9991250638146),(11178576344169,11282847163791)⟩],⟨(66897170481463,67614472903107),(112291307412848,113825701805572)⟩⟩]
  eps := ![![(3633/100000:ℚ),(71/2000:ℚ),(2193/100000:ℚ)],![(71/2000:ℚ),(2193/100000:ℚ),(3633/100000:ℚ)],![(749/4000:ℚ),(3567/100000:ℚ),(3587/100000:ℚ)],![(2149/100000:ℚ),(71/2000:ℚ),(71/2000:ℚ)],![(3567/100000:ℚ),(4419/25000:ℚ),(3567/100000:ℚ)],![(3511/100000:ℚ),(353/10000:ℚ),(749/4000:ℚ)],![(333/6250:ℚ),(333/6250:ℚ),(5399/100000:ℚ)]]

private def path100_7 : TransverseBlockModel where
  bounds := ![![⟨(-733/1200:ℚ),(-113/200:ℚ)⟩,⟨(59/75:ℚ),(3929/4800:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(-733/1200:ℚ),(-113/200:ℚ)⟩,⟨(59/75:ℚ),(3929/4800:ℚ)⟩],![⟨(83/400:ℚ),(57/200:ℚ)⟩,⟨(211/1200:ℚ),(19/75:ℚ)⟩,⟨(321/200:ℚ),(1001/600:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(-733/1200:ℚ),(-113/200:ℚ)⟩],![⟨(83/400:ℚ),(57/200:ℚ)⟩,⟨(321/200:ℚ),(1001/600:ℚ)⟩,⟨(83/400:ℚ),(57/200:ℚ)⟩],![⟨(491/300:ℚ),(17/10:ℚ)⟩,⟨(83/400:ℚ),(57/200:ℚ)⟩,⟨(211/1200:ℚ),(19/75:ℚ)⟩],![⟨(1231/1200:ℚ),(227/200:ℚ)⟩,⟨(1193/1200:ℚ),(331/300:ℚ)⟩,⟨(1193/1200:ℚ),(331/300:ℚ)⟩]]
  powers := ![⟨![⟨(1519707048655,1608996254108),(1965825681394,2065155372595)⟩,⟨(4530117526566,4640132631369),(5164575274765,5269028317195)⟩,⟨(5160238774250,5264738123619),(5849011225355,5944845363398)⟩],![⟨(4760614139420,5040320319860),(5268652403472,5534868081303)⟩,⟨(7320284713283,7498059767725),(7708200964848,7864098594294)⟩,⟨(7705650626679,7861696792790),(8095517266927,8228159672523)⟩],⟨(12125889681755,12139013269970),(16137756822173,16181154871716)⟩⟩,⟨![⟨(5160238774250,5264738123619),(5849011225355,5944845363398)⟩,⟨(1519707048655,1608996254108),(1965825681394,2065155372595)⟩,⟨(4530117526566,4640132631369),(5164575274765,5269028317195)⟩],![⟨(7705650626679,7861696792790),(8095517266927,8228159672523)⟩,⟨(4760614139420,5040320319860),(5268652403472,5534868081303)⟩,⟨(7320284713283,7498059767725),(7708200964848,7864098594294)⟩],⟨(12125889681755,12139013269970),(16137756822173,16181154871716)⟩⟩,⟨![⟨(55739071946,65231583829),(158850299511,180095786415)⟩,⟨(32272602625,38399349704),(107692315274,123542242486)⟩,⟨(45448558959369,47650517463436),(51440484062024,54141879683279)⟩],![⟨(1294564016781,1515031704525),(1955682357806,2217245754556)⟩,⟨(1043834320474,1241999586071),(1678031228319,1925000315722)⟩,⟨(17642902906364,18497692166589),(18481592595544,19452152927973)⟩],⟨(129116885375364,130983778366859),(174556528945944,177380320700770)⟩⟩,⟨![⟨(5160238774250,5264738123619),(5849011225355,5944845363398)⟩,⟨(5160238774250,5264738123619),(5849011225355,5944845363398)⟩,⟨(1519707048655,1608996254108),(1965825681394,2065155372595)⟩],![⟨(7705650626679,7861696792790),(8095517266927,8228159672523)⟩,⟨(7705650626679,7861696792790),(8095517266927,8228159672523)⟩,⟨(4760614139420,5040320319860),(5268652403472,5534868081303)⟩],⟨(13298186636875,13319474980271),(17547834266308,17603297404361)⟩⟩,⟨![⟨(55739071946,65231583829),(158850299511,180095786415)⟩,⟨(45448558959369,47650517463436),(51440484062024,54141879683279)⟩,⟨(55739071946,65231583829),(158850299511,180095786415)⟩],![⟨(1294564016781,1515031704525),(1955682357806,2217245754556)⟩,⟨(17642902906364,18497692166589),(18481592595544,19452152927973)⟩,⟨(1294564016781,1515031704525),(1955682357806,2217245754556)⟩],⟨(129229188328460,131098344700360),(174862607285546,177693097388494)⟩⟩,⟨![⟨(48380768176712,50823993107570),(54630672717161,57607819949511)⟩,⟨(55739071946,65231583829),(158850299511,180095786415)⟩,⟨(32272602625,38399349704),(107692315274,123542242486)⟩],![⟨(18061436346721,18973537440452),(18903346960954,19933501712635)⟩,⟨(1294564016781,1515031704525),(1955682357806,2217245754556)⟩,⟨(1043834320474,1241999586071),(1678031228319,1925000315722)⟩],⟨(143455522548924,145615762943331),(193715821144692,196964628156975)⟩⟩,⟨![⟨(10850400831513,10878110415970),(14996391057396,15187501822097)⟩,⟨(9808788091338,9814528317114),(13698138878219,13833505238530)⟩,⟨(9808788091338,9814528317114),(13698138878219,13833505238530)⟩],![⟨(10310795379701,10337126928169),(11641127176849,11789479184225)⟩,⟨(9924233111372,9930040897021),(11252475780978,11363673857191)⟩,⟨(9924233111372,9930040897021),(11252475780978,11363673857191)⟩],⟨(65536932115916,66232013786946),(116545145926065,118162319057756)⟩⟩]
  eps := ![![(2003/50000:ℚ),(3903/100000:ℚ),(1253/50000:ℚ)],![(3903/100000:ℚ),(1253/50000:ℚ),(2003/50000:ℚ)],![(20573/100000:ℚ),(3997/100000:ℚ),(2011/50000:ℚ)],![(49/2000:ℚ),(3903/100000:ℚ),(3903/100000:ℚ)],![(3997/100000:ℚ),(19273/100000:ℚ),(3997/100000:ℚ)],![(157/4000:ℚ),(3949/100000:ℚ),(20573/100000:ℚ)],![(37/625:ℚ),(37/625:ℚ),(601/10000:ℚ)]]

private def path100_8 : TransverseBlockModel where
  bounds := ![![⟨(-1957/3200:ℚ),(-9/16:ℚ)⟩,⟨(313/400:ℚ),(491/600:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩],![⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-1957/3200:ℚ),(-9/16:ℚ)⟩,⟨(313/400:ℚ),(491/600:ℚ)⟩],![⟨(661/3200:ℚ),(233/800:ℚ)⟩,⟨(547/3200:ℚ),(409/1600:ℚ)⟩,⟨(2561/1600:ℚ),(107/64:ℚ)⟩],![⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(1309/1600:ℚ),(683/800:ℚ)⟩,⟨(-1957/3200:ℚ),(-9/16:ℚ)⟩],![⟨(661/3200:ℚ),(233/800:ℚ)⟩,⟨(2561/1600:ℚ),(107/64:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩],![⟨(1309/800:ℚ),(683/400:ℚ)⟩,⟨(661/3200:ℚ),(233/800:ℚ)⟩,⟨(547/3200:ℚ),(409/1600:ℚ)⟩],![⟨(3279/3200:ℚ),(229/200:ℚ)⟩,⟨(633/640:ℚ),(71/64:ℚ)⟩,⟨(633/640:ℚ),(71/64:ℚ)⟩]]
  powers := ![⟨![⟨(1497629335381,1586324697093),(1973580276271,2073054460680)⟩,⟨(4451417640392,4561943559810),(5160238774250,5264738123619)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩],![⟨(4733248269850,5013569413031),(5276829981815,5542797556079)⟩,⟨(7269920306044,7450427886062),(7705650626679,7861696792790)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩],⟨(11934641917164,11946492705690),(16318521852307,16363428849021)⟩⟩,⟨![⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(1497629335381,1586324697093),(1973580276271,2073054460680)⟩,⟨(4451417640392,4561943559810),(5160238774250,5264738123619)⟩],![⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(4733248269850,5013569413031),(5276829981815,5542797556079)⟩,⟨(7269920306044,7450427886062),(7705650626679,7861696792790)⟩],⟨(11934641917164,11946492705690),(16318521852307,16363428849021)⟩⟩,⟨![⟨(54912332032,64293155254),(170638719056,193041635739)⟩,⟨(29401077605,35081609793),(110940718353,127154179887)⟩,⟨(45053310325743,47223227533228),(51790746614443,54522097141399)⟩],![⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩,⟨(1006209822212,1200617910109),(1697791374911,1945915558293)⟩,⟨(17585208218782,18432170309588),(18528683564743,19505852903413)⟩],⟨(127213746418617,129042368521638),(176708557772411,179579510387604)⟩⟩,⟨![⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(5155904812186,5260450332227),(5934598808816,6029180604874)⟩,⟨(1497629335381,1586324697093),(1973580276271,2073054460680)⟩],![⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(7703100483284,7859295113573),(8141978133767,8271739713303)⟩,⟨(4733248269850,5013569413031),(5276829981815,5542797556079)⟩],⟨(13239966490378,13260835118305),(17924139700551,17982933278560)⟩⟩,⟨![⟨(54912332032,64293155254),(170638719056,193041635739)⟩,⟨(45053310325743,47223227533228),(51790746614443,54522097141399)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩],![⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩,⟨(17585208218782,18432170309588),(18528683564743,19505852903413)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩],⟨(127335100757700,129166158378314),(177066957601216,179945779056202)⟩⟩,⟨![⟨(48341365145371,50781307242103),(55405678742374,58450785351357)⟩,⟨(54912332032,64293155254),(170638719056,193041635739)⟩,⟨(29401077605,35081609793),(110940718353,127154179887)⟩],![⟨(18055918736791,18967258250863),(19003467603265,20047901785932)⟩,⟨(1286965561321,1506821392848),(2011618931950,2275721543446)⟩,⟨(1006209822212,1200617910109),(1697791374911,1945915558293)⟩],⟨(143240315491584,145396090235190),(198592326371242,201951090800646)⟩⟩,⟨![⟨(10811665550674,10838064881207),(15423308920730,15633567965327)⟩,⟨(9643580917354,9654192524743),(13939615643852,14085057900952)⟩,⟨(9643580917354,9654192524743),(13939615643852,14085057900952)⟩],![⟨(10296976605114,10322119196476),(11764313358425,11924690959614)⟩,⟨(9858046374490,9868893975464),(11326456194647,11444633438266)⟩,⟨(9858046374490,9868893975464),(11326456194647,11444633438266)⟩],⟨(64202569559408,64876009618715),(120934216853977,122637731312130)⟩⟩]
  eps := ![![(4381/100000:ℚ),(4257/100000:ℚ),(1409/50000:ℚ)],![(4257/100000:ℚ),(1409/50000:ℚ),(4381/100000:ℚ)],![(2801/12500:ℚ),(2213/50000:ℚ),(4457/100000:ℚ)],![(2751/100000:ℚ),(4257/100000:ℚ),(4257/100000:ℚ)],![(2213/50000:ℚ),(4167/20000:ℚ),(2213/50000:ℚ)],![(271/6250:ℚ),(2183/50000:ℚ),(2801/12500:ℚ)],![(651/10000:ℚ),(651/10000:ℚ),(331/5000:ℚ)]]

private def path100_9 : TransverseBlockModel where
  bounds := ![![⟨(-2939/4800:ℚ),(-14/25:ℚ)⟩,⟨(467/600:ℚ),(1309/1600:ℚ)⟩,⟨(1963/2400:ℚ),(343/400:ℚ)⟩],![⟨(1963/2400:ℚ),(343/400:ℚ)⟩,⟨(-2939/4800:ℚ),(-14/25:ℚ)⟩,⟨(467/600:ℚ),(1309/1600:ℚ)⟩],![⟨(329/1600:ℚ),(119/400:ℚ)⟩,⟨(797/4800:ℚ),(619/2400:ℚ)⟩,⟨(1277/800:ℚ),(4021/2400:ℚ)⟩],![⟨(1963/2400:ℚ),(343/400:ℚ)⟩,⟨(1963/2400:ℚ),(343/400:ℚ)⟩,⟨(-2939/4800:ℚ),(-14/25:ℚ)⟩],![⟨(329/1600:ℚ),(119/400:ℚ)⟩,⟨(1277/800:ℚ),(4021/2400:ℚ)⟩,⟨(329/1600:ℚ),(119/400:ℚ)⟩],![⟨(1963/1200:ℚ),(343/200:ℚ)⟩,⟨(329/1600:ℚ),(119/400:ℚ)⟩,⟨(797/4800:ℚ),(619/2400:ℚ)⟩],![⟨(4913/4800:ℚ),(231/200:ℚ)⟩,⟨(4723/4800:ℚ),(2677/2400:ℚ)⟩,⟨(4723/4800:ℚ),(2677/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1475776155716,1563873737219),(1981356165700,2080974295765)⟩,⟨(4373675718558,4484665096620),(5155904812186,5260450332227)⟩,⟨(5151573387731,5256164942288),(6021055421770,6114334748897)⟩],![⟨(4705918863893,4986842274291),(5285010485722,5550728921946)⟩,⟨(7219636289226,7402846703791),(7703100483284,7859295113573)⟩,⟨(7700550534697,7856893556670),(8188500263354,8315358055092)⟩],⟨(11746769875642,11757387185782),(16501848975626,16548297879307)⟩⟩,⟨![⟨(5151573387731,5256164942288),(6021055421770,6114334748897)⟩,⟨(1475776155716,1563873737219),(1981356165700,2080974295765)⟩,⟨(4373675718558,4484665096620),(5155904812186,5260450332227)⟩],![⟨(7700550534697,7856893556670),(8188500263354,8315358055092)⟩,⟨(4705918863893,4986842274291),(5285010485722,5550728921946)⟩,⟨(7219636289226,7402846703791),(7703100483284,7859295113573)⟩],⟨(11746769875642,11757387185782),(16501848975626,16548297879307)⟩⟩,⟨![⟨(54094177339,63364050140),(183023561108,206613314251)⟩,⟨(26712613302,31966469141),(114256796722,130838062226)⟩,⟨(44660431299278,46798615380412),(52142645352705,54904171643339)⟩],![⟨(1279377444707,1498618530441),(2067916798076,2334448858132)⟩,⟨(968907258102,1159472628650),(1717604738288,1966868335799)⟩,⟨(17527545062077,18366702158032),(18575794489497,19559587016810)⟩],⟨(125334244163675,127125230646842),(178885278045085,181804085517737)⟩⟩,⟨![⟨(5151573387731,5256164942288),(6021055421770,6114334748897)⟩,⟨(5151573387731,5256164942288),(6021055421770,6114334748897)⟩,⟨(1475776155716,1563873737219),(1981356165700,2080974295765)⟩],![⟨(7700550534697,7856893556670),(8188500263354,8315358055092)⟩,⟨(7700550534697,7856893556670),(8188500263354,8315358055092)⟩,⟨(4705918863893,4986842274291),(5285010485722,5550728921946)⟩],⟨(13182284083779,13202738299856),(18307272205967,18369502597016)⟩⟩,⟨![⟨(54094177339,63364050140),(183023561108,206613314251)⟩,⟨(44660431299278,46798615380412),(52142645352705,54904171643339)⟩,⟨(54094177339,63364050140),(183023561108,206613314251)⟩],![⟨(1279377444707,1498618530441),(2067916798076,2334448858132)⟩,⟨(17527545062077,18366702158032),(18575794489497,19559587016810)⟩,⟨(1279377444707,1498618530441),(2067916798076,2334448858132)⟩],⟨(125463709984897,127257283777567),(179299548579144,182227480988436)⟩⟩,⟨![⟨(48301984182376,50738646369951),(56188210143662,59302309959637)⟩,⟨(54094177339,63364050140),(183023561108,206613314251)⟩,⟨(26712613302,31966469141),(114256796722,130838062226)⟩],![⟨(18050401407863,18960979540951),(19103676238186,20162452705808)⟩,⟨(1279377444707,1498618530441),(2067916798076,2334448858132)⟩,⟨(968907258102,1159472628650),(1717604738288,1966868335799)⟩],⟨(143026306190421,145177641973882),(203571429317846,207043173533666)⟩⟩,⟨![⟨(10773025445365,10798122208114),(15858508873303,16088684971432)⟩,⟨(9480323061412,9495666784438),(14184002995829,14339781281261)⟩,⟨(9480323061412,9495666784438),(14184002995829,14339781281261)⟩],![⟨(10283160920688,10307116498556),(11887714902871,12060257470012)⟩,⟨(9791962027913,9807810132694),(11400517232180,11525725400002)⟩,⟨(9791962027913,9807810132694),(11400517232180,11525725400002)⟩],⟨(62893666180081,63546031178400),(125461950157896,127255488776178)⟩⟩]
  eps := ![![(4757/100000:ℚ),(4609/100000:ℚ),(3131/100000:ℚ)],![(4609/100000:ℚ),(3131/100000:ℚ),(4757/100000:ℚ)],![(24231/100000:ℚ),(971/20000:ℚ),(4893/100000:ℚ)],![(61/2000:ℚ),(4609/100000:ℚ),(4609/100000:ℚ)],![(971/20000:ℚ),(4473/20000:ℚ),(971/20000:ℚ)],![(2373/50000:ℚ),(2391/50000:ℚ),(24231/100000:ℚ)],![(887/12500:ℚ),(887/12500:ℚ),(723/10000:ℚ)]]

private def path100_10 : TransverseBlockModel where
  bounds := ![![⟨(-1177/1920:ℚ),(-223/400:ℚ)⟩,⟨(929/1200:ℚ),(1963/2400:ℚ)⟩,⟨(157/192:ℚ),(689/800:ℚ)⟩],![⟨(157/192:ℚ),(689/800:ℚ)⟩,⟨(-1177/1920:ℚ),(-223/400:ℚ)⟩,⟨(929/1200:ℚ),(1963/2400:ℚ)⟩],![⟨(131/640:ℚ),(243/800:ℚ)⟩,⟨(1547/9600:ℚ),(1249/4800:ℚ)⟩,⟨(2547/1600:ℚ),(8059/4800:ℚ)⟩],![⟨(157/192:ℚ),(689/800:ℚ)⟩,⟨(157/192:ℚ),(689/800:ℚ)⟩,⟨(-1177/1920:ℚ),(-223/400:ℚ)⟩],![⟨(131/640:ℚ),(243/800:ℚ)⟩,⟨(2547/1600:ℚ),(8059/4800:ℚ)⟩,⟨(131/640:ℚ),(243/800:ℚ)⟩],![⟨(157/96:ℚ),(689/400:ℚ)⟩,⟨(131/640:ℚ),(243/800:ℚ)⟩,⟨(1547/9600:ℚ),(1249/4800:ℚ)⟩],![⟨(1963/1920:ℚ),(233/200:ℚ)⟩,⟨(9397/9600:ℚ),(5383/4800:ℚ)⟩,⟨(9397/9600:ℚ),(5383/4800:ℚ)⟩]]
  powers := ![⟨![⟨(1454146213221,1541642198492),(1989153382693,2088914907537)⟩,⟨(4296885135100,4408291426324),(5151573387731,5256164942288)⟩,⟨(5147244500047,5251881953065),(6108386029725,6200312113683)⟩],![⟨(4678626035424,4960138988488),(5293193912755,5558662177100)⟩,⟨(7169432963839,7355316437928),(7700550534697,7856893556670)⟩,⟨(7698000780954,7854492122105),(8235083468025,8359014563832)⟩],⟨(11562221396871,11571643572517),(16687769243825,16735793635544)⟩⟩,⟨![⟨(5147244500047,5251881953065),(6108386029725,6200312113683)⟩,⟨(1454146213221,1541642198492),(1989153382693,2088914907537)⟩,⟨(4296885135100,4408291426324),(5151573387731,5256164942288)⟩],![⟨(7698000780954,7854492122105),(8235083468025,8359014563832)⟩,⟨(4678626035424,4960138988488),(5293193912755,5558662177100)⟩,⟨(7169432963839,7355316437928),(7700550534697,7856893556670)⟩],⟨(11562221396871,11571643572517),(16687769243825,16735793635544)⟩⟩,⟨![⟨(53284557250,62444217731),(196021516975,220826971867)⟩,⟨(24200423505,29046984845),(117641340155,134594664173)⟩,⟨(44269914109866,46376671493951),(52496184436965,55288108304827)⟩],![⟨(1271799699910,1490423144462),(2124570625492,2393423461764)⟩,⟨(931933245413,1118569303051),(1737470987007,1987858381189)⟩,⟨(17469913505369,18301287814917),(18622925336051,19613355217630)⟩],⟨(123478120461030,125232097785371),(181086994573259,184054360974077)⟩⟩,⟨![⟨(5147244500047,5251881953065),(6108386029725,6200312113683)⟩,⟨(5147244500047,5251881953065),(6108386029725,6200312113683)⟩,⟨(1454146213221,1541642198492),(1989153382693,2088914907537)⟩],![⟨(7698000780954,7854492122105),(8235083468025,8359014563832)⟩,⟨(7698000780954,7854492122105),(8235083468025,8359014563832)⟩,⟨(4678626035424,4960138988488),(5293193912755,5558662177100)⟩],⟨(13125134736720,13145179777483),(18697329886489,18763105848988)⟩⟩,⟨![⟨(53284557250,62444217731),(196021516975,220826971867)⟩,⟨(44269914109866,46376671493951),(52496184436965,55288108304827)⟩,⟨(53284557250,62444217731),(196021516975,220826971867)⟩],![⟨(1271799699910,1490423144462),(2124570625492,2393423461764)⟩,⟨(17469913505369,18301287814917),(18622925336051,19613355217630)⟩,⟨(1271799699910,1490423144462),(2124570625492,2393423461764)⟩],⟨(123614805084320,125371502338818),(181560819207259,184538655966135)⟩⟩,⟨![⟨(48262625280982,50696010482840),(56978306603633,60162442680421)⟩,⟨(53284557250,62444217731),(196021516975,220826971867)⟩,⟨(24200423505,29046984845),(117641340155,134594664173)⟩],![⟨(18044884359995,18954701310799),(19203972557736,20277154010182)⟩,⟨(1271799699910,1490423144462),(2124570625492,2393423461764)⟩,⟨(931933245413,1118569303051),(1737470987007,1987858381189)⟩],⟨(142813458614323,144960381353353),(208654888316033,212242701277100)⟩⟩,⟨![⟨(10734480387885,10758282247185),(16302077789714,16552955735258)⟩,⟨(9319001456093,9338939892834),(14431319965773,14597697845827)⟩,⟨(9319001456093,9338939892834),(14431319965773,14597697845827)⟩],![⟨(10269348329189,10292118838352),(12011330317164,12196176562662)⟩,⟨(9725980443150,9746789630349),(11474658544025,11606949240055)⟩,⟨(9725980443150,9746789630349),(11474658544025,11606949240055)⟩],⟨(61609810518804,62241654632751),(130131839685362,132019208558698)⟩⟩]
  eps := ![![(1027/20000:ℚ),(4961/100000:ℚ),(861/25000:ℚ)],![(4961/100000:ℚ),(861/25000:ℚ),(1027/20000:ℚ)],![(651/2500:ℚ),(1321/25000:ℚ),(5329/100000:ℚ)],![(837/25000:ℚ),(4961/100000:ℚ),(4961/100000:ℚ)],![(1321/25000:ℚ),(23863/100000:ℚ),(1321/25000:ℚ)],![(2577/50000:ℚ),(5197/100000:ℚ),(651/2500:ℚ)],![(48/625:ℚ),(48/625:ℚ),(49/625:ℚ)]]

private def path100_11 : TransverseBlockModel where
  bounds := ![![⟨(-491/800:ℚ),(-111/200:ℚ)⟩,⟨(77/100:ℚ),(157/192:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-491/800:ℚ),(-111/200:ℚ)⟩,⟨(77/100:ℚ),(157/192:ℚ)⟩],![⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(5/32:ℚ),(21/80:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-491/800:ℚ),(-111/200:ℚ)⟩],![⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(127/80:ℚ),(673/400:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩],![⟨(327/200:ℚ),(173/100:ℚ)⟩,⟨(163/800:ℚ),(31/100:ℚ)⟩,⟨(5/32:ℚ),(21/80:ℚ)⟩],![⟨(817/800:ℚ),(47/40:ℚ)⟩,⟨(779/800:ℚ),(451/400:ℚ)⟩,⟨(779/800:ℚ),(451/400:ℚ)⟩]]
  powers := ![⟨![⟨(1432738213195,1519628905969),(1996971960275,2096876325691)⟩,⟨(4221039274687,4332816739669),(5147244500047,5251881953065)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩],![⟨(4651369899182,4933459641157),(5301380260478,5566597319745)⟩,⟨(7119310633645,7307837307587),(7698000780954,7854492122105)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩],⟨(11380944981681,11389209408286),(16876314023685,16925948115215)⟩⟩,⟨![⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(1432738213195,1519628905969),(1996971960275,2096876325691)⟩,⟨(4221039274687,4332816739669),(5147244500047,5251881953065)⟩],![⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(4651369899182,4933459641157),(5301380260478,5566597319745)⟩,⟨(7119310633645,7307837307587),(7698000780954,7854492122105)⟩],⟨(11380944981681,11389209408286),(16876314023685,16925948115215)⟩⟩,⟨![⟨(52483421213,61533607320),(209649383503,235698826507)⟩,⟨(21857781781,26316254836),(121095140532,138424761776)⟩,⟨(43881750991654,45957386370623),(52851368029140,55673912244831)⟩],![⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩,⟨(895294741792,1077913798018),(1757389794593,2008885431647)⟩,⟨(17412313618114,18235927383719),(18670076070779,19667157455525)⟩],⟨(121645119703194,123362705628326),(183314015604568,186330655217281)⟩⟩,⟨![⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(5142918148292,5247601363827),(6196595604709,6287117021225)⟩,⟨(1432738213195,1519628905969),(1996971960275,2096876325691)⟩],![⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(7695451222090,7852090809903),(8281727561508,8402709106518)⟩,⟨(4651369899182,4933459641157),(5301380260478,5566597319745)⟩],⟨(13068513803312,13088154838999),(19094411858491,19163844573532)⟩⟩,⟨![⟨(52483421213,61533607320),(209649383503,235698826507)⟩,⟨(43881750991654,45957386370623),(52851368029140,55673912244831)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩],![⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩,⟨(17412313618114,18235927383719),(18670076070779,19667157455525)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩],⟨(121788176519399,123508596960275),(183851214477038,186879763008245)⟩⟩,⟨![⟨(48223288434447,50653399572496),(57776007839621,61031232483978)⟩,⟨(52483421213,61533607320),(209649383503,235698826507)⟩,⟨(21857781781,26316254836),(121095140532,138424761776)⟩],![⟨(18039367593242,18948423560493),(19304356256346,20392005240396)⟩,⟨(1264232360163,1482235262293),(2181575270592,2452641274773)⟩,⟨(895294741792,1077913798018),(1757389794593,2008885431647)⟩],⟨(142601737121484,144744271966235),(213844484676275,217551523061029)⟩⟩,⟨![⟨(10696030250565,10718544848967),(16754102695129,17026483419261)⟩,⟨(9159603054296,9184000658181),(14681585605934,14858830097555)⟩,⟨(9159603054296,9184000658181),(14681585605934,14858830097555)⟩],![⟨(10255538833392,10277126219816),(12135158131374,12332446116260)⟩,⟨(9660101995002,9685832732521),(11548879784020,11688304460690)⟩,⟨(9660101995002,9685832732521),(11548879784020,11688304460690)⟩],⟨(60350596248057,60962461491657),(134947443911182,136932575460781)⟩⟩]
  eps := ![![(2757/50000:ℚ),(5313/100000:ℚ),(1879/50000:ℚ)],![(5313/100000:ℚ),(1879/50000:ℚ),(2757/50000:ℚ)],![(13919/50000:ℚ),(357/6250:ℚ),(2883/50000:ℚ)],![(729/20000:ℚ),(5313/100000:ℚ),(5313/100000:ℚ)],![(357/6250:ℚ),(25329/100000:ℚ),(357/6250:ℚ)],![(5559/100000:ℚ),(561/10000:ℚ),(13919/50000:ℚ)],![(4131/50000:ℚ),(4131/50000:ℚ),(8449/100000:ℚ)]]

private def path100_12 : TransverseBlockModel where
  bounds := ![![⟨(-5899/9600:ℚ),(-221/400:ℚ)⟩,⟨(919/1200:ℚ),(327/400:ℚ)⟩,⟨(3923/4800:ℚ),(139/160:ℚ)⟩],![⟨(3923/4800:ℚ),(139/160:ℚ)⟩,⟨(-5899/9600:ℚ),(-221/400:ℚ)⟩,⟨(919/1200:ℚ),(327/400:ℚ)⟩],![⟨(649/3200:ℚ),(253/800:ℚ)⟩,⟨(1453/9600:ℚ),(1271/4800:ℚ)⟩,⟨(2533/1600:ℚ),(8093/4800:ℚ)⟩],![⟨(3923/4800:ℚ),(139/160:ℚ)⟩,⟨(3923/4800:ℚ),(139/160:ℚ)⟩,⟨(-5899/9600:ℚ),(-221/400:ℚ)⟩],![⟨(649/3200:ℚ),(253/800:ℚ)⟩,⟨(2533/1600:ℚ),(8093/4800:ℚ)⟩,⟨(649/3200:ℚ),(253/800:ℚ)⟩],![⟨(3923/2400:ℚ),(139/80:ℚ)⟩,⟨(649/3200:ℚ),(253/800:ℚ)⟩,⟨(1453/9600:ℚ),(1271/4800:ℚ)⟩],![⟨(9793/9600:ℚ),(237/200:ℚ)⟩,⟨(9299/9600:ℚ),(5441/4800:ℚ)⟩,⟨(9299/9600:ℚ),(5441/4800:ℚ)⟩]]
  powers := ![⟨![⟨(1411550862673,1497832685757),(2004811931481,2104858579928)⟩,⟨(4146131532663,4258235233652),(5142918148292,5247601363827)⟩,⟨(5138594331627,5243323173838),(6285689125248,6374753797280)⟩],![⟨(4624150570787,4906804318524),(5309569526464,5574534348087)⟩,⟨(7069269605197,7260409534016),(7695451222090,7852090809903)⟩,⟨(7692901858138,7849689620089),(8328432358902,8446441551181)⟩],⟨(11202889786493,11210032909779),(17067514999148,17118793642486)⟩⟩,⟨![⟨(5138594331627,5243323173838),(6285689125248,6374753797280)⟩,⟨(1411550862673,1497832685757),(2004811931481,2104858579928)⟩,⟨(4146131532663,4258235233652),(5142918148292,5247601363827)⟩],![⟨(7692901858138,7849689620089),(8328432358902,8446441551181)⟩,⟨(4624150570787,4906804318524),(5309569526464,5574534348087)⟩,⟨(7069269605197,7260409534016),(7695451222090,7852090809903)⟩],⟨(11202889786493,11210032909779),(17067514999148,17118793642486)⟩⟩,⟨![⟨(51690718747,60632168243),(223924061556,251245162981)⟩,⟨(19678022741,23767418866),(124618991830,142329132451)⟩,⟨(43495934183058,45540750515040),(53208200292901,56061588585562)⟩],![⟨(1256675458956,1474054911543),(2238925766635,2512098365968)⟩,⟨(858999073946,1037512308153),(1777360839426,2029949228494)⟩,⟨(17354745470118,18170620968398),(18717246660182,19720993680324)⟩],⟨(119834988809647,121516792498975),(185566652849687,188633290311923)⟩⟩,⟨![⟨(5138594331627,5243323173838),(6285689125248,6374753797280)⟩,⟨(5138594331627,5243323173838),(6285689125248,6374753797280)⟩,⟨(1411550862673,1497832685757),(2004811931481,2104858579928)⟩],![⟨(7692901858138,7849689620089),(8328432358902,8446441551181)⟩,⟨(7692901858138,7849689620089),(8328432358902,8446441551181)⟩,⟨(4624150570787,4906804318524),(5309569526464,5574534348087)⟩],⟨(13012416671890,13031658807215),(19498618256933,19571821366014)⟩⟩,⟨![⟨(51690718747,60632168243),(223924061556,251245162981)⟩,⟨(43495934183058,45540750515040),(53208200292901,56061588585562)⟩,⟨(51690718747,60632168243),(223924061556,251245162981)⟩],![⟨(1256675458956,1474054911543),(2238925766635,2512098365968)⟩,⟨(17354745470118,18170620968398),(18717246660182,19720993680324)⟩,⟨(1256675458956,1474054911543),(2238925766635,2512098365968)⟩],⟨(119983616137440,121668351991986),(186171185438829,189251267430130)⟩⟩,⟨![⟨(48183973636028,50610813630649),(58581353603560,61908728404591)⟩,⟨(51690718747,60632168243),(223924061556,251245162981)⟩,⟨(19678022741,23767418866),(124618991830,142329132451)⟩],![⟨(18033851107663,18942146290119),(19404827030835,20507005941173)⟩,⟨(1256675458956,1474054911543),(2238925766635,2512098365968)⟩,⟨(858999073946,1037512308153),(1777360839426,2029949228494)⟩],⟨(142391106463895,144529277808406),(219142022880958,222971512230768)⟩⟩,⟨![⟨(10657674905763,10678909864055),(17214670764245,17509371451901)⟩,⟨(9002114829314,9030837900395),(14934818989101,15123200575749)⟩,⟨(9002114829314,9030837900395),(14934818989101,15123200575749)⟩],![⟨(10241732436073,10262138646906),(12259196898107,12469064040237)⟩,⟨(9594327061609,9624939705792),(11623180609344,11769790568707)⟩,⟨(9594327061609,9624939705792),(11623180609344,11769790568707)⟩],⟨(59115622130940,59708038564662),(139912386681725,141999342770458)⟩⟩]
  eps := ![![(737/12500:ℚ),(177/3125:ℚ),(4071/100000:ℚ)],![(177/3125:ℚ),(4071/100000:ℚ),(737/12500:ℚ)],![(14811/50000:ℚ),(307/5000:ℚ),(6203/100000:ℚ)],![(197/5000:ℚ),(177/3125:ℚ),(177/3125:ℚ)],![(307/5000:ℚ),(13383/50000:ℚ),(307/5000:ℚ)],![(5963/100000:ℚ),(6021/100000:ℚ),(14811/50000:ℚ)],![(221/2500:ℚ),(221/2500:ℚ),(9057/100000:ℚ)]]

private def path100_13 : TransverseBlockModel where
  bounds := ![![⟨(-2953/4800:ℚ),(-11/20:ℚ)⟩,⟨(457/600:ℚ),(3923/4800:ℚ)⟩,⟨(1961/2400:ℚ),(349/400:ℚ)⟩],![⟨(1961/2400:ℚ),(349/400:ℚ)⟩,⟨(-2953/4800:ℚ),(-11/20:ℚ)⟩,⟨(457/600:ℚ),(3923/4800:ℚ)⟩],![⟨(323/1600:ℚ),(129/400:ℚ)⟩,⟨(703/4800:ℚ),(641/2400:ℚ)⟩,⟨(1263/800:ℚ),(811/480:ℚ)⟩],![⟨(1961/2400:ℚ),(349/400:ℚ)⟩,⟨(1961/2400:ℚ),(349/400:ℚ)⟩,⟨(-2953/4800:ℚ),(-11/20:ℚ)⟩],![⟨(323/1600:ℚ),(129/400:ℚ)⟩,⟨(1263/800:ℚ),(811/480:ℚ)⟩,⟨(323/1600:ℚ),(129/400:ℚ)⟩],![⟨(1961/1200:ℚ),(349/200:ℚ)⟩,⟨(323/1600:ℚ),(129/400:ℚ)⟩,⟨(703/4800:ℚ),(641/2400:ℚ)⟩],![⟨(4891/4800:ℚ),(239/200:ℚ)⟩,⟨(185/192:ℚ),(547/480:ℚ)⟩,⟨(185/192:ℚ),(547/480:ℚ)⟩]]
  powers := ![⟨![⟨(1390582870440,1476252365025),(2012673329359,2112861699958)⟩,⟨(4072155315081,4184541111548),(5138594331627,5243323173838)⟩,⟨(5134273049213,5239047382365),(6375671576348,6463226771361)⟩],![⟨(4596968166746,4880173107516),(5317761708286,5582473260334)⟩,⟨(7019310187884,7213033340629),(7692901858138,7849689620089)⟩,⟨(7690352689134,7847288552688),(8375197676667,8490211766880)⟩],⟨(11028005617763,11034062962176),(17261404173353,17314362870348)⟩⟩,⟨![⟨(5134273049213,5239047382365),(6375671576348,6463226771361)⟩,⟨(1390582870440,1476252365025),(2012673329359,2112861699958)⟩,⟨(4072155315081,4184541111548),(5138594331627,5243323173838)⟩],![⟨(7690352689134,7847288552688),(8375197676667,8490211766880)⟩,⟨(4596968166746,4880173107516),(5317761708286,5582473260334)⟩,⟨(7019310187884,7213033340629),(7692901858138,7849689620089)⟩],⟨(11028005617763,11034062962176),(17261404173353,17314362870348)⟩⟩,⟨![⟨(50906399442,59739849885),(238862554542,267482331903)⟩,⟨(17654543372,21393659558),(128213690107,146308554972)⟩,⟨(43112455926771,45126754439661),(53566685393672,56451142452468)⟩],![⟨(1249129030041,1465882120050),(2296617314278,2571790944309)⟩,⟨(823053969736,997371387761),(1797383804620,2051049517083)⟩,⟨(17297209131529,18105368673404),(18764437070888,19774863842038)⟩],⟨(118047477211942,119694099336886),(187845221507194,190962591952841)⟩⟩,⟨![⟨(5134273049213,5239047382365),(6375671576348,6463226771361)⟩,⟨(5134273049213,5239047382365),(6375671576348,6463226771361)⟩,⟨(1390582870440,1476252365025),(2012673329359,2112861699958)⟩],![⟨(7690352689134,7847288552688),(8375197676667,8490211766880)⟩,⟨(7690352689134,7847288552688),(8375197676667,8490211766880)⟩,⟨(4596968166746,4880173107516),(5317761708286,5582473260334)⟩],⟨(12956838764757,12975687039679),(19910050241536,19987139884647)⟩⟩,⟨![⟨(50906399442,59739849885),(238862554542,267482331903)⟩,⟨(43112455926771,45126754439661),(53566685393672,56451142452468)⟩,⟨(50906399442,59739849885),(238862554542,267482331903)⟩],![⟨(1249129030041,1465882120050),(2296617314278,2571790944309)⟩,⟨(17297209131529,18105368673404),(18764437070888,19774863842038)⟩,⟨(1249129030041,1465882120050),(2296617314278,2571790944309)⟩],⟨(118200917164253,119850553230089),(188521189257780,191653640902642)⟩⟩,⟨![⟨(48144680878982,50568252649025),(59394383681867,62794979540354)⟩,⟨(50906399442,59739849885),(238862554542,267482331903)⟩,⟨(17654543372,21393659558),(128213690107,146308554972)⟩],![⟨(18028334903315,18935869499763),(19505384580377,20622155660580)⟩,⟨(1249129030041,1465882120050),(2296617314278,2571790944309)⟩,⟨(823053969736,997371387761),(1797383804620,2051049517083)⟩],⟨(142181531792190,144315363283903),(224549330777841,228504566653640)⟩⟩,⟨![⟨(10619414225865,10639377143096),(17683869320269,18001723526052)⟩,⟨(8846523774910,8879440451107),(15191039208516,15390831855975)⟩,⟨(8846523774910,8879440451107),(15191039208516,15390831855975)⟩],![⟨(10227929140017,10247156123590),(12383445191974,12606028274051)⟩,⟨(9528656024493,9564110819272),(11697560680468,11851407075378)⟩,⟨(9528656024493,9564110819272),(11697560680468,11851407075378)⟩],⟨(57904491980311,58477977917618),(145030357962330,147223333060844)⟩⟩]
  eps := ![![(6279/100000:ℚ),(1203/20000:ℚ),(137/3125:ℚ)],![(1203/20000:ℚ),(137/3125:ℚ),(6279/100000:ℚ)],![(31393/100000:ℚ),(821/12500:ℚ),(6641/100000:ℚ)],![(2117/50000:ℚ),(1203/20000:ℚ),(1203/20000:ℚ)],![(821/12500:ℚ),(14087/50000:ℚ),(821/12500:ℚ)],![(1591/25000:ℚ),(6431/100000:ℚ),(31393/100000:ℚ)],![(1177/12500:ℚ),(1177/12500:ℚ),(1933/20000:ℚ)]]

private def path100_14 : TransverseBlockModel where
  bounds := ![![⟨(-1971/3200:ℚ),(-219/400:ℚ)⟩,⟨(303/400:ℚ),(1961/2400:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩],![⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-1971/3200:ℚ),(-219/400:ℚ)⟩,⟨(303/400:ℚ),(1961/2400:ℚ)⟩],![⟨(643/3200:ℚ),(263/800:ℚ)⟩,⟨(453/3200:ℚ),(431/1600:ℚ)⟩,⟨(2519/1600:ℚ),(2709/1600:ℚ)⟩],![⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(1307/1600:ℚ),(701/800:ℚ)⟩,⟨(-1971/3200:ℚ),(-219/400:ℚ)⟩],![⟨(643/3200:ℚ),(263/800:ℚ)⟩,⟨(2519/1600:ℚ),(2709/1600:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩],![⟨(1307/800:ℚ),(701/400:ℚ)⟩,⟨(643/3200:ℚ),(263/800:ℚ)⟩,⟨(453/3200:ℚ),(431/1600:ℚ)⟩],![⟨(3257/3200:ℚ),(241/200:ℚ)⟩,⟨(3067/3200:ℚ),(1833/1600:ℚ)⟩,⟨(3067/3200:ℚ),(1833/1600:ℚ)⟩]]
  powers := ![⟨![⟨(1369832947030,1454886771997),(2020556186969,2120885715497)⟩,⟨(3999104038752,4111728582935),(5134273049213,5239047382365)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩],![⟨(4569822804467,4853566095774),(5325956803526,5590414054700)⟩,⟨(6969432693967,7165708953039),(7690352689134,7847288552688)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩],⟨(10856242926443,10861249113344),(17458013870684,17512688782765)⟩⟩,⟨![⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(1369832947030,1454886771997),(2020556186969,2120885715497)⟩,⟨(3999104038752,4111728582935),(5134273049213,5239047382365)⟩],![⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(4569822804467,4853566095774),(5325956803526,5590414054700)⟩,⟨(6969432693967,7165708953039),(7690352689134,7847288552688)⟩],⟨(10856242926443,10861249113344),(17458013870684,17512688782765)⟩⟩,⟨![⟨(50130412955,58856601677),(254481966988,284426748647)⟩,⟨(15780804446,19188203506),(131880033491,150363809463)⟩,⟨(42731308469774,44715388664808),(53926827498629,56842578974225)⟩],![⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩,⟨(787467594237,957497984424),(1817458377921,2072186046702)⟩,⟨(17239704672849,18040170603676),(18811647269650,19828767890854)⟩],⟨(116282336839067,117894369682316),(190150040288713,193318889491785)⟩⟩,⟨![⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(5129954300209,5234773988676),(6466547949473,6552540276717)⟩,⟨(1369832947030,1454886771997),(2020556186969,2120885715497)⟩],![⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(7687803715112,7844887607725),(8422023332600,8534019623686)⟩,⟨(4569822804467,4853566095774),(5325956803526,5590414054700)⟩],⟨(12901775537907,12920234928392),(20328810002913,20409904856989)⟩⟩,⟨![⟨(50130412955,58856601677),(254481966988,284426748647)⟩,⟨(42731308469774,44715388664808),(53926827498629,56842578974225)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩],![⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩,⟨(17239704672849,18040170603676),(18811647269650,19828767890854)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩],⟨(116439874198776,118054987911041),(190901689270571,194087361512020)⟩⟩,⟨![⟨(48105410156568,50525716619354),(60215137895321,63690035052986)⟩,⟨(50130412955,58856601677),(254481966988,284426748647)⟩,⟨(15780804446,19188203506),(131880033491,150363809463)⟩],![⟨(18022818980255,18929593189511),(19606028606476,20737453949988)⟩,⟨(1241593107439,1457716915886),(2354645272787,2631715351284)⟩,⟨(787467594237,957497984424),(1817458377921,2072186046702)⟩],⟨(141972978660870,144102493210229),(230068259774296,234152608926629)⟩⟩,⟨![⟨(10581248083286,10599946536787),(18161785833918,18503643597437)⟩,⟨(8692816905391,8729797153712),(15450265377784,15661746549926)⟩,⟨(8692816905391,8729797153712),(15450265377784,15661746549926)⟩],![⟨(10214128948014,10232178653841),(12507901609075,12743336786514)⟩,⟨(9463089268611,9503346344636),(11772019661103,11933153496384)⟩,⟨(9463089268611,9503346344636),(11772019661103,11933153496384)⟩],⟨(56716814618014,57271876829449),(150305114587885,152608438991858)⟩⟩]
  eps := ![![(833/12500:ℚ),(1273/20000:ℚ),(2349/50000:ℚ)],![(1273/20000:ℚ),(2349/50000:ℚ),(833/12500:ℚ)],![(1036/3125:ℚ),(1749/25000:ℚ),(7079/100000:ℚ)],![(4527/100000:ℚ),(1273/20000:ℚ),(1273/20000:ℚ)],![(1749/25000:ℚ),(29553/100000:ℚ),(1749/25000:ℚ)],![(1691/25000:ℚ),(171/2500:ℚ),(1036/3125:ℚ)],![(999/10000:ℚ),(999/10000:ℚ),(10273/100000:ℚ)]]

private def path100_15 : TransverseBlockModel where
  bounds := ![![⟨(-37/60:ℚ),(-109/200:ℚ)⟩,⟨(113/150:ℚ),(1307/1600:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(-37/60:ℚ),(-109/200:ℚ)⟩,⟨(113/150:ℚ),(1307/1600:ℚ)⟩],![⟨(1/5:ℚ),(67/200:ℚ)⟩,⟨(41/300:ℚ),(163/600:ℚ)⟩,⟨(157/100:ℚ),(509/300:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(-37/60:ℚ),(-109/200:ℚ)⟩],![⟨(1/5:ℚ),(67/200:ℚ)⟩,⟨(157/100:ℚ),(509/300:ℚ)⟩,⟨(1/5:ℚ),(67/200:ℚ)⟩],![⟨(49/30:ℚ),(44/25:ℚ)⟩,⟨(1/5:ℚ),(67/200:ℚ)⟩,⟨(41/300:ℚ),(163/600:ℚ)⟩],![⟨(61/60:ℚ),(243/200:ℚ)⟩,⟨(143/150:ℚ),(691/600:ℚ)⟩,⟨(143/150:ℚ),(691/600:ℚ)⟩]]
  powers := ![⟨![⟨(1349299804737,1433734735968),(2028460537381,2128930656266)⟩,⟨(3926971131280,4039791863725),(5129954300209,5234773988676)⟩,⟨(5125638083776,5230502992035),(6558323242531,6642698650326)⟩],![⟨(4542714602267,4826983371657),(5334154809769,5598356729403)⟩,⟨(6919637438625,7118436599091),(7687803715112,7844887607725)⟩,⟨(7685254936108,7842486785224),(8468909145831,8577864992672)⟩],⟨(10687552802458,10691541568066),(17657376738824,17713804696825)⟩⟩,⟨![⟨(5125638083776,5230502992035),(6558323242531,6642698650326)⟩,⟨(1349299804737,1433734735968),(2028460537381,2128930656266)⟩,⟨(3926971131280,4039791863725),(5129954300209,5234773988676)⟩],![⟨(7685254936108,7842486785224),(8468909145831,8577864992672)⟩,⟨(4542714602267,4826983371657),(5334154809769,5598356729403)⟩,⟨(6919637438625,7118436599091),(7687803715112,7844887607725)⟩],⟨(10687552802458,10691541568066),(17657376738824,17713804696825)⟩⟩,⟨![⟨(49362709016,57982373096),(270799503168,302094892344)⟩,⟨(14050332003,17144322455),(135618822167,154495677388)⟩,⟨(42352484063339,44306643718678),(54288630776695,57235903282737)⟩],![⟨(1234067725439,1449559327357),(2413005151872,2691868053841)⟩,⟨(752248590380,917899476990),(1837584251593,2093358570485)⟩,⟨(17182232164930,17975026864652),(18858877223348,19882705777138)⟩],⟨(114539322103049,116117349660859),(192481431444394,195702515964406)⟩⟩,⟨![⟨(5125638083776,5230502992035),(6558323242531,6642698650326)⟩,⟨(5125638083776,5230502992035),(6558323242531,6642698650326)⟩,⟨(1349299804737,1433734735968),(2028460537381,2128930656266)⟩],![⟨(7685254936108,7842486785224),(8468909145831,8577864992672)⟩,⟨(7685254936108,7842486785224),(8468909145831,8577864992672)⟩,⟨(4542714602267,4826983371657),(5334154809769,5598356729403)⟩],⟨(12847222480795,12865297899568),(20755000768763,20840222086508)⟩⟩,⟨![⟨(49362709016,57982373096),(270799503168,302094892344)⟩,⟨(42352484063339,44306643718678),(54288630776695,57235903282737)⟩,⟨(49362709016,57982373096),(270799503168,302094892344)⟩],![⟨(1234067725439,1449559327357),(2413005151872,2691868053841)⟩,⟨(17182232164930,17975026864652),(18858877223348,19882705777138)⟩,⟨(1234067725439,1449559327357),(2413005151872,2691868053841)⟩],⟨(114700283207748,116281444705917),(193313155043016,196552913820716)⟩⟩,⟨![⟨(48066161462044,50483205533366),(61043656098948,64593944167633)⟩,⟨(49362709016,57982373096),(270799503168,302094892344)⟩,⟨(14050332003,17144322455),(135618822167,154495677388)⟩],![⟨(18017303338541,18923317359447),(19706758812934,20852900364036)⟩,⟨(1234067725439,1449559327357),(2413005151872,2691868053841)⟩,⟨(752248590380,917899476990),(1837584251593,2093358570485)⟩],⟨(141765413033937,143890632824082),(235700685032152,239917586584694)⟩⟩,⟨![⟨(10543176350472,10560617895874),(18648507922429,19015235883093)⟩,⟨(8540981255685,8581896863419),(15712516630786,15935967305289)⟩,⟨(8540981255685,8581896863419),(15712516630786,15935967305289)⟩],![⟨(10200331862859,10217206241641),(12632564766501,12880987575128)⟩,⟨(9397627182401,9442646556160),(11846557218157,12015029351752)⟩,⟨(9397627182401,9442646556160),(11846557218157,12015029351752)⟩],⟨(55552203834248,56089337749066),(155740481016597,158158624115529)⟩⟩]
  eps := ![![(141/2000:ℚ),(3357/50000:ℚ),(5011/100000:ℚ)],![(3357/50000:ℚ),(5011/100000:ℚ),(141/2000:ℚ)],![(17449/50000:ℚ),(7423/100000:ℚ),(7517/100000:ℚ)],![(4819/100000:ℚ),(3357/50000:ℚ),(3357/50000:ℚ)],![(7423/100000:ℚ),(6181/20000:ℚ),(7423/100000:ℚ)],![(7161/100000:ℚ),(7247/100000:ℚ),(17449/50000:ℚ)],![(66/625:ℚ),(66/625:ℚ),(68/625:ℚ)]]

private def path100_16 : TransverseBlockModel where
  bounds := ![![⟨(-5927/9600:ℚ),(-217/400:ℚ)⟩,⟨(899/1200:ℚ),(49/60:ℚ)⟩,⟨(3919/4800:ℚ),(707/800:ℚ)⟩],![⟨(3919/4800:ℚ),(707/800:ℚ)⟩,⟨(-5927/9600:ℚ),(-217/400:ℚ)⟩,⟨(899/1200:ℚ),(49/60:ℚ)⟩],![⟨(637/3200:ℚ),(273/800:ℚ)⟩,⟨(253/1920:ℚ),(263/960:ℚ)⟩,⟨(501/320:ℚ),(8161/4800:ℚ)⟩],![⟨(3919/4800:ℚ),(707/800:ℚ)⟩,⟨(3919/4800:ℚ),(707/800:ℚ)⟩,⟨(-5927/9600:ℚ),(-217/400:ℚ)⟩],![⟨(637/3200:ℚ),(273/800:ℚ)⟩,⟨(501/320:ℚ),(8161/4800:ℚ)⟩,⟨(637/3200:ℚ),(273/800:ℚ)⟩],![⟨(3919/2400:ℚ),(707/400:ℚ)⟩,⟨(637/3200:ℚ),(273/800:ℚ)⟩,⟨(253/1920:ℚ),(263/960:ℚ)⟩],![⟨(9749/9600:ℚ),(49/40:ℚ)⟩,⟨(9103/9600:ℚ),(5557/4800:ℚ)⟩,⟨(9103/9600:ℚ),(5557/4800:ℚ)⟩]]
  powers := ![⟨![⟨(1328982157616,1412795087295),(2036386413678,2136996551996)⟩,⟨(3855750031106,3968725176186),(5125638083776,5230502992035)⟩,⟨(5121324399074,5226234391709),(6651002459847,6733706232877)⟩],![⟨(4515643679387,4800425024254),(5342355724605,5606301282664)⟩,⟨(6869924740000,7071216508897),(7685254936108,7842486785224)⟩,⟨(7682706352156,7840086085212),(8515854936795,8621747745902)⟩],⟨(10521886969181,10524891182257),(17859525750792,17917744264892)⟩⟩,⟨![⟨(5121324399074,5226234391709),(6651002459847,6733706232877)⟩,⟨(1328982157616,1412795087295),(2036386413678,2136996551996)⟩,⟨(3855750031106,3968725176186),(5125638083776,5230502992035)⟩],![⟨(7682706352156,7840086085212),(8515854936795,8621747745902)⟩,⟨(4515643679387,4800425024254),(5342355724605,5606301282664)⟩,⟨(6869924740000,7071216508897),(7685254936108,7842486785224)⟩],⟨(10521886969181,10524891182257),(17859525750792,17917744264892)⟩⟩,⟨![⟨(48603237423,57117113667),(287832465764,320503304909)⟩,⟨(12456718926,15255334542),(139430858365,158704941542)⟩,⟨(41975974963048,43900510137363),(54652099398536,57631120513130)⟩],![⟨(1226552918602,1441409383008),(2471692604087,2752245637816)⟩,⟨(717406124967,878583718711),(1857761122324,2114566845314)⟩,⟨(17124791678981,17909937562266),(18906126898986,19936677451429)⟩],⟨(112818189884869,114362787968409),(194839720788603,198113808117478)⟩⟩,⟨![⟨(5121324399074,5226234391709),(6651002459847,6733706232877)⟩,⟨(5121324399074,5226234391709),(6651002459847,6733706232877)⟩,⟨(1328982157616,1412795087295),(2036386413678,2136996551996)⟩],![⟨(7682706352156,7840086085212),(8515854936795,8621747745902)⟩,⟨(7682706352156,7840086085212),(8515854936795,8621747745902)⟩,⟨(4515643679387,4800425024254),(5342355724605,5606301282664)⟩],⟨(12793175116063,12810871413348),(21188726810045,21278198459119)⟩⟩,⟨![⟨(48603237423,57117113667),(287832465764,320503304909)⟩,⟨(41975974963048,43900510137363),(54652099398536,57631120513130)⟩,⟨(48603237423,57117113667),(287832465764,320503304909)⟩],![⟨(1226552918602,1441409383008),(2471692604087,2752245637816)⟩,⟨(17124791678981,17909937562266),(18906126898986,19936677451429)⟩,⟨(1226552918602,1441409383008),(2471692604087,2752245637816)⟩],⟨(112981941520366,114529713714687),(195756062428339,199050788928914)⟩⟩,⟨![⟨(48026934788669,50440719382792),(61879978181898,65506756172684)⟩,⟨(48603237423,57117113667),(287832465764,320503304909)⟩,⟨(12456718926,15255334542),(139430858365,158704941542)⟩],![⟨(18011787978230,18917042009658),(19807574905828,20968494460587)⟩,⟨(1226552918602,1441409383008),(2471692604087,2752245637816)⟩,⟨(717406124967,878583718711),(1857761122324,2114566845314)⟩],⟨(141558801290975,143679747787527),(241448505663245,245801472309886)⟩⟩,⟨![⟨(10505198899893,10521391071155),(19144123348584,19536604859842)⟩,⟨(8391003881416,8435728447301),(15977812121598,16213516805608)⟩,⟨(8391003881416,8435728447301),(15977812121598,16213516805608)⟩],![⟨(10186537887352,10202238890980),(12757433301846,13018978665451)⟩,⟨(9332270157834,9382011730765),(11921173021681,12097034165794)⟩,⟨(9332270157834,9382011730765),(11921173021681,12097034165794)⟩],⟨(54410278346996,54929968252362),(161340350086764,163877923684698)⟩⟩]
  eps := ![![(7439/100000:ℚ),(7063/100000:ℚ),(213/4000:ℚ)],![(7063/100000:ℚ),(213/4000:ℚ),(7439/100000:ℚ)],![(3663/10000:ℚ),(7851/100000:ℚ),(1989/25000:ℚ)],![(511/10000:ℚ),(7063/100000:ℚ),(7063/100000:ℚ)],![(7851/100000:ℚ),(3223/10000:ℚ),(7851/100000:ℚ)],![(1889/25000:ℚ),(7653/100000:ℚ),(3663/10000:ℚ)],![(1391/12500:ℚ),(1391/12500:ℚ),(5743/50000:ℚ)]]

private def path100_17 : TransverseBlockModel where
  bounds := ![![⟨(-989/1600:ℚ),(-27/50:ℚ)⟩,⟨(149/200:ℚ),(3919/4800:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩],![⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-989/1600:ℚ),(-27/50:ℚ)⟩,⟨(149/200:ℚ),(3919/4800:ℚ)⟩],![⟨(317/1600:ℚ),(139/400:ℚ)⟩,⟨(203/1600:ℚ),(221/800:ℚ)⟩,⟨(1249/800:ℚ),(1363/800:ℚ)⟩],![⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(653/800:ℚ),(71/80:ℚ)⟩,⟨(-989/1600:ℚ),(-27/50:ℚ)⟩],![⟨(317/1600:ℚ),(139/400:ℚ)⟩,⟨(1249/800:ℚ),(1363/800:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩],![⟨(653/400:ℚ),(71/40:ℚ)⟩,⟨(317/1600:ℚ),(139/400:ℚ)⟩,⟨(203/1600:ℚ),(221/800:ℚ)⟩],![⟨(1623/1600:ℚ),(247/200:ℚ)⟩,⟨(1509/1600:ℚ),(931/800:ℚ)⟩,⟨(1509/1600:ℚ),(931/800:ℚ)⟩]]
  powers := ![⟨![⟨(1308878721489,1392066657414),(2044333848956,2145083432423)⟩,⟨(3785434187550,3898522748978),(5121324399074,5226234391709)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩],![⟨(4488610156001,4773891143391),(5350559545629,5614247712708)⟩,⟨(6820294919238,7024048914873),(7682706352156,7840086085212)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩],⟨(10359197777935,10361249457216),(18064494207018,18124541476769)⟩⟩,⟨![⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(1308878721489,1392066657414),(2044333848956,2145083432423)⟩,⟨(3785434187550,3898522748978),(5121324399074,5226234391709)⟩],![⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(4488610156001,4773891143391),(5350559545629,5614247712708)⟩,⟨(6820294919238,7024048914873),(7682706352156,7840086085212)⟩],⟨(10359197777935,10361249457216),(18064494207018,18124541476769)⟩⟩,⟨![⟨(47851948046,56260772963),(305598254587,339668590102)⟩,⟨(10993626607,13514605624),(143316946347,162992386040)⟩,⟨(41601773428797,43496978464865),(55017237536561,58028235803745)⟩],![⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩,⟨(682949940982,839559086456),(1877988691116,2135810631738)⟩,⟨(17067383286568,17844902802957),(18953396263689,19990682864446)⟩],⟨(111118699520648,112630435856403),(197225237725850,200553106436364)⟩⟩,⟨![⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(5117013245263,5221968186966),(6744590612148,6825567368763)⟩,⟨(1308878721489,1392066657414),(2044333848956,2145083432423)⟩],![⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(7680157963291,7837685507712),(8562860527227,8665667756413)⟩,⟨(4488610156001,4773891143391),(5350559545629,5614247712708)⟩],⟨(12739628999290,12756950963549),(21630093447186,21723941949770)⟩⟩,⟨![⟨(47851948046,56260772963),(305598254587,339668590102)⟩,⟨(41601773428797,43496978464865),(55017237536561,58028235803745)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩],![⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩,⟨(17067383286568,17844902802957),(18953396263689,19990682864446)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩],⟨(111284647822962,112799586460505),(198230893626191,201581484536853)⟩⟩,⟨![⟨(47987730129701,50398258159361),(62724144067336,66428520419577)⟩,⟨(47851948046,56260772963),(305598254587,339668590102)⟩,⟨(10993626607,13514605624),(143316946347,162992386040)⟩],![⟨(18006272899380,18910767140230),(19908476593480,21084235800700)⟩,⟨(1219048721768,1433267111628),(2530703417739,2812844801828)⟩,⟨(682949940982,839559086456),(1877988691116,2135810631738)⟩],⟨(141353110233715,143469804194677),(247313644925546,251806264141110)⟩⟩,⟨![⟨(10467315604053,10482265913478),(19648720019753,20067855262800)⟩,⟨(8242871858984,8291280784345),(16246171024401,16494417770158)⟩,⟨(8242871858984,8291280784345),(16246171024401,16494417770158)⟩],![⟨(10172747024301,10187276605855),(12882505872742,13157308110476)⟩,⟨(9267018590467,9321442148050),(11995866744831,12179167467043)⟩,⟨(9267018590467,9321442148050),(11995866744831,12179167467043)⟩],⟨(53290661761662,53793380999418),(167108683776857,169770445465426)⟩⟩]
  eps := ![![(7829/100000:ℚ),(7411/100000:ℚ),(5639/100000:ℚ)],![(7411/100000:ℚ),(5639/100000:ℚ),(7829/100000:ℚ)],![(767/2000:ℚ),(8277/100000:ℚ),(1679/20000:ℚ)],![(5399/100000:ℚ),(7411/100000:ℚ),(7411/100000:ℚ)],![(8277/100000:ℚ),(3353/10000:ℚ),(8277/100000:ℚ)],![(159/2000:ℚ),(8057/100000:ℚ),(767/2000:ℚ)],![(5847/50000:ℚ),(5847/50000:ℚ),(3023/25000:ℚ)]]

private def path100_18 : TransverseBlockModel where
  bounds := ![![⟨(-5941/9600:ℚ),(-43/80:ℚ)⟩,⟨(889/1200:ℚ),(653/800:ℚ)⟩,⟨(3917/4800:ℚ),(713/800:ℚ)⟩],![⟨(3917/4800:ℚ),(713/800:ℚ)⟩,⟨(-5941/9600:ℚ),(-43/80:ℚ)⟩,⟨(889/1200:ℚ),(653/800:ℚ)⟩],![⟨(631/3200:ℚ),(283/800:ℚ)⟩,⟨(1171/9600:ℚ),(1337/4800:ℚ)⟩,⟨(2491/1600:ℚ),(1639/960:ℚ)⟩],![⟨(3917/4800:ℚ),(713/800:ℚ)⟩,⟨(3917/4800:ℚ),(713/800:ℚ)⟩,⟨(-5941/9600:ℚ),(-43/80:ℚ)⟩],![⟨(631/3200:ℚ),(283/800:ℚ)⟩,⟨(2491/1600:ℚ),(1639/960:ℚ)⟩,⟨(631/3200:ℚ),(283/800:ℚ)⟩],![⟨(3917/2400:ℚ),(713/400:ℚ)⟩,⟨(631/3200:ℚ),(283/800:ℚ)⟩,⟨(1171/9600:ℚ),(1337/4800:ℚ)⟩],![⟨(9727/9600:ℚ),(249/200:ℚ)⟩,⟨(1801/1920:ℚ),(1123/960:ℚ)⟩,⟨(1801/1920:ℚ),(1123/960:ℚ)⟩]]
  powers := ![⟨![⟨(1288988213954,1371548278833),(2052302876321,2153191327293)⟩,⟨(3716017060852,3829178817175),(5117013245263,5221968186966)⟩,⟨(5112704621505,5217704377071),(6839092716547,6918286406062)⟩],![⟨(4461614153226,4747381819645),(5358766270441,5622196017763)⟩,⟨(6770748300536,6976934051772),(7680157963291,7837685507712)⟩,⟨(7677609769548,7835285052750),(8609925740142,8709624898213)⟩],⟨(10199438202504,10200568533886),(18272315737382,18334230661849)⟩⟩,⟨![⟨(5112704621505,5217704377071),(6839092716547,6918286406062)⟩,⟨(1288988213954,1371548278833),(2052302876321,2153191327293)⟩,⟨(3716017060852,3829178817175),(5117013245263,5221968186966)⟩],![⟨(7677609769548,7835285052750),(8609925740142,8709624898213)⟩,⟨(4461614153226,4747381819645),(5358766270441,5622196017763)⟩,⟨(6770748300536,6976934051772),(7680157963291,7837685507712)⟩],⟨(10199438202504,10200568533886),(18272315737382,18334230661849)⟩⟩,⟨![⟨(47108790825,55413300602),(324114365319,359607412620)⟩,⟨(9654786725,11915550691),(147277892397,167358796312)⟩,⟨(41229871724805,43096039253107),(55384049364918,58427254296137)⟩],![⟨(1211555170056,1425132542248),(2590033510284,2873662351587)⟩,⟨(648890417330,800834537124),(1898266663196,2157089693883)⟩,⟨(17010007059617,17779922693670),(19000685284709,20044721967078)⟩],⟨(109440612788170,110920047117407),(199638315277041,203020755172823)⟩⟩,⟨![⟨(5112704621505,5217704377071),(6839092716547,6918286406062)⟩,⟨(5112704621505,5217704377071),(6839092716547,6918286406062)⟩,⟨(1288988213954,1371548278833),(2052302876321,2153191327293)⟩],![⟨(7677609769548,7835285052750),(8609925740142,8709624898213)⟩,⟨(7677609769548,7835285052750),(8609925740142,8709624898213)⟩,⟨(4461614153226,4747381819645),(5358766270441,5622196017763)⟩],⟨(12686579718749,12703532077413),(22079207056267,22177561629000)⟩⟩,⟨![⟨(47108790825,55413300602),(324114365319,359607412620)⟩,⟨(41229871724805,43096039253107),(55384049364918,58427254296137)⟩,⟨(47108790825,55413300602),(324114365319,359607412620)⟩],![⟨(1211555170056,1425132542248),(2590033510284,2873662351587)⟩,⟨(17010007059617,17779922693670),(19000685284709,20044721967078)⟩,⟨(1211555170056,1425132542248),(2590033510284,2873662351587)⟩],⟨(109608202153651,111090855883982),(200738137242443,204145505007943)⟩⟩,⟨![⟨(47948547478400,50355821854805),(63576193712320,67359286322616)⟩,⟨(47108790825,55413300602),(324114365319,359607412620)⟩,⟨(9654786725,11915550691),(147277892397,167358796312)⟩],![⟨(18000758102048,18904492751247),(20009463586432,21200123948587)⟩,⟨(1211555170056,1425132542248),(2590033510284,2873662351587)⟩,⟨(648890417330,800834537124),(1898266663196,2157089693883)⟩],⟨(141148307093162,143260768578942),(253298050420038,257933985684714)⟩⟩,⟨![⟨(10429526335481,10443242273741),(20162385986950,20609092083892)⟩,⟨(8096572285641,8148542765506),(16517612533401,16778692953808)⟩,⟨(8096572285641,8148542765506),(16517612533401,16778692953808)⟩],![⟨(10158959276518,10172319390270),(13007781156400,13295973990028)⟩,⟨(9201872879490,9260938090339),(12070638063816,12261428788197)⟩,⟨(9201872879490,9260938090339),(12070638063816,12261428788197)⟩],⟨(52192982530715,52679193691749),(173049513968510,175840370552708)⟩⟩]
  eps := ![![(8221/100000:ℚ),(7759/100000:ℚ),(5953/100000:ℚ)],![(7759/100000:ℚ),(5953/100000:ℚ),(8221/100000:ℚ)],![(40057/100000:ℚ),(272/3125:ℚ),(1767/20000:ℚ)],![(5687/100000:ℚ),(7759/100000:ℚ),(7759/100000:ℚ)],![(272/3125:ℚ),(8701/25000:ℚ),(272/3125:ℚ)],![(8341/100000:ℚ),(423/5000:ℚ),(40057/100000:ℚ)],![(12257/100000:ℚ),(12257/100000:ℚ),(12697/100000:ℚ)]]

private def path100_19 : TransverseBlockModel where
  bounds := ![![⟨(-1487/2400:ℚ),(-107/200:ℚ)⟩,⟨(221/300:ℚ),(3917/4800:ℚ)⟩,⟨(979/1200:ℚ),(179/200:ℚ)⟩],![⟨(979/1200:ℚ),(179/200:ℚ)⟩,⟨(-1487/2400:ℚ),(-107/200:ℚ)⟩,⟨(221/300:ℚ),(3917/4800:ℚ)⟩],![⟨(157/800:ℚ),(9/25:ℚ)⟩,⟨(281/2400:ℚ),(337/1200:ℚ)⟩,⟨(621/400:ℚ),(2053/1200:ℚ)⟩],![⟨(979/1200:ℚ),(179/200:ℚ)⟩,⟨(979/1200:ℚ),(179/200:ℚ)⟩,⟨(-1487/2400:ℚ),(-107/200:ℚ)⟩],![⟨(157/800:ℚ),(9/25:ℚ)⟩,⟨(621/400:ℚ),(2053/1200:ℚ)⟩,⟨(157/800:ℚ),(9/25:ℚ)⟩],![⟨(979/600:ℚ),(179/100:ℚ)⟩,⟨(157/800:ℚ),(9/25:ℚ)⟩,⟨(281/2400:ℚ),(337/1200:ℚ)⟩],![⟨(2429/2400:ℚ),(251/200:ℚ)⟩,⟨(2239/2400:ℚ),(1411/1200:ℚ)⟩,⟨(2239/2400:ℚ),(1411/1200:ℚ)⟩]]
  powers := ![⟨![⟨(1269309354390,1351238785142),(2060293528889,2161320266355)⟩,⟨(3647492122218,3760687622294),(5112704621505,5217704377071)⟩,⟨(5108398526959,5213442961290),(6934513796517,7011867696532)⟩],![⟨(4434655793140,4720897144348),(5366975896645,5630146196061)⟩,⟨(6721285211189,6929872156722),(7677609769548,7835285052750)⟩,⟨(7675061770961,7832884720350),(8657050399822,8753619046262)⟩],⟨(10042561833648,10042801187125),(18483024303261,18546846491269)⟩⟩,⟨![⟨(5108398526959,5213442961290),(6934513796517,7011867696532)⟩,⟨(1269309354390,1351238785142),(2060293528889,2161320266355)⟩,⟨(3647492122218,3760687622294),(5112704621505,5217704377071)⟩],![⟨(7675061770961,7832884720350),(8657050399822,8753619046262)⟩,⟨(4434655793140,4720897144348),(5366975896645,5630146196061)⟩,⟨(6721285211189,6929872156722),(7677609769548,7835285052750)⟩],⟨(10042561833648,10042801187125),(18483024303261,18546846491269)⟩⟩,⟨![⟨(46373715772,54574646254),(343398388308,380336497219)⟩,⟨(8434003132,10451635378),(151314504809,171804959092)⟩,⟨(40860262119625,42697683061953),(55752539059489,58828181135067)⟩],![⟨(1204072298868,1417005704149),(2649678922143,2934695194583)⟩,⟨(615238637422,762419672640),(1918594747918,2178403799370)⟩,⟨(16952663070420,17714997341862),(19047993929419,20098794710389)⟩],⟨(107783693893765,109231378071084),(202079290105902,205517102373003)⟩⟩,⟨![⟨(5108398526959,5213442961290),(6934513796517,7011867696532)⟩,⟨(5108398526959,5213442961290),(6934513796517,7011867696532)⟩,⟨(1269309354390,1351238785142),(2060293528889,2161320266355)⟩],![⟨(7675061770961,7832884720350),(8657050399822,8753619046262)⟩,⟨(7675061770961,7832884720350),(8657050399822,8753619046262)⟩,⟨(4434655793140,4720897144348),(5366975896645,5630146196061)⟩],⟨(12634022895141,12650610315329),(22536175075263,22639167669544)⟩⟩,⟨![⟨(46373715772,54574646254),(343398388308,380336497219)⟩,⟨(40860262119625,42697683061953),(55752539059489,58828181135067)⟩,⟨(46373715772,54574646254),(343398388308,380336497219)⟩],![⟨(1204072298868,1417005704149),(2649678922143,2934695194583)⟩,⟨(16952663070420,17714997341862),(19047993929419,20098794710389)⟩,⟨(1204072298868,1417005704149),(2649678922143,2934695194583)⟩],⟨(107952405897030,109403316337510),(203278288349651,206743361432607)⟩⟩,⟨![⟨(47909386828026,50313410460858),(64436167107690,68299103358781)⟩,⟨(46373715772,54574646254),(343398388308,380336497219)⟩,⟨(8434003132,10451635378),(151314504809,171804959092)⟩],![⟨(17995243586291,18898218842798),(20110535597418,21316158471578)⟩,⟨(1204072298868,1417005704149),(2649678922143,2934695194583)⟩,⟨(615238637422,762419672640),(1918594747918,2178403799370)⟩],⟨(140944359537260,143052607920820),(259403694288138,264186686325709)⟩⟩,⟨![⟨(10391830966737,10404320002893),(20685209443896,21160420570402)⟩,⟨(7952092279572,8007503293756),(16792155862743,17066365146898)⟩,⟨(7952092279572,8007503293756),(16792155862743,17066365146898)⟩],![⟨(10145174646821,10157367248238),(13133257849174,13434974410186)⟩,⟨(9136833427785,9200499842719),(12145486657858,12343817666062)⟩,⟨(9136833427785,9200499842719),(12145486657858,12343817666062)⟩],⟨(51116873913541,51587029029750),(179166943212831,182091954189897)⟩⟩]
  eps := ![![(4307/50000:ℚ),(4053/50000:ℚ),(6267/100000:ℚ)],![(4053/50000:ℚ),(6267/100000:ℚ),(4307/50000:ℚ)],![(41751/100000:ℚ),(913/10000:ℚ),(371/4000:ℚ)],![(2987/50000:ℚ),(4053/50000:ℚ),(4053/50000:ℚ)],![(913/10000:ℚ),(18027/50000:ℚ),(913/10000:ℚ)],![(8731/100000:ℚ),(8861/100000:ℚ),(41751/100000:ℚ)],![(12817/100000:ℚ),(12817/100000:ℚ),(6651/50000:ℚ)]]

private def path100_20 : TransverseBlockModel where
  bounds := ![![⟨(-397/640:ℚ),(-213/400:ℚ)⟩,⟨(293/400:ℚ),(979/1200:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩],![⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-397/640:ℚ),(-213/400:ℚ)⟩,⟨(293/400:ℚ),(979/1200:ℚ)⟩],![⟨(25/128:ℚ),(293/800:ℚ)⟩,⟨(359/3200:ℚ),(453/1600:ℚ)⟩,⟨(2477/1600:ℚ),(2743/1600:ℚ)⟩],![⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(261/320:ℚ),(719/800:ℚ)⟩,⟨(-397/640:ℚ),(-213/400:ℚ)⟩],![⟨(25/128:ℚ),(293/800:ℚ)⟩,⟨(2477/1600:ℚ),(2743/1600:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩],![⟨(261/160:ℚ),(719/400:ℚ)⟩,⟨(25/128:ℚ),(293/800:ℚ)⟩,⟨(359/3200:ℚ),(453/1600:ℚ)⟩],![⟨(647/640:ℚ),(253/200:ℚ)⟩,⟨(2969/3200:ℚ),(1891/1600:ℚ)⟩,⟨(2969/3200:ℚ),(1891/1600:ℚ)⟩]]
  powers := ![⟨![⟨(1249840863960,1331137011017),(2068305839793,2169470279367)⟩,⟨(3579852853858,3693043412331),(5108398526959,5213442961290)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩],![⟨(4407735198786,4694437209603),(5375188421850,5638098245839)⟩,⟨(6671905981635,6882863469264),(7675061770961,7832884720350)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩],⟨(9887900819987,9888522873639),(18696654199596,18762423980070)⟩⟩,⟨![⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(1249840863960,1331137011017),(2068305839793,2169470279367)⟩,⟨(3579852853858,3693043412331),(5108398526959,5213442961290)⟩],![⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(4407735198786,4694437209603),(5375188421850,5638098245839)⟩,⟨(6671905981635,6882863469264),(7675061770961,7832884720350)⟩],⟨(9887900819987,9888522873639),(18696654199596,18762423980070)⟩⟩,⟨![⟨(45646672968,53744759632),(363468007392,401872627862)⟩,⟨(7325153870,9116377591),(155427593871,176331662409)⟩,⟨(40492936886158,42301900459222),(56122710797890,59231021468498)⟩],![⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩,⟨(582006468298,724324815246),(1938972658673,2199752719239)⟩,⟨(16895351391634,17650126855502),(19095322165312,20152901045616)⟩],⟨(106147709459589,107564187550547),(204548502545667,208042499905711)⟩⟩,⟨![⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(5104094960787,5209183938892),(7030858881878,7106315595592)⟩,⟨(1249840863960,1331137011017),(2068305839793,2169470279367)⟩],![⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(7672513967566,7830484510539),(8704234331801,8797650076463)⟩,⟨(4407735198786,4694437209603),(5375188421850,5638098245839)⟩],⟨(12581954181359,12598181270591),(23001106010244,23108871352923)⟩⟩,⟨![⟨(45646672968,53744759632),(363468007392,401872627862)⟩,⟨(40492936886158,42301900459222),(56122710797890,59231021468498)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩],![⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩,⟨(16895351391634,17650126855502),(19095322165312,20152901045616)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩],⟨(106317061778857,107736763579557),(205851848548227,209375571692866)⟩⟩,⟨![⟨(47870248171838,50271023969251),(65304104277953,69248021067545)⟩,⟨(45646672968,53744759632),(363468007392,401872627862)⟩,⟨(7325153870,9116377591),(155427593871,176331662409)⟩],![⟨(17989729352167,18891945414966),(20211692341341,21432338940090)⟩,⟨(1196600143894,1408886626864),(2709635810922,2995940335130)⟩,⟨(582006468298,724324815246),(1938972658673,2199752719239)⟩],⟨(140741235679193,142845289656351),(265632573409801,270566441439742)⟩⟩,⟨![⟨(10354229370407,10365498951933),(21217278726109,21721946223532)⟩,⟨(7809418979972,7868151284136),(17069820246429,17357457175104)⟩,⟨(7809418979972,7868151284136),(17069820246429,17357457175104)⟩],![⟨(10131393138033,10142420183779),(13258934666130,13574307502715)⟩,⟨(9071900641979,9140127693083),(12220412209147,12426333641491)⟩,⟨(9071900641979,9140127693083),(12220412209147,12426333641491)⟩],⟨(50061973936328,50516514670213),(185465145499605,188529526591417)⟩⟩]
  eps := ![![(901/10000:ℚ),(8453/100000:ℚ),(6581/100000:ℚ)],![(8453/100000:ℚ),(6581/100000:ℚ),(901/10000:ℚ)],![(43431/100000:ℚ),(2389/25000:ℚ),(2429/25000:ℚ)],![(313/5000:ℚ),(8453/100000:ℚ),(8453/100000:ℚ)],![(2389/25000:ℚ),(37281/100000:ℚ),(2389/25000:ℚ)],![(9119/100000:ℚ),(9261/100000:ℚ),(43431/100000:ℚ)],![(107/800:ℚ),(107/800:ℚ),(6953/50000:ℚ)]]

private def path100_21 : TransverseBlockModel where
  bounds := ![![⟨(-2981/4800:ℚ),(-53/100:ℚ)⟩,⟨(437/600:ℚ),(261/320:ℚ)⟩,⟨(1957/2400:ℚ),(361/400:ℚ)⟩],![⟨(1957/2400:ℚ),(361/400:ℚ)⟩,⟨(-2981/4800:ℚ),(-53/100:ℚ)⟩,⟨(437/600:ℚ),(261/320:ℚ)⟩],![⟨(311/1600:ℚ),(149/400:ℚ)⟩,⟨(103/960:ℚ),(137/480:ℚ)⟩,⟨(247/160:ℚ),(4123/2400:ℚ)⟩],![⟨(1957/2400:ℚ),(361/400:ℚ)⟩,⟨(1957/2400:ℚ),(361/400:ℚ)⟩,⟨(-2981/4800:ℚ),(-53/100:ℚ)⟩],![⟨(311/1600:ℚ),(149/400:ℚ)⟩,⟨(247/160:ℚ),(4123/2400:ℚ)⟩,⟨(311/1600:ℚ),(149/400:ℚ)⟩],![⟨(1957/1200:ℚ),(361/200:ℚ)⟩,⟨(311/1600:ℚ),(149/400:ℚ)⟩,⟨(103/960:ℚ),(137/480:ℚ)⟩],![⟨(4847/4800:ℚ),(51/40:ℚ)⟩,⟨(4429/4800:ℚ),(2851/2400:ℚ)⟩,⟨(4429/4800:ℚ),(2851/2400:ℚ)⟩]]
  powers := ![⟨![⟨(1230581465618,1311241792219),(2076339842172,2177641396096)⟩,⟨(3513092749034,3626240441780),(5104094960787,5209183938892)⟩,⟨(5099793922148,5204927309141),(7128133008776,7201634462312)⟩],![⟨(4380852494192,4668002108288),(5383403843672,5646052165337)⟩,⟨(6622610945506,6835908231392),(7672513967566,7830484510539)⟩,⟨(7669966359398,7828084423341),(8751477362852,8841717865654)⟩],⟨(9735821458027,9737276130789),(18913240056952,18980998489373)⟩⟩,⟨![⟨(5099793922148,5204927309141),(7128133008776,7201634462312)⟩,⟨(1230581465618,1311241792219),(2076339842172,2177641396096)⟩,⟨(3513092749034,3626240441780),(5104094960787,5209183938892)⟩],![⟨(7669966359398,7828084423341),(8751477362852,8841717865654)⟩,⟨(4380852494192,4668002108288),(5383403843672,5646052165337)⟩,⟨(6622610945506,6835908231392),(7672513967566,7830484510539)⟩],⟨(9735821458027,9737276130789),(18913240056952,18980998489373)⟩⟩,⟨![⟨(44927612569,52923590500),(384340998759,424232646895)⟩,⟨(6322193332,7903349241),(159617971861,180939695578)⟩,⟨(40127888301654,41908682020703),(56494568759468,59635780447594)⟩],![⟨(1189138741114,1400775340180),(2769900446003,3057394869732)⟩,⟨(549206652488,686561095240),(1959400112801,2221136227866)⟩,⟨(16838072096286,17585311343081),(19142669960003,20207040924165)⟩],⟨(104532428511325,105918236889165),(207046296626023,210597303490948)⟩⟩,⟨![⟨(5099793922148,5204927309141),(7128133008776,7201634462312)⟩,⟨(5099793922148,5204927309141),(7128133008776,7201634462312)⟩,⟨(1230581465618,1311241792219),(2076339842172,2177641396096)⟩],![⟨(7669966359398,7828084423341),(8751477362852,8841717865654)⟩,⟨(7669966359398,7828084423341),(8751477362852,8841717865654)⟩,⟨(4380852494192,4668002108288),(5383403843672,5646052165337)⟩],⟨(12530369262218,12546240569120),(23474109441631,23586785076064)⟩⟩,⟨![⟨(44927612569,52923590500),(384340998759,424232646895)⟩,⟨(40127888301654,41908682020703),(56494568759468,59635780447594)⟩,⟨(44927612569,52923590500),(384340998759,424232646895)⟩],![⟨(1189138741114,1400775340180),(2769900446003,3057394869732)⟩,⟨(16838072096286,17585311343081),(19142669960003,20207040924165)⟩,⟨(1189138741114,1400775340180),(2769900446003,3057394869732)⟩],⟨(104701973860752,106090994768990),(208459326028346,212042660527693)⟩⟩,⟨![⟨(47831131503098,50228662371717),(66180045281170,70206089050693)⟩,⟨(44927612569,52923590500),(384340998759,424232646895)⟩,⟨(6322193332,7903349241),(159617971861,180939695578)⟩],![⟨(17984215399734,18885672467838),(20312933535245,21548664927585)⟩,⟨(1189138741114,1400775340180),(2769900446003,3057394869732)⟩,⟨(549206652488,686561095240),(1959400112801,2221136227866)⟩],⟨(140538904086466,142638781686359),(271986709602269,277075352605788)⟩⟩,⟨![⟨(10316721419110,10326778971911),(21758682309993,22293774796980)⟩,⟨(7668539547131,7730475663812),(17350624938238,17651991899318)⟩,⟨(7668539547131,7730475663812),(17350624938238,17651991899318)⟩],![⟨(10117614752985,10127478200921),(13384810340633,13713971424518)⟩,⟨(9007074932496,9079821932174),(12295414402800,12508976259331)⟩,⟨(9007074932496,9079821932174),(12295414402800,12508976259331)⟩],⟨(49027925352168,49467283184053),(191948367029733,195157493769111)⟩⟩]
  eps := ![![(9407/100000:ℚ),(8799/100000:ℚ),(1379/20000:ℚ)],![(8799/100000:ℚ),(1379/20000:ℚ),(9407/100000:ℚ)],![(45099/100000:ℚ),(4991/50000:ℚ),(10157/100000:ℚ)],![(409/6250:ℚ),(8799/100000:ℚ),(8799/100000:ℚ)],![(4991/50000:ℚ),(9621/25000:ℚ),(4991/50000:ℚ)],![(297/3125:ℚ),(483/5000:ℚ),(45099/100000:ℚ)],![(13931/100000:ℚ),(13931/100000:ℚ),(14509/100000:ℚ)]]

private def path100_22 : TransverseBlockModel where
  bounds := ![![⟨(-5969/9600:ℚ),(-211/400:ℚ)⟩,⟨(869/1200:ℚ),(1957/2400:ℚ)⟩,⟨(3913/4800:ℚ),(29/32:ℚ)⟩],![⟨(3913/4800:ℚ),(29/32:ℚ)⟩,⟨(-5969/9600:ℚ),(-211/400:ℚ)⟩,⟨(869/1200:ℚ),(1957/2400:ℚ)⟩],![⟨(619/3200:ℚ),(303/800:ℚ)⟩,⟨(983/9600:ℚ),(1381/4800:ℚ)⟩,⟨(2463/1600:ℚ),(8263/4800:ℚ)⟩],![⟨(3913/4800:ℚ),(29/32:ℚ)⟩,⟨(3913/4800:ℚ),(29/32:ℚ)⟩,⟨(-5969/9600:ℚ),(-211/400:ℚ)⟩],![⟨(619/3200:ℚ),(303/800:ℚ)⟩,⟨(2463/1600:ℚ),(8263/4800:ℚ)⟩,⟨(619/3200:ℚ),(303/800:ℚ)⟩],![⟨(3913/2400:ℚ),(29/16:ℚ)⟩,⟨(619/3200:ℚ),(303/800:ℚ)⟩,⟨(983/9600:ℚ),(1381/4800:ℚ)⟩],![⟨(9683/9600:ℚ),(257/200:ℚ)⟩,⟨(8809/9600:ℚ),(5731/4800:ℚ)⟩,⟨(8809/9600:ℚ),(5731/4800:ℚ)⟩]]
  powers := ![⟨![⟨(1211529884116,1291551965606),(2084395569180,2185833646311)⟩,⟨(3447205312101,3560272971672),(5099793922148,5204927309141)⟩,⟨(5095495410204,5200673071305),(7226341219665,7297828659404)⟩],![⟨(4354007804377,4641591934072),(5391622159728,5654007952799)⟩,⟨(6573400439676,6789006687589),(7669966359398,7828084423341)⟩,⟨(7667418946491,7825684458781),(8798779320972,8885822291592)⟩],⟨(9586517743609,9588777014031),(19132816843553,19202605728515)⟩⟩,⟨![⟨(5095495410204,5200673071305),(7226341219665,7297828659404)⟩,⟨(1211529884116,1291551965606),(2084395569180,2185833646311)⟩,⟨(3447205312101,3560272971672),(5099793922148,5204927309141)⟩],![⟨(7667418946491,7825684458781),(8798779320972,8885822291592)⟩,⟨(4354007804377,4641591934072),(5391622159728,5654007952799)⟩,⟨(6573400439676,6789006687589),(7669966359398,7828084423341)⟩],⟨(9586517743609,9588777014031),(19132816843553,19202605728515)⟩⟩,⟨![⟨(44216484799,52111088670),(406035229843,447433454251)⟩,⟨(5419154585,6806178134),(163886453030,185629849195)⟩,⟨(39765108647729,41518018330171),(56868117125295,60042463226709)⟩],![⟨(1181688126806,1392671874143),(2830469203458,3119055982743)⟩,⟨(516852915279,649140553899),(1979876831504,2242554102893)⟩,⟨(16780825257775,17520550913610),(19190037281228,20261214297615)⟩],⟨(102937622466393,104293289907878),(209573020100267,213181872728683)⟩⟩,⟨![⟨(5095495410204,5200673071305),(7226341219665,7297828659404)⟩,⟨(5095495410204,5200673071305),(7226341219665,7297828659404)⟩,⟨(1211529884116,1291551965606),(2084395569180,2185833646311)⟩],![⟨(7667418946491,7825684458781),(8798779320972,8885822291592)⟩,⟨(7667418946491,7825684458781),(8798779320972,8885822291592)⟩,⟨(4354007804377,4641591934072),(5391622159728,5654007952799)⟩],⟨(12479263854232,12494783869237),(23955296030435,24073022357926)⟩⟩,⟨![⟨(44216484799,52111088670),(406035229843,447433454251)⟩,⟨(39765108647729,41518018330171),(56868117125295,60042463226709)⟩,⟨(44216484799,52111088670),(406035229843,447433454251)⟩],![⟨(1181688126806,1392671874143),(2830469203458,3119055982743)⟩,⟨(16780825257775,17520550913610),(19190037281228,20261214297615)⟩,⟨(1181688126806,1392671874143),(2830469203458,3119055982743)⟩],⟨(103106947534859,104465808459371),(211101235632500,214745159599063)⟩⟩,⟨![⟨(47792036815065,50186325659992),(67064030208844,71173356972136)⟩,⟨(44216484799,52111088670),(406035229843,447433454251)⟩,⟨(5419154585,6806178134),(163886453030,185629849195)⟩],![⟨(17978701729049,18879400001500),(20414258898291,21665136010544)⟩,⟨(1181688126806,1392671874143),(2830469203458,3119055982743)⟩,⟨(516852915279,649140553899),(1979876831504,2242554102893)⟩],⟨(140337333790677,142433052386400),(278468149819449,283715547819566)⟩⟩,⟨![⟨(10279306985491,10288159913927),(22309508811949,22876012295550)⟩,⟨(7529441162510,7594465372126),(17634589211644,17949992215514)⟩,⟨(7529441162510,7594465372126),(17634589211644,17949992215514)⟩],![⟨(10103839494511,10112541303699),(13510883623945,13853964357099)⟩,⟨(8942356713618,9019582853627),(12370492926815,12591745068369)⟩,⟨(8942356713618,9019582853627),(12370492926815,12591745068369)⟩],⟨(48014375601149,48438972014056),(198620926990647,201980338361944)⟩⟩]
  eps := ![![(4903/50000:ℚ),(1829/20000:ℚ),(7209/100000:ℚ)],![(1829/20000:ℚ),(7209/100000:ℚ),(4903/50000:ℚ)],![(23377/50000:ℚ),(10407/100000:ℚ),(5299/50000:ℚ)],![(1707/25000:ℚ),(1829/20000:ℚ),(1829/20000:ℚ)],![(10407/100000:ℚ),(7933/20000:ℚ),(10407/100000:ℚ)],![(309/3125:ℚ),(10057/100000:ℚ),(23377/50000:ℚ)],![(3621/25000:ℚ),(3621/25000:ℚ),(1889/12500:ℚ)]]

private def path100_23 : TransverseBlockModel where
  bounds := ![![⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(3913/4800:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(3913/4800:ℚ)⟩],![⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩],![⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩],![⟨(403/400:ℚ),(259/200:ℚ)⟩,⟨(73/80:ℚ),(6/5:ℚ)⟩,⟨(73/80:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(1192684846010,1272066369130),(2092473053982,2194047059793)⟩,⟨(3382184058553,3495135269596),(5095495410204,5200673071305)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩],![⟨(4327201255368,4615206781419),(5399843367643,5661965606470)⟩,⟨(6524274804310,6742159084868),(7667418946491,7825684458781)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩],⟨(9439944930239,9442981527471),(19355419867363,19427281757236)⟩⟩,⟨![⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(1192684846010,1272066369130),(2092473053982,2194047059793)⟩,⟨(3382184058553,3495135269596),(5095495410204,5200673071305)⟩],![⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(4327201255368,4615206781419),(5399843367643,5661965606470)⟩,⟨(6524274804310,6742159084868),(7667418946491,7825684458781)⟩],⟨(9439944930239,9442981527471),(19355419867363,19427281757236)⟩⟩,⟨![⟨(43513239957,51307204001),(428568658246,471492006674)⟩,⟨(4610151862,5818549996),(168233853593,190402915127)⟩,⟨(39404590210373,41129899979405),(57243360078169,60451074963390)⟩],![⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩,⟨(484960090878,612076265026),(2000402539767,2264006125151)⟩,⟨(16723610949876,17455845676626),(19237424096842,20315421117712)⟩],⟨(101363065122684,102689112903047),(212129024472725,215796571127889)⟩⟩,⟨![⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(5091199424115,5196421224650),(7325488563288,7394902553203)⟩,⟨(1192684846010,1272066369130),(2092473053982,2194047059793)⟩],![⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(7664871728880,7823284616883),(8846140035368,8929963232947)⟩,⟨(4327201255368,4615206781419),(5399843367643,5661965606470)⟩],⟨(12428633705346,12443806861384),(24444777524509,24567697846130)⟩⟩,⟨![⟨(43513239957,51307204001),(428568658246,471492006674)⟩,⟨(39404590210373,41129899979405),(57243360078169,60451074963390)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩],![⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩,⟨(16723610949876,17455845676626),(19237424096842,20315421117712)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩],⟨(101531789518603,102861004593329),(213778098918765,217483607558753)⟩⟩,⟨![⟨(47752964101000,50144013825810),(67956099185810,72149874557732)⟩,⟨(43513239957,51307204001),(428568658246,471492006674)⟩,⟨(4610151862,5818549996),(168233853593,190402915127)⟩],![⟨(17973188340170,18873128016038),(20515668151735,21781751768426)⟩,⟨(1174248337542,1384576259060),(2891338561290,3180920942299)⟩,⟨(484960090878,612076265026),(2000402539767,2264006125151)⟩],⟨(140136494298247,142228070617681),(285078966351899,290489181707618)⟩⟩,⟨![⟨(10241985942223,10249641629134),(22869846987498,23468764973763)⟩,⟨(7392111028824,7460109360649),(17921732359736,18251481054632)⟩,⟨(7392111028824,7460109360649),(17921732359736,18251481054632)⟩],![⟨(10090067365452,10097609496158),(13637153284833,13994284506053)⟩,⟨(8877746403542,8959410754016),(12445647472038,12674639621273)⟩,⟨(8877746403542,8959410754016),(12445647472038,12674639621273)⟩],⟨(47020976770643,47431223432829),(205487218334885,209002620469278)⟩⟩]
  eps := ![![(10207/100000:ℚ),(949/10000:ℚ),(7523/100000:ℚ)],![(949/10000:ℚ),(7523/100000:ℚ),(10207/100000:ℚ)],![(12099/25000:ℚ),(10833/100000:ℚ),(69/625:ℚ)],![(711/10000:ℚ),(949/10000:ℚ),(949/10000:ℚ)],![(10833/100000:ℚ),(1633/4000:ℚ),(10833/100000:ℚ)],![(1027/10000:ℚ),(10453/100000:ℚ),(12099/25000:ℚ)],![(7517/50000:ℚ),(7517/50000:ℚ),(3143/20000:ℚ)]]

private def path100 : Fin 24 → TransverseBlockModel := ![path100_0,path100_1,path100_2,path100_3,path100_4,path100_5,path100_6,path100_7,path100_8,path100_9,path100_10,path100_11,path100_12,path100_13,path100_14,path100_15,path100_16,path100_17,path100_18,path100_19,path100_20,path100_21,path100_22,path100_23]

private def cell100 : TransverseTaylorCell 24 where
  path := path100
  rounded := ![![4548659075606,2296879718656,1495643725408,887193754401,1514768206094,-62665304154,762511247822],![2296879718656,4642678988520,815165302587,-673932126540,873114646270,-65041968586,-692155170952],![1495643725408,815165302587,3192392175629,-121751067594,1436391627888,1604143065273,3176435342491],![887193754401,-673932126540,-121751067594,5596039675611,2840538264432,4246719887893,4376226578962],![1514768206094,873114646270,1436391627888,2840538264432,5670001084192,1285463778382,5855084006935],![-62665304154,-65041968586,1604143065273,4246719887893,1285463778382,6042842445934,4546143470220],![762511247822,-692155170952,3176435342491,4376226578962,5855084006935,4546143470220,8983682870327]]

private theorem path100_0_valid : path100_0.Valid P K := by
  decide +kernel

private theorem path100_1_valid : path100_1.Valid P K := by
  decide +kernel

private theorem path100_2_valid : path100_2.Valid P K := by
  decide +kernel

private theorem path100_3_valid : path100_3.Valid P K := by
  decide +kernel

private theorem path100_4_valid : path100_4.Valid P K := by
  decide +kernel

private theorem path100_5_valid : path100_5.Valid P K := by
  decide +kernel

private theorem path100_6_valid : path100_6.Valid P K := by
  decide +kernel

private theorem path100_7_valid : path100_7.Valid P K := by
  decide +kernel

private theorem path100_8_valid : path100_8.Valid P K := by
  decide +kernel

private theorem path100_9_valid : path100_9.Valid P K := by
  decide +kernel

private theorem path100_10_valid : path100_10.Valid P K := by
  decide +kernel

private theorem path100_11_valid : path100_11.Valid P K := by
  decide +kernel

private theorem path100_12_valid : path100_12.Valid P K := by
  decide +kernel

private theorem path100_13_valid : path100_13.Valid P K := by
  decide +kernel

private theorem path100_14_valid : path100_14.Valid P K := by
  decide +kernel

private theorem path100_15_valid : path100_15.Valid P K := by
  decide +kernel

private theorem path100_16_valid : path100_16.Valid P K := by
  decide +kernel

private theorem path100_17_valid : path100_17.Valid P K := by
  decide +kernel

private theorem path100_18_valid : path100_18.Valid P K := by
  decide +kernel

private theorem path100_19_valid : path100_19.Valid P K := by
  decide +kernel

private theorem path100_20_valid : path100_20.Valid P K := by
  decide +kernel

private theorem path100_21_valid : path100_21.Valid P K := by
  decide +kernel

private theorem path100_22_valid : path100_22.Valid P K := by
  decide +kernel

private theorem path100_23_valid : path100_23.Valid P K := by
  decide +kernel


private def cell100StepRound : Fin 24 → Fin 7 → Fin 7 → ℤ := ![![![626026258525105,312805244721976,151732240495940,17728651610034,211796520791640,-59872965438806,135900002844813],![312805244721976,626125823629513,76431949866549,-194193258030459,17724263905392,-119267855877027,-134859901840719],![151732240495940,76431949866549,361647364933555,20934697766944,175078821638511,184997390876309,339239130718583],![17728651610034,-194193258030459,20934697766944,699697185251240,350123876870225,525175197479589,504142728336434],![211796520791640,17724263905392,175078821638511,350123876870225,700615079146356,195981398365438,680109879768895],![-59872965438806,-119267855877027,184997390876309,525175197479589,195981398365438,711967854369799,514059444274593],![135900002844813,-134859901840719,339239130718583,504142728336434,680109879768895,514059444274593,1019122902483390]],![![562614687588785,280944120090587,140871287963835,25249303430357,189630372221030,-48545401081569,119150919642351],![280944120090587,562951260320949,71517139833337,-164721976434784,25225470529501,-96127258589758,-117242826663543],![140871287963835,71517139833337,333464699846400,15937054585495,160240952017718,170138201235681,314577742735592],![25249303430357,-164721976434784,15937054585495,634810589351337,317923441250588,475620175357339,461918950143060],![189630372221030,25225470529501,160240952017718,317923441250588,636498539734024,173625685359004,621298723728892],![-48545401081569,-96127258589758,170138201235681,475620175357339,173625685359004,649295045767724,471815071178606],![119150919642351,-117242826663543,314577742735592,461918950143060,621298723728892,471815071178606,935413663047051]],![![503495722497988,251330107706881,130523957720741,31682751319619,169084041190643,-38427112644305,103760124177433],![251330107706881,504182585142873,66830622888073,-137988177003342,31626460532112,-75442952214347,-101137215112752],![130523957720741,66830622888073,305886144102284,11031442766984,145810694783794,155665118027160,290633418338983],![31682751319619,-137988177003342,11031442766984,573525471516215,287533487909508,429279371820066,421839813075721],![169084041190643,31626460532112,145810694783794,287533487909508,575855864368461,152767634798558,565907542882870],![-38427112644305,-75442952214347,155665118027160,429279371820066,152767634798558,590032693967485,431696344677319],![103760124177433,-101137215112752,290633418338983,421839813075721,565907542882870,431696344677319,855834289697021]],![![448469651162545,223847583781112,120670050489652,37105256765154,150067563697801,-29432281392887,89649547849346],![223847583781112,449598515727065,62357921482603,-113816455180164,37004003251914,-57042302628656,-86450391012911],![120670050489652,62357921482603,279344422368148,6780286972615,131997787189091,141784840206671,267283133660679],![37105256765154,-113816455180164,6780286972615,516070365010021,259049241137549,386133719059342,383672443444500],![150067563697801,37004003251914,131997787189091,259049241137549,518930179140056,133855027085744,513603772339346],![-29432281392887,-57042302628656,141784840206671,386133719059342,133855027085744,534383073683137,393467249250334],![89649547849346,-86450391012911,267283133660679,383672443444500,513603772339346,393467249250334,779931198842419]],![![397335038974911,198382514417612,111289496179229,41591713014877,132493544320382,-21477573586267,76742484407635],![198382514417612,398978395516423,58086194463347,-92036929127034,41433684439978,-40759609629403,-73092886478494],![111289496179229,58086194463347,254168845298166,3027729103182,118967527004387,128661212974322,244960800312114],![41591713014877,-92036929127034,3027729103182,462573205735887,232541046440254,346158086880057,347758806640478],![132493544320382,41433684439978,118967527004387,232541046440254,465861395160750,116636888545380,464645904497227],![-21477573586267,-40759609629403,128661212974322,346158086880057,116636888545380,482483428711685,357468172020774],![76742484407635,-73092886478494,244960800312114,347758806640478,464645904497227,357468172020774,708398883913939]],![![349911289951943,174831650844208,102364653352951,45210621043842,116283688987637,-14486173608400,64969855026288],![174831650844208,352122376426824,54003932302509,-72495576605165,44985045682481,-26443066945877,-60983918462655],![102364653352951,54003932302509,230307854090032,-332517352188,106689144917321,116261723867150,223725291252986],![45210621043842,-72495576605165,-332517352188,412800423436980,207888749210073,309142995592893,314072010326417],![116283688987637,44985045682481,106689144917321,207888749210073,416427053986018,100917329104136,418928877879364],![-14486173608400,-26443066945877,116261723867150,309142995592893,100917329104136,434101373282864,323670301576506],![64969855026288,-60983918462655,223725291252986,314072010326417,418928877879364,323670301576506,641193865643385]],![![306010427426617,153083655414075,93876242697458,48030057841160,101359451975714,-8378458059547,54264700853094],![153083655414075,308815556146222,50097530356398,-55030529590796,47727674870196,-13931989869198,-50037395857377],![93876242697458,50097530356398,207732362069902,-3310502808584,95145071917121,104567243535630,203550282521653],![48030057841160,-55030529590796,-3310502808584,366539683122973,184981724359866,274884781491575,282496291649166],![101359451975714,47727674870196,95145071917121,184981724359866,370432857184293,86592920856755,376261994561471],![-8378458059547,-13931989869198,104567243535630,274884781491575,86592920856755,389019364347876,291956047324132],![54264700853094,-50037395857377,203550282521653,282496291649166,376261994561471,291956047324132,578102381519098]],![![265413262919890,133004646752187,85807732266852,50153193951884,87635160872470,-3043365822746,44549375852320],![133004646752187,268795128233050,46357139791997,-39420463256944,49766008743134,-3007313527938,-40139372440851],![85807732266852,46357139791997,186414808984245,-5918452290786,84318234325450,93558953431866,184407606689695],![50153193951884,-39420463256944,-5918452290786,323522174801471,163682673945965,243124918981877,252886870097600],![87635160872470,49766008743134,84318234325450,163682673945965,327644785548741,73530999701035,336414126819754],![-3043365822746,-3007313527938,93558953431866,243124918981877,73530999701035,346965958101601,262178730185612],![44549375852320,-40139372440851,184407606689695,252886870097600,336414126819754,262178730185612,518868071536853]],![![228081348090646,114584983353008,78140839814609,51550128729502,75079041267396,1501523506685,35802696263745],![114584983353008,232047582704904,42770087498189,-25700177420004,51072144564199,6295997591077,-31302577607416],![78140839814609,42770087498189,166331192513221,-8165005859505,74194978622874,83221393625008,166271004910889],![51550128729502,-25700177420004,-8165005859505,283736175138987,143982027206456,213858183284511,225225832003115],![75079041267396,51072144564199,74194978622874,143982027206456,288015447146240,61726567165714,299336154584260],![1501523506685,6295997591077,83221393625008,213858183284511,61726567165714,307922756994868,234318262632820],![35802696263745,-31302577607416,166271004910889,225225832003115,299336154584260,234318262632820,463419590528912]],![![193886629252129,97748682676980,70860926422668,52267487831412,63636677658671,5312270067557,27977802241695],![97748682676980,198424781022092,39327152260297,-13760101127459,51695067936566,14087997791862,-23468864227873],![70860926422668,39327152260297,147456925603721,-10057358442783,64760177522737,73537759896530,149117213246458],![52267487831412,-13760101127459,-10057358442783,247029988702845,125799846263402,186939566432405,199429282293438],![63636677658671,51695067936566,64760177522737,125799846263402,251401996999196,51107119929923,264888106884080],![5312270067557,14087997791862,73537759896530,186939566432405,51107119929923,271732240874347,208288657678184],![27977802241695,-23468864227873,149117213246458,199429282293438,264888106884080,208288657678184,411598093728439]],![![162709403971712,82425138224243,63950984935424,52340953001927,53255474015213,8436794090775,21031450378973],![82425138224243,167789812105320,36017206635434,-3506041822093,51672722091236,20463268654263,-16587062898311],![63950984935424,36017206635434,129771462603347,-11602613461348,56002170239333,64494434970288,132923781915303],![52340953001927,-3506041822093,-11602613461348,213268548915427,109065455795978,162238874924972,175420283790461],![53255474015213,51672722091236,56002170239333,109065455795978,217674772055817,41606105305794,232939107879657],![8436794090775,20463268654263,64494434970288,162238874924972,41606105305794,238251979900847,184010682965955],![21031450378973,-16587062898311,132923781915303,175420283790461,232939107879657,184010682965955,363254683518878]],![![134444705249047,68551258704445,57396195994235,51802880720402,43889167448469,10919232291569,14925530217540],![68551258704445,140019484576087,32830179492450,5147118234758,51040272670688,25508808510255,-10611010852097],![57396195994235,32830179492450,113255042299268,-12805699039004,47909829612442,56078350075350,117670151160001],![51802880720402,5147118234758,-12805699039004,182328415964607,93713274396707,139636138013417,153128709884927],![43889167448469,51040272670688,47909829612442,93713274396707,186714780667690,33163471880829,203369301141091],![10919232291569,25508808510255,56078350075350,139636138013417,33163471880829,207350068627947,161411713572549],![14925530217540,-10611010852097,117670151160001,153128709884927,203369301141091,161411713572549,318254064312424]],![![108998180755172,56069534551910,51181595348295,50682022311151,35496578754282,12800147816914,9626455685646],![56069534551910,115000872807453,29757334131288,12276498539621,49829851851660,29303250409081,-5498506120598],![51181595348295,29757334131288,97889261040208,-13673508960551,40472383299190,48276808084094,103337097046231],![50682022311151,12276498539621,-13673508960551,154096529403950,79683359387691,119021614386930,132491116046838],![35496578754282,49829851851660,40472383299190,79683359387691,158413705688772,25722475988912,176070432769921],![12800147816914,29303250409081,48276808084094,119021614386930,25722475988912,178905113913479,140425820970348],![9626455685646,-5498506120598,103337097046231,132491116046838,176070432769921,140425820970348,276474525973096]],![![86285904968204,44927885485881,45293331670280,49000722489581,28039746319302,14115179436935,5104193846081],![44927885485881,92632348427697,26788941524115,17948339147020,48066986338196,31916569065509,-1212989031701],![45293331670280,26788941524115,83658128040382,-14208544797803,33681451256601,41079325070590,89906650949395],![49000722489581,17948339147020,-14208544797803,128473707444743,66922530720635,100297059486142,113450069097875],![28039746319302,48066986338196,33681451256601,66922530720635,132674660745292,19235138652731,150942589916434],![14115179436935,31916569065509,41079325070590,100297059486142,19235138652731,152807201134069,120992931827789],![5104193846081,-1212989031701,89906650949395,113450069097875,150942589916434,120992931827789,237803969581782]],![![66234998722326,35080205722384,39717725975361,46778284504401,21485589029011,14896743951042,1332786955236],![35080205722384,72822568116177,23916946349599,22221701761467,45775290973777,33411354215886,2278693757993],![39717725975361,23916946349599,70546906065072,-14413639202276,27528661889144,34475476861417,77361949787004],![46778284504401,22221701761467,-14413639202276,105369760144821,55381678595234,83372234569164,95953598050981],![21485589029011,45775290973777,27528661889144,55381678595234,109409469138743,13656974145732,127895019550862],![14896743951042,33411354215886,34475476861417,83372234569164,13656974145732,128955059133028,103058265525090],![1332786955236,2278693757993,77361949787004,95953598050981,127895019550862,103058265525090,202141806007562]],![![48782619302743,26485315983940,34441758785104,44029190205190,15804837680141,15173401001597,-1709853881911],![26485315983940,55489940371147,21132784536467,25146999189214,42973488916956,33842867463721,5005135141686],![34441758785104,21132784536467,58542597462617,-14291717963192,22007462800884,28456467032358,65688241168013],![44029190205190,25146999189214,-14291717963192,84704783724160,45017066647633,68165987948374,79955789439684],![15804837680141,42973488916956,22007462800884,45017066647633,88538902600411,8946926414370,106845448285586],![15173401001597,33842867463721,28456467032358,68165987948374,8946926414370,107256404370650,86572891237222],![-1709853881911,5005135141686,65688241168013,79955789439684,106845448285586,86572891237222,169398142732223]],![![33873510058901,19106374994533,29452144725512,40764011301314,10971016849903,14970452935758,-4043092771415],![19106374994533,40560851827541,18428393444999,26767613060758,39676948058018,33259439451433,6991620795909],![29452144725512,18428393444999,47633893241909,-13843070894432,17111911880440,23014192113529,54871663464738],![40764011301314,26767613060758,-13843070894432,66410097567532,35790288128184,54606850412676,65416405564479],![10971016849903,39676948058018,17111911880440,35790288128184,69993600258771,5071218117174,87720329591002],![14970452935758,33259439451433,23014192113529,54606850412676,5071218117174,87629254061040,71493581502353],![-4043092771415,6991620795909,54871663464738,65416405564479,87720329591002,71493581502353,139493338774219]],![![21464294896466,12912028782175,24737154480773,36989905626761,6962461525849,14310377856480,-5682070655297],![12912028782175,27971718937302,15796612411625,27119893455911,35898650050215,31704337345965,8259951043915],![24737154480773,15796612411625,37810647825954,-13068879069979,12836893623727,18141248377080,44899790979818],![36989905626761,27119893455911,-13068879069979,50423741578721,27665607903136,42628517929293,52299232371414],![6962461525849,35898650050215,12836893623727,27665607903136,53710787510841,1996728521912,70452554076495],![14310377856480,31704337345965,18141248377080,42628517929293,1996728521912,69996536278695,57780728919828],![-5682070655297,8259951043915,44899790979818,52299232371414,70452554076495,57780728919828,112356978686952]],![![11517578198953,7874294445298,20284647849856,32710602642841,3759760934140,13212844142803,-6639545318976],![7874294445298,17665860161784,13229929518761,26233830336328,31647684342926,29214382007519,8828468555085],![20284647849856,13229929518761,29064906786785,-11968433509689,9178898957515,13831726421157,35761274867548],![32710602642841,26233830336328,-11968433509689,36695078521243,20613775804157,32175111988939,40573897699046],![3759760934140,31647684342926,9178898957515,20613775804157,39637380966718,-302695867177,54983226282669],![13212844142803,29214382007519,13831726421157,32175111988939,-302695867177,54292120039142,45400678315372],![-6639545318976,8828468555085,35761274867548,40573897699046,54983226282669,45400678315372,87927456041166]],![![4006469803238,3970209920361,16083443423841,27926452922539,1347526842516,11694889314549,-6924706278662],![3970209920361,9595240918290,10721963566716,24133185845777,26931279470969,25821704418046,8712797623406],![16083443423841,10721963566716,21389804106721,-10540829229985,6134716038170,10080029025681,27445776071308],![27926452922539,24133185845777,-10540829229985,25180030538293,14607604919237,23195309312094,30213540273436],![1347526842516,26931279470969,6134716038170,14607604919237,27726457377751,-1851672450312,41259116955059],![11694889314549,25821704418046,10080029025681,23195309312094,-1851672450312,40454474204612,34322896487035],![-6924706278662,8712797623406,27445776071308,30213540273436,41259116955059,34322896487035,66151689831804]],![![-1089192080910,1180298981110,12122261509423,22634389287241,-287221953610,9771024615250,-6544276873596],![1180298981110,3718650027630,8266142343878,20835657142735,21753232745761,21552901205634,7925378785559],![12122261509423,8266142343878,14780305720961,-8784063955508,3702467320395,6881772997960,19944535182025],![22634389287241,20835657142735,-8784063955508,15843975003809,9624869522158,15645978293554,21196686995232],![-287221953610,21753232745761,3702467320395,9624869522158,17939105296026,-2670047205005,29234243245554],![9771024615250,21552901205634,6881772997960,15645978293554,-2670047205005,28430503529560,24522192060351],![-6544276873596,7925378785559,19944535182025,21196686995232,29234243245554,24522192060351,46985529202505]],![![-3780842708336,-510818172012,8390739581899,16828592346908,-1154083669215,7453628232984,-5501926677377],![-510818172012,2403420007,5856618108272,16353598884469,16115399099847,16430592269386,6476079295016],![8390739581899,5856618108272,9232771384484,-6695588820400,1881018617969,4233237351835,13249894205364],![16828592346908,16353598884469,-6695588820400,8659453895515,5646485187913,9489549518662,13505838716158],![-1154083669215,16115399099847,1881018617969,5646485187913,10242990719754,-2774908457578,18868505661893],![7453628232984,16430592269386,4233237351835,9489549518662,-2774908457578,18172756574309,15977109079099],![-5501926677377,6476079295016,13249894205364,13505838716158,18868505661893,15977109079099,30392832797719]],![![-4072407139709,-1114929589159,4878520452925,10499927621650,-1259892272644,4752788271005,-3798562513713],![-1114929589159,-1580886708091,3487864281121,10694063623140,10017186906231,10472897795097,4372396211366],![4878520452925,3487864281121,4745110944036,-4272126623630,670084453956,2131546254572,7354858125183],![10499927621650,10694063623140,-4272126623630,3606703352696,2656710734764,4694441942154,7127098218464],![-1259892272644,10017186906231,670084453956,2656710734764,4612550785461,-2180355808728,10127207910564],![4752788271005,10472897795097,2131546254572,4694441942154,-2180355808728,9639989840753,8669582968808],![-3798562513713,4372396211366,7354858125183,7127098218464,10127207910564,8669582968808,16344610428352]],![![-1960464782429,-640269138060,1575793271474,3636653881299,-608818392336,1676729948341,-1432643449723],![-640269138060,-1051881338682,1154715498668,3859059836644,3455828298241,3694012501215,1619226445819],![1575793271474,1154715498668,1316718297545,-1509726507295,70287959164,574612960290,2254053181795],![3636653881299,3859059836644,-1509726507295,673587487568,643442095018,1235222787239,2051284803351],![-608818392336,3455828298241,70287959164,643442095018,1028721965402,-897151768084,2981839722315],![1676729948341,3694012501215,574612960290,1235222787239,-897151768084,2797194224416,2586113989262],![-1432643449723,1619226445819,2254053181795,2051284803351,2981839722315,2586113989262,4820301497462]]]

private theorem cell100StepRound0_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (0 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 24) * (cell100.path (0 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (0 : Fin 24) * (cell100.path (0 : Fin 24)).matrix K a b) ≤ (cell100StepRound (0 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound1_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (1 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 24) * (cell100.path (1 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (1 : Fin 24) * (cell100.path (1 : Fin 24)).matrix K a b) ≤ (cell100StepRound (1 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound2_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (2 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 24) * (cell100.path (2 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (2 : Fin 24) * (cell100.path (2 : Fin 24)).matrix K a b) ≤ (cell100StepRound (2 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound3_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (3 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 24) * (cell100.path (3 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (3 : Fin 24) * (cell100.path (3 : Fin 24)).matrix K a b) ≤ (cell100StepRound (3 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound4_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (4 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 24) * (cell100.path (4 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (4 : Fin 24) * (cell100.path (4 : Fin 24)).matrix K a b) ≤ (cell100StepRound (4 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound5_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (5 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 24) * (cell100.path (5 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (5 : Fin 24) * (cell100.path (5 : Fin 24)).matrix K a b) ≤ (cell100StepRound (5 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound6_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (6 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 24) * (cell100.path (6 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (6 : Fin 24) * (cell100.path (6 : Fin 24)).matrix K a b) ≤ (cell100StepRound (6 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound7_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (7 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 24) * (cell100.path (7 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (7 : Fin 24) * (cell100.path (7 : Fin 24)).matrix K a b) ≤ (cell100StepRound (7 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound8_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (8 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 24) * (cell100.path (8 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (8 : Fin 24) * (cell100.path (8 : Fin 24)).matrix K a b) ≤ (cell100StepRound (8 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound9_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (9 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 24) * (cell100.path (9 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (9 : Fin 24) * (cell100.path (9 : Fin 24)).matrix K a b) ≤ (cell100StepRound (9 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound10_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (10 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 24) * (cell100.path (10 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (10 : Fin 24) * (cell100.path (10 : Fin 24)).matrix K a b) ≤ (cell100StepRound (10 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound11_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (11 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 24) * (cell100.path (11 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (11 : Fin 24) * (cell100.path (11 : Fin 24)).matrix K a b) ≤ (cell100StepRound (11 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound12_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (12 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 24) * (cell100.path (12 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (12 : Fin 24) * (cell100.path (12 : Fin 24)).matrix K a b) ≤ (cell100StepRound (12 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound13_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (13 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 24) * (cell100.path (13 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (13 : Fin 24) * (cell100.path (13 : Fin 24)).matrix K a b) ≤ (cell100StepRound (13 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound14_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (14 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (14 : Fin 24) * (cell100.path (14 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (14 : Fin 24) * (cell100.path (14 : Fin 24)).matrix K a b) ≤ (cell100StepRound (14 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound15_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (15 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (15 : Fin 24) * (cell100.path (15 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (15 : Fin 24) * (cell100.path (15 : Fin 24)).matrix K a b) ≤ (cell100StepRound (15 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound16_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (16 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (16 : Fin 24) * (cell100.path (16 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (16 : Fin 24) * (cell100.path (16 : Fin 24)).matrix K a b) ≤ (cell100StepRound (16 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound17_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (17 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (17 : Fin 24) * (cell100.path (17 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (17 : Fin 24) * (cell100.path (17 : Fin 24)).matrix K a b) ≤ (cell100StepRound (17 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound18_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (18 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (18 : Fin 24) * (cell100.path (18 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (18 : Fin 24) * (cell100.path (18 : Fin 24)).matrix K a b) ≤ (cell100StepRound (18 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound19_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (19 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (19 : Fin 24) * (cell100.path (19 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (19 : Fin 24) * (cell100.path (19 : Fin 24)).matrix K a b) ≤ (cell100StepRound (19 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound20_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (20 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (20 : Fin 24) * (cell100.path (20 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (20 : Fin 24) * (cell100.path (20 : Fin 24)).matrix K a b) ≤ (cell100StepRound (20 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound21_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (21 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (21 : Fin 24) * (cell100.path (21 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (21 : Fin 24) * (cell100.path (21 : Fin 24)).matrix K a b) ≤ (cell100StepRound (21 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound22_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (22 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (22 : Fin 24) * (cell100.path (22 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (22 : Fin 24) * (cell100.path (22 : Fin 24)).matrix K a b) ≤ (cell100StepRound (22 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100StepRound23_valid :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound (23 : Fin 24) a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator (23 : Fin 24) * (cell100.path (23 : Fin 24)).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator (23 : Fin 24) * (cell100.path (23 : Fin 24)).matrix K a b) ≤ (cell100StepRound (23 : Fin 24) a b : ℚ) + 1 := by
  decide +kernel

private theorem cell100Step_valid (i : Fin 24) :
    ∀ (a b : Fin 7), a≤b → (cell100StepRound i a b : ℚ) ≤ 1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell100.path i).matrix K a b) ∧
    1000 * transverseScale * (TransverseTaylorCell.weightNumerator i * (cell100.path i).matrix K a b) ≤ (cell100StepRound i a b : ℚ) + 1 := by
  fin_cases i
  · exact cell100StepRound0_valid
  · exact cell100StepRound1_valid
  · exact cell100StepRound2_valid
  · exact cell100StepRound3_valid
  · exact cell100StepRound4_valid
  · exact cell100StepRound5_valid
  · exact cell100StepRound6_valid
  · exact cell100StepRound7_valid
  · exact cell100StepRound8_valid
  · exact cell100StepRound9_valid
  · exact cell100StepRound10_valid
  · exact cell100StepRound11_valid
  · exact cell100StepRound12_valid
  · exact cell100StepRound13_valid
  · exact cell100StepRound14_valid
  · exact cell100StepRound15_valid
  · exact cell100StepRound16_valid
  · exact cell100StepRound17_valid
  · exact cell100StepRound18_valid
  · exact cell100StepRound19_valid
  · exact cell100StepRound20_valid
  · exact cell100StepRound21_valid
  · exact cell100StepRound22_valid
  · exact cell100StepRound23_valid

private theorem cell100Step_bounds : ∀ (a b : Fin 7), a≤b →
    1000 * ((cell100.rounded a b : ℚ) - 1) ≤ (∑ i : Fin 24, (cell100StepRound i a b : ℚ)) ∧
    (∑ i : Fin 24, (cell100StepRound i a b : ℚ)) + 24 ≤ 1000 * ((cell100.rounded a b : ℚ) + 1) := by
  decide +kernel

private theorem cell100_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*cell100.matrix K 0 b-(cell100.rounded 0 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell100Step_bounds 0 b hb
  exact transverse_round_of_weighted_steps cell100 K 0 b (fun i => cell100StepRound i 0 b)
    (fun i => cell100Step_valid i 0 b hb) hRound.1 hRound.2

private theorem cell100_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*cell100.matrix K 1 b-(cell100.rounded 1 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell100Step_bounds 1 b hb
  exact transverse_round_of_weighted_steps cell100 K 1 b (fun i => cell100StepRound i 1 b)
    (fun i => cell100Step_valid i 1 b hb) hRound.1 hRound.2

private theorem cell100_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*cell100.matrix K 2 b-(cell100.rounded 2 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell100Step_bounds 2 b hb
  exact transverse_round_of_weighted_steps cell100 K 2 b (fun i => cell100StepRound i 2 b)
    (fun i => cell100Step_valid i 2 b hb) hRound.1 hRound.2

private theorem cell100_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*cell100.matrix K 3 b-(cell100.rounded 3 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell100Step_bounds 3 b hb
  exact transverse_round_of_weighted_steps cell100 K 3 b (fun i => cell100StepRound i 3 b)
    (fun i => cell100Step_valid i 3 b hb) hRound.1 hRound.2

private theorem cell100_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*cell100.matrix K 4 b-(cell100.rounded 4 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell100Step_bounds 4 b hb
  exact transverse_round_of_weighted_steps cell100 K 4 b (fun i => cell100StepRound i 4 b)
    (fun i => cell100Step_valid i 4 b hb) hRound.1 hRound.2

private theorem cell100_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*cell100.matrix K 5 b-(cell100.rounded 5 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell100Step_bounds 5 b hb
  exact transverse_round_of_weighted_steps cell100 K 5 b (fun i => cell100StepRound i 5 b)
    (fun i => cell100Step_valid i 5 b hb) hRound.1 hRound.2

private theorem cell100_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*cell100.matrix K 6 b-(cell100.rounded 6 b:ℚ)|≤1 := by
  intro b hb
  have hRound := cell100Step_bounds 6 b hb
  exact transverse_round_of_weighted_steps cell100 K 6 b (fun i => cell100StepRound i 6 b)
    (fun i => cell100Step_valid i 6 b hb) hRound.1 hRound.2

private theorem cell100_valid : (cell100).ShiftValid P K 0 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact path100_0_valid
    · exact path100_1_valid
    · exact path100_2_valid
    · exact path100_3_valid
    · exact path100_4_valid
    · exact path100_5_valid
    · exact path100_6_valid
    · exact path100_7_valid
    · exact path100_8_valid
    · exact path100_9_valid
    · exact path100_10_valid
    · exact path100_11_valid
    · exact path100_12_valid
    · exact path100_13_valid
    · exact path100_14_valid
    · exact path100_15_valid
    · exact path100_16_valid
    · exact path100_17_valid
    · exact path100_18_valid
    · exact path100_19_valid
    · exact path100_20_valid
    · exact path100_21_valid
    · exact path100_22_valid
    · exact path100_23_valid
  · decide +kernel
  · decide +kernel
  · intro a
    fin_cases a
    · exact cell100_round0
    · exact cell100_round1
    · exact cell100_round2
    · exact cell100_round3
    · exact cell100_round4
    · exact cell100_round5
    · exact cell100_round6
  · decide +kernel

private def spatial100 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial100_matches : ∀ a b, spatial100 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 100) M) D a b := by
  decide +kernel

private theorem cell100_path_matches : ∀ (j : Fin 24) (r : Fin 7) (l : Fin 3),
    ((cell100).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial100 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed100_slack : SeedSlack 100 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial100 a b).Contains (Y a b) := by
    rw [spatial100_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell100) (P:=P) (K:=K)
    (by norm_num) cell100_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell100_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((24:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((24:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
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
      if ((375 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    tripleDeficit p k (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)-((0:ℚ):ℝ)≤tripleDeficit p k Y := by
  intro hp0 hp1 hk0 hk1 hb hm hd hSeed
  have hp : P.Contains p := ⟨hp0,hp1⟩
  have hk : K.Contains k := ⟨hk0,hk1⟩
  have hmean : M.Contains (averageOffDiagonal Y) := ⟨le_of_eq hm.symm,le_of_eq hm⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 100 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 100) Y).mp hSeed
    exact seed100_slack hp hk hs hmean hd hb

#print axioms solution
