-- Prove2me | solution 1 for Hlawka398.hess
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T15:56:53.959343+00:00
-- url     : https://prove2.me/submissions/520cc24b-5744-4b3e-a769-e4dc5468a8e0

import Theorems.hex_18.hex_51.Thm_Hlawka398_h0
import Theorems.hex_a4.hex_39.Thm_Hlawka398_h1
import Theorems.hex_b8.hex_7e.Thm_Hlawka398_h2
import Theorems.hex_b8.hex_51.Thm_Hlawka398_h3
import Theorems.hex_1e.hex_46.Thm_Hlawka398_h4
import Theorems.hex_0a.hex_a9.Thm_Hlawka398_h5
import Theorems.hex_f2.hex_2b.Thm_Hlawka398_h6
import Theorems.hex_c1.hex_fa.Thm_Hlawka398_h7
import Theorems.hex_b9.hex_7f.Thm_Hlawka398_h8
import Theorems.hex_40.hex_c5.Thm_Hlawka398_h9
import Theorems.hex_08.hex_cb.Thm_Hlawka398_h10
import Theorems.hex_df.hex_4b.Thm_Hlawka398_h11
import Theorems.hex_eb.hex_33.Thm_Hlawka398_h12
import Theorems.hex_0b.hex_9e.Thm_Hlawka398_h13
import Theorems.hex_a1.hex_91.Thm_Hlawka398_h14
import Theorems.hex_39.hex_c1.Thm_Hlawka398_h15
import Theorems.hex_14.hex_b2.Thm_Hlawka398_h16
import Theorems.hex_a1.hex_1b.Thm_Hlawka398_h17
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
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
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

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem taylor_lower_of_derivatives {f df ddf : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m≤ddf t) :
    f 0+df 0+m/2≤f 1 := by
  let g := fun t : ℝ => f t-(f 0+df 0*t+(m/2)*t^2)
  let dg := fun t : ℝ => df t-df 0-m*t
  have hZero : (0:ℝ)∈Icc 0 1 := by norm_num
  have hOne : (1:ℝ)∈Icc 0 1 := by norm_num
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t-m) t := by
    have H := (((h₂ t ht).sub_const (df 0)).sub ((hasDerivAt_id t).const_mul m))
    convert H using 1 <;> first | rfl | (funext x; rfl) | simp
  have mono₁ : MonotoneOn dg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(step₁ t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hm t (interior_subset ht))
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have linear := ((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)
    have quadratic := ((hasDerivAt_id t).pow 2).const_mul (m/2)
    convert (h₁ t ht).sub (linear.add quadratic) using 1 <;>
      first | rfl | simp [dg]; ring
  have mono₂ : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(step₂ t ht').deriv]
    have H := mono₁ hZero ht' ht'.1
    simpa only [dg,sub_self,mul_zero,sub_zero] using H
  have H := mono₂ hZero hOne zero_le_one
  simpa only [g,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_self,
    mul_one,one_pow,sub_nonneg] using H

theorem taylor_lower_of_linear_curvature {f df ddf : ℝ → ℝ} {m c : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m-c*t≤ddf t) :
    f 0+df 0+m/2-c/6≤f 1 := by
  let g := fun t : ℝ => f t+(c/6)*t^3
  let dg := fun t : ℝ => df t+(c/2)*t^2
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have H := (h₁ t ht).add (((hasDerivAt_id t).pow 3).const_mul (c/6))
    convert H using 1 <;> first | rfl | (norm_num [dg]; ring)
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t+c*t) t := by
    have H := (h₂ t ht).add (((hasDerivAt_id t).pow 2).const_mul (c/2))
    convert H using 1 <;> first | rfl | (norm_num; ring)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : m≤ddf t+c*t := by
    linarith only [hm t ht]
  have H := taylor_lower_of_derivatives step₁ step₂ bound
  norm_num [g,dg] at H
  linarith only [H]


end HlawkaSchatten.Threshold

end


section

/- The cyclic-vector norm identities and permutation average are adapted from
   Ezzeri Esa, bwdaugherty and Yuxuan Xu's Apache-2.0 Hlawka-Schatten proofs. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set
open scoped BigOperators

set_option autoImplicit false

namespace HlawkaSchatten.MiddlePrimal

/-- The first cyclic witness vector `(-t, 1, 1)`. -/
def conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) : Triple :=
  fun j i ↦ X (e j) (e i)

noncomputable def averageDiagonal (X : Triple) : ℝ := (X 0 0 + X 1 1 + X 2 2) / 3

/-- The average off-diagonal entry of a triple. -/
noncomputable def averageOffDiagonal (X : Triple) : ℝ :=
  (X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) / 6

/-- The orbit average is constant on diagonal and off-diagonal entries. -/
def ClosedCyclicBox (ell u v w : ℝ) (X : Triple) : Prop :=
  ∀ i j, if i=j then -u≤X i j ∧ X i j≤ -ell else v≤X i j ∧ X i j≤w

def TransverseDirection (Z : Triple) : Prop :=
  averageDiagonal Z=0 ∧ averageOffDiagonal Z=0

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

def TransverseCell.block (c : TransverseCell) (r : Fin 7) := blockIntervals c.bounds r

def TransverseCell.crossGainRange (c : TransverseCell) (K : RatInterval) (r : Fin 7) (j : Fin 3) :
    RatInterval := (blockGainLit K r).mulNonneg ((c.powers r).gainRange (c.block r) j)

def TransverseCell.rationalGain (c : TransverseCell) (K : RatInterval) (r : Fin 7) (j : Fin 3) : ℚ :=
  let W := c.crossGainRange K r j
  if negativeBlock r then W.hi else W.lo

def TransverseCell.part (c : TransverseCell) (K : RatInterval) (r : Fin 7) (j : Fin 3) :
    Fin 7 → Fin 7 → ℚ :=
  let l := c.block r (crossFirst j)
  let h := c.block r (crossSecond j)
  crossMatrix (negativeBlock r) (midpoint l) (midpoint h) (radius l) (radius h)
    (c.eps r j) (c.rationalGain K r j) (blockRowForm r (crossFirst j)) (blockRowForm r (crossSecond j))

def TransverseCell.matrix (c : TransverseCell) (K : RatInterval) (i j : Fin 7) : ℚ :=
  ∑ r,∑ l,c.part K r l i j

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

theorem TransverseCell.sound {c : TransverseCell} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ i j,(c.bounds i j).Contains (Y i j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    0≤deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hP₀ : 0<P.lo := (by norm_num : (0:ℚ)<2).trans hc.1
  let x := transverseCoordinates Z
  have E (r : Fin 7) (j : Fin 3) : quadratic (fun a b => (c.part K r j a b:ℝ)) x ≤
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    let v := blockRows Y r
    have hV (i : Fin 3) : ((c.block r) i).Contains (v i) := blockIntervals_contains hY r i
    have hMag := blockGain_contains hk r
    have hMag₀ := blockGain_positive hc.2.1 r
    have hG := BlockPowers.gain_contains (b:=c.powers r) (hc.2.2.1 r) hV hp hP₀ j
    have hG₀ := BlockPowers.gain_lo_nonneg (hc.2.2.1 r) j
    have hW : (c.crossGainRange K r j).Contains (blockGain k r * crossGain p v j) :=
      RatInterval.contains_mulNonneg hMag hG hMag₀ hG₀
    have hW₀ : (0:ℚ) ≤ (c.crossGainRange K r j).lo := mul_nonneg hMag₀ hG₀
    have hWlo : (0:ℝ) ≤ (c.crossGainRange K r j).lo := by exact_mod_cast hW₀
    have hB₀ : 0≤c.rationalGain K r j := by
      unfold TransverseCell.rationalGain
      split_ifs
      · have : (0:ℝ)≤(c.crossGainRange K r j).hi := hWlo.trans (hW.1.trans hW.2)
        exact_mod_cast this
      · exact hW₀
    have step := crossMatrix_lower_bound
      (negative:=negativeBlock r) (ε:=c.eps r j) (bound:=c.rationalGain K r j)
      (gain:=blockGain k r*crossGain p v j) (blockRowForm r (crossFirst j))
      (blockRowForm r (crossSecond j)) x (in_radius (hV (crossFirst j))) (in_radius (hV (crossSecond j)))
      (hc.2.2.2.1 r j).1 (hc.2.2.2.1 r j).2 (hWlo.trans hW.1) hB₀ (by
        unfold TransverseCell.rationalGain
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
    unfold TransverseCell.matrix
    push_cast
    rw [quadratic_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [quadratic_sum]
  have hRounded := integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
    (M:=fun i j => (c.matrix K i j:ℝ)) (by norm_num [transverseScale]) c.rounded
    hc.2.2.2.2.1 (fun i j => by exact_mod_cast hc.2.2.2.2.2.1 i j) hc.2.2.2.2.2.2 x
  rw [hMatrix] at hRounded
  rw [hDef]
  exact mul_nonneg (by linarith only [hp₂]) (hRounded.trans
    (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => E r j))


end HlawkaSchatten.MiddlePrimal

end


section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem normHessian_permute (p : ℝ) (x z : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3)) :
    normHessian p (x ∘ e) (z ∘ e)=normHessian p x z := by
  have hs : powerSum p (x ∘ e)=powerSum p x :=
    Equiv.sum_comp e (fun i => |x i|^p)
  have hp : powerPair p (x ∘ e) (z ∘ e)=powerPair p x z :=
    Equiv.sum_comp e (fun i => |x i|^(p-2)*x i*z i)
  have hr : radialCoefficient p (x ∘ e) (z ∘ e)=radialCoefficient p x z := by
    simp only [radialCoefficient,hp,hs]
  have he (a : ℝ) : powerResidual p (x ∘ e) (z ∘ e) a=powerResidual p x z a :=
    Equiv.sum_comp e (fun i => |x i|^(p-2)*(z i-a*x i)^2)
  simp only [normHessian,hs,hr,he]

private theorem total_conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) :
    totalTriple (conjugate e X)=totalTriple X ∘ e := by
  ext i
  change (∑ j, X (e j) (e i))=∑ j,X j (e i)
  exact Equiv.sum_comp e (fun j => X j (e i))

private theorem pair_conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) (i : Fin 3) :
    pairTriple (conjugate e X) i=pairTriple X (e i) ∘ e := by
  have hp (Y : Triple) (j : Fin 3) : pairTriple Y j=totalTriple Y-Y j := by
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq]
    fin_cases j
    · change Y 1+Y 2=Y 0+Y 1+Y 2-Y 0; abel
    · change Y 0+Y 2=Y 0+Y 1+Y 2-Y 1; abel
    · change Y 0+Y 1=Y 0+Y 1+Y 2-Y 2; abel
  rw [hp,hp,total_conjugate]
  rfl

theorem deficitHessian_conjugate (p K : ℝ) (e : Equiv.Perm (Fin 3)) (X Z : Triple) :
    deficitHessian p K (conjugate e X) (conjugate e Z)=deficitHessian p K X Z := by
  have hRows (i : Fin 3) : normHessian p (conjugate e X i) (conjugate e Z i)=
      normHessian p (X (e i)) (Z (e i)) := normHessian_permute p _ _ e
  simp only [deficitHessian,hRows,total_conjugate,pair_conjugate,normHessian_permute]
  rw [Equiv.sum_comp e (fun i => normHessian p (X i) (Z i)),
    Equiv.sum_comp e (fun i => normHessian p (pairTriple X i) (pairTriple Z i))]

theorem transverse_conjugate (e : Equiv.Perm (Fin 3)) {Z : Triple} (hZ : TransverseDirection Z) :
    TransverseDirection (conjugate e Z) := by
  have hd (R : Triple) : averageDiagonal R=(∑ j,R j j)/3 := by
    simp only [averageDiagonal,Fin.sum_univ_three]
  have ho (R : Triple) : averageOffDiagonal R=(∑ j,∑ i,if j=i then (0:ℝ) else R j i)/6 := by
    simp only [averageOffDiagonal,Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
    ring
  refine ⟨?_,?_⟩
  · rw [hd]
    change (∑ j,Z (e j) (e j))/3=0
    rw [Equiv.sum_comp e (fun j => Z j j),←hd]
    exact hZ.1
  · rw [ho]
    have hsum : (∑ j,∑ i,if j=i then (0:ℝ) else conjugate e Z j i)=
        ∑ j,∑ i,if j=i then (0:ℝ) else Z j i := calc
      _ = ∑ j,∑ i,if e j=e i then (0:ℝ) else Z (e j) (e i) := by
        simp only [conjugate,e.injective.eq_iff]
      _ = ∑ j,∑ i,if e j=i then (0:ℝ) else Z (e j) i := by
        apply Finset.sum_congr rfl
        intro j _
        exact Equiv.sum_comp e (fun i => if e j=i then (0:ℝ) else Z (e j) i)
      _ = _ := Equiv.sum_comp e (fun j => ∑ i,if j=i then (0:ℝ) else Z j i)
    rw [hsum,←ho]
    exact hZ.2


end HlawkaSchatten.MiddlePrimal

end


section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000

def upperWideP : RatInterval := ⟨199/50,4⟩
def upperWideKRange : RatInterval := ⟨729/500,37/25⟩

abbrev UpperWideWindowBox (X : Triple) := ClosedCyclicBox (11/20) (133/200) (151/200) (22/25) X

def upperWideEntry (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-133/200,-11/20⟩ else ⟨151/200,22/25⟩

def upperWideHalfInterval (r : RatInterval) (b : Bool) : RatInterval :=
  if b then ⟨midpoint r,r.hi⟩ else ⟨r.lo,midpoint r⟩

def upperWideCellBounds (bits : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : RatInterval :=
  upperWideHalfInterval (upperWideEntry i j) (bits i j)

def decodedUpperWideCell (code : Fin 512) (i j : Fin 3) : Bool :=
  code.val.testBit (8-(i.val*3+j.val))

private def bitWeight (b : Bool) (w : ℕ) : ℕ := if b then w else 0

private theorem bitWeight_le (b : Bool) (w : ℕ) : bitWeight b w≤w := by
  cases b <;> simp [bitWeight]

def encodedUpperWideCell (bits : Fin 3 → Fin 3 → Bool) : Fin 512 :=
  ⟨bitWeight (bits 0 0) 256 + bitWeight (bits 0 1) 128 + bitWeight (bits 0 2) 64 +
    bitWeight (bits 1 0) 32 + bitWeight (bits 1 1) 16 + bitWeight (bits 1 2) 8 +
    bitWeight (bits 2 0) 4 + bitWeight (bits 2 1) 2 + bitWeight (bits 2 2) 1, by
      have h00 := bitWeight_le (bits 0 0) 256
      have h01 := bitWeight_le (bits 0 1) 128
      have h02 := bitWeight_le (bits 0 2) 64
      have h10 := bitWeight_le (bits 1 0) 32
      have h11 := bitWeight_le (bits 1 1) 16
      have h12 := bitWeight_le (bits 1 2) 8
      have h20 := bitWeight_le (bits 2 0) 4
      have h21 := bitWeight_le (bits 2 1) 2
      have h22 := bitWeight_le (bits 2 2) 1
      omega⟩

theorem decode_encodedUpperWideCell : ∀ bits, decodedUpperWideCell (encodedUpperWideCell bits)=bits := by
  decide +kernel

theorem upperWideBox_cell {Y : Triple} (hY : UpperWideWindowBox Y) :
    ∃ code : Fin 512, ∀ i j,(upperWideCellBounds (decodedUpperWideCell code) i j).Contains (Y i j) := by
  classical
  let b (i j : Fin 3) := decide ((midpoint (upperWideEntry i j):ℝ) ≤ Y i j)
  refine ⟨encodedUpperWideCell b,?_⟩
  rw [decode_encodedUpperWideCell]
  intro i j
  have hBox : (upperWideEntry i j).Contains (Y i j) := by
    have h := hY i j
    by_cases hdiag : i=j
    · simp only [upperWideEntry,hdiag,if_true,RatInterval.Contains,Rat.cast_div,Rat.cast_neg,
        Rat.cast_ofNat] at h ⊢
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · simp only [upperWideEntry,hdiag,if_false,RatInterval.Contains,Rat.cast_div,Rat.cast_neg,
        Rat.cast_ofNat] at h ⊢
      exact h
  unfold upperWideCellBounds upperWideHalfInterval b
  by_cases hh : (midpoint (upperWideEntry i j):ℝ) ≤ Y i j
  · simp only [hh,decide_true,if_true]
    exact ⟨hh,hBox.2⟩
  · simp only [hh,decide_false,Bool.false_eq_true,if_false]
    exact ⟨hBox.1,(lt_of_not_ge hh).le⟩

theorem upperWideBox_conjugate (e : Equiv.Perm (Fin 3)) {Y : Triple} (hY : UpperWideWindowBox Y) :
    UpperWideWindowBox (conjugate e Y) := by
  intro i j
  simpa only [conjugate,e.injective.eq_iff] using hY (e i) (e j)

theorem upperWideCell_conjugate (e : Equiv.Perm (Fin 3)) {code code' : Fin 512} {Y : Triple}
    (hY : ∀ i j,(upperWideCellBounds (decodedUpperWideCell code) i j).Contains (Y i j))
    (h : ∀ i j,decodedUpperWideCell code' i j = decodedUpperWideCell code (e i) (e j)) :
    ∀ i j,(upperWideCellBounds (decodedUpperWideCell code') i j).Contains (conjugate e Y i j) := by
  intro i j
  simpa only [upperWideCellBounds,upperWideEntry,e.injective.eq_iff,h,conjugate] using hY (e i) (e j)

theorem upperWideBox_hessian_of_cells (representative : Fin 104 → Fin 512)
    (cover : ∀ code : Fin 512, ∃ (i : Fin 104) (r : Fin 6),
      ∀ a b,decodedUpperWideCell (representative i) a b=
        decodedUpperWideCell code (permutation3 r a) (permutation3 r b))
    (verified : ∀ i, ∃ C : TransverseCell, C.Valid upperWideP upperWideKRange ∧
      C.bounds=upperWideCellBounds (decodedUpperWideCell (representative i)))
    {p k : ℝ} (hp : upperWideP.Contains p) (hk : upperWideKRange.Contains k)
    {Y Z : Triple} (hY : UpperWideWindowBox Y) (hZ : TransverseDirection Z) : 0≤deficitHessian p k Y Z := by
  obtain ⟨code,hC⟩ := upperWideBox_cell hY
  obtain ⟨i,r,hr⟩ := cover code
  obtain ⟨C,hv,he⟩ := verified i
  let e := permutation3 r
  have hM := upperWideCell_conjugate e hC hr
  have hY' := upperWideBox_conjugate e hY
  have hNZ := block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) hY'
  have H := TransverseCell.sound hv hp hk (by rw [he]; exact hM) hNZ (transverse_conjugate e hZ)
  rwa [deficitHessian_conjugate] at H


end HlawkaSchatten.MiddlePrimal

end


section

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 14000
set_option maxHeartbeats 20000000
set_option Elab.async false

def upperWideHessianRepresentative (i : Fin 104) : Fin 512 := Fin.ofNat _ (580581790142969355867696060617024666105321758836200633529120165279791740179083809650578022126274554095666769342602387262139343377268221138595379394381357582311415818216908602884791076542388845924142631391951380681319873752315493687641706464366195842148636532456400294734614676111872 >>> (9*i.val))

private def word (j : Fin 512) : ℕ := (18992298138058008951848918524016010829522781073484990256449065401508245628955984405129688472051693140463378125970629270822730448836581807125344027060153511958218706695488687872414417612022504255243302165620981380339330231548801674792063618577282761137677276769202946486819611871182986022851299156525439449220961043402076373288566433215053826528488915629657158834442624838685408193381920912638726753821083282816257238583847870749291795257287505189512740036652527115378753366615938957235525026150175963654578983951824988026192536716838530773507298308525144990682290254838944346397982542067402503010482287465618126495864956756587010559905212460418875620657360832961069192530856624056545892264312303550823457599980755285591966143441338338589992868162728128417133823553440492666189322448343304851193824561021337754956392646738098468674472306379439174999403548027612505378253356159760109834764179422774519573293719073236197948221620240472970945634962148391341455042376359749012372893987158398936017511189259976313291542961279480757841081648143653324054648607901609310508382867178708327380341389741277395039846475076275327504232072185339885092816804395038988217871881733512061987360010600554176862710645155258562545795512244960052080727967070504136043194374610714628819013341876750600467339703843818037114714096020841246911300688820830140723890770352152406529914570426680919571319654928228186491649527447690702529177773584018114127961173867163635206387332940488060281127124120664053956420826326140561480592925235886540406965270904762504330333914112 >>> (10*j.val)) % 1024

private theorem chosen_orbit : ∀ (code : Fin 512) (a b : Fin 3),
    let i : Fin 104 := Fin.ofNat _ (word code % 128)
    let e := permutation3 (Fin.ofNat _ (word code / 128))
    decodedUpperWideCell (upperWideHessianRepresentative i) a b = decodedUpperWideCell code (e a) (e b) := by
  decide +kernel

theorem upperWideHessianOrbitCover (code : Fin 512) : ∃ (i : Fin 104) (r : Fin 6),
    ∀ a b, decodedUpperWideCell (upperWideHessianRepresentative i) a b =
      decodedUpperWideCell code (permutation3 r a) (permutation3 r b) :=
  ⟨Fin.ofNat _ (word code % 128),Fin.ofNat _ (word code / 128),chosen_orbit code⟩


end HlawkaSchatten.MiddlePrimal

end


section

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4
private theorem windowEnvelopeRoot_mono {p b : ℝ} (hp : 0 < p) (hpb : p ≤ b)
    {q : ℝ} (hq : 0 ≤ q) : scalarEnvelopeRoot p q ≤ scalarEnvelopeRoot b q := by
  have hb : 0 < b := hp.trans_le hpb
  have hj := (Real.concaveOn_rpow (p := p/b) (by positivity) ((div_le_one hb).2 hpb)).2
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show q^(b:ℝ) ∈ Set.Ici 0 from Real.rpow_nonneg hq _)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul,mul_one,Real.one_rpow,← Real.rpow_mul hq] at hj
  have he : (b:ℝ)*(p/b)=p := by field_simp
  rw [he] at hj
  have hj' : (1+q^p)/2 ≤ ((1+q^(b:ℝ))/2)^(p/b) := by
    rw [show (1+q^p)/2 = (1/2:ℝ)+1/2*q^p by ring,
      show (1+q^(b:ℝ))/2 = (1/2:ℝ)+1/2*q^(b:ℝ) by ring]
    exact hj
  unfold scalarEnvelopeRoot
  have hh := Real.rpow_le_rpow (show 0 ≤ (1+q^p)/2 by positivity) hj' (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (show 0 ≤ (1+q^(b:ℝ))/2 by positivity)] at hh
  have ht : (p/b)*(1/p)=1/b := by field_simp
  rwa [ht] at hh


private theorem lp_mono_coordinatewise (p : ℝ) (hp : 0 ≤ p)
    (x y : Fin 3 → ℝ) (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : lpNorm p x ≤ lpNorm p y := by
  unfold lpNorm
  exact Real.rpow_le_rpow (by positivity)
    (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp)) (by positivity)

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff4

theorem upper_window_scalar_bounds (p : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ)) :
    (145913/100000 : ℝ) < cyclicConstant p ∧ scalarEnvelope p (623663/1000000 : ℝ) < (145913/100000 : ℝ) ∧
      (758787/1000000 : ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hpa : 1 < p := by linarith only [ha]
  have hpos : 0 < p := by linarith only [ha]
  have hcu : (3:ℝ)^(50/199 : ℝ) ≤ (2635783335711/2000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2635783335711/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3, 2, 1⟩ ⟨2635783335711, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hcmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : 0 < (199/50 : ℝ)) ha)
  rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num] at hcmono
  have hc : (3:ℝ)^(1/p) ≤ (2635783335711/2000000000000 : ℝ) := hcmono.trans hcu
  have hna : lpNorm (199/50 : ℝ) ![(2999/4000 : ℝ),1,1] ≤ (1235173879313/1000000000000 : ℝ) := by
    have h0 : (2999/4000 : ℝ)^(199/50 : ℝ) ≤ (3178100072647/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2999/4000:ℚ)) (y:=(3178100072647/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨2999, 2000, -1⟩ ⟨3178100072647, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (23178100072649/10000000000000 : ℝ)^(50/199 : ℝ) ≤ (1235173879313/1000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(23178100072649/10000000000000:ℚ)) (y:=(1235173879313/1000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨23178100072649, 20000000000000, 1⟩ ⟨1235173879313, 1000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2999/4000 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnb : (10001225368019/5000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![2,(1001/4000 : ℝ),(1001/4000 : ℝ)] := by
    have h0 : (2 : ℝ)^(4 : ℝ) ≥ (16 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1001/4000 : ℝ)^(4 : ℝ) ≥ (39218984531/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h2 : (1001/4000 : ℝ)^(4 : ℝ) ≥ (39218984531/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have hroot : (80039218984531/5000000000000 : ℝ)^(1/4 : ℝ) ≥ (10001225368019/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(80039218984531/5000000000000:ℚ)) (y:=(10001225368019/5000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨80039218984531, 80000000000000, 4⟩ ⟨10001225368019, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1001/4000 : ℝ))]
    linarith only [h0,h1,h2]
  have hA : cyclicA p (2999/4000 : ℝ) ≤ (1235173879313/1000000000000 : ℝ) := by
    rw [cyclicA_eq_norm (p := p) (t := (2999/4000 : ℝ)) (by norm_num)]
    exact (lpNorm_antitone_exponent_three (by norm_num) ha _).trans hna
  have hB : (10001225368019/5000000000000 : ℝ) ≤ cyclicB p (2999/4000 : ℝ) := by
    rw [cyclicB_eq_norm]
    apply le_trans hnb
    have harg : ![(2:ℝ),(1001/4000 : ℝ),(1001/4000 : ℝ)] = ![2,1-(2999/4000 : ℝ),1-(2999/4000 : ℝ)] := by
      ext j; fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons]
    rw [← harg]
    exact lpNorm_antitone_exponent_three hpa.le hb _
  have hK := cyclicConstant_lower_from_bounds hpa
    (show (2999/4000 : ℝ) ∈ Set.Icc (1/2:ℝ) 2 by norm_num) (by norm_num : (1/2:ℝ) ≤ (145913/100000 : ℝ))
    hA hc hB (by norm_num)
  have hd := mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (758787/1000000 : ℝ))
  have hqpower : (623663/1000000 : ℝ)^(4 : ℝ) ≤ (189108012757/1250000000000 : ℝ) := by
    exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
  have hqroot : (1439108012757/2500000000000 : ℝ)^(1/4 : ℝ) ≤ (8710404943231/10000000000000 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1439108012757/2500000000000:ℚ)) (y:=(8710404943231/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨1439108012757, 1250000000000, -1⟩ ⟨8710404943231, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hq : scalarEnvelopeRoot (4 : ℝ) (623663/1000000 : ℝ) ≤ (8710404943231/10000000000000 : ℝ) := by
    unfold scalarEnvelopeRoot
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans _ hqroot
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith only [hqpower]
  have hpq := (windowEnvelopeRoot_mono hpos hb (by norm_num : 0 ≤ (623663/1000000 : ℝ))).trans hq
  have hdenom : 0 < 2*(1-scalarEnvelopeRoot p (623663/1000000 : ℝ)) := by linarith only [hpq]
  refine ⟨hK, ?_, ?_⟩
  · unfold scalarEnvelope
    exact (div_lt_iff₀ hdenom).mpr (by linarith only [hpq])
  · linarith only [hd]

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private theorem window_ratio_0 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (1/2 : ℝ) ≤ t) (hu : t ≤ (35/64 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (5991954317321/5000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(1/2 : ℝ),1,1] := by
    have h0 : (1/2 : ℝ)^(4 : ℝ) ≥ (1/16 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (33/16 : ℝ)^(1/4 : ℝ) ≥ (5991954317321/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(33/16:ℚ)) (y:=(5991954317321/5000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨33, 32, 1⟩ ⟨5991954317321, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1/2 : ℝ),(1/2 : ℝ)] ≤ (200402417037/100000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1/2 : ℝ)^(199/50 : ℝ) ≤ (633724674869/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(633724674869/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -1⟩ ⟨633724674869, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1/2 : ℝ)^(199/50 : ℝ) ≤ (633724674869/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(633724674869/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -1⟩ ⟨633724674869, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39766170517169/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (200402417037/100000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39766170517169/2500000000000:ℚ)) (y:=(200402417037/100000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39766170517169, 20000000000000, 3⟩ ⟨200402417037, 200000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (5991954317321/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (200402417037/100000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1/2 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(5991954317321/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_1 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (35/64 : ℝ) ≤ t) (hu : t ≤ (19/32 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (3005714345407/2500000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(35/64 : ℝ),1,1] := by
    have h0 : (35/64 : ℝ)^(4 : ℝ) ≥ (44722110033/500000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (1044722110033/500000000000 : ℝ)^(1/4 : ℝ) ≥ (3005714345407/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1044722110033/500000000000:ℚ)) (y:=(3005714345407/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨1044722110033, 1000000000000, 1⟩ ⟨3005714345407, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (35/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(29/64 : ℝ),(29/64 : ℝ)] ≤ (4005444707499/2000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (29/64 : ℝ)^(199/50 : ℝ) ≤ (107074916367/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(29/64:ℚ)) (y:=(107074916367/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨29, 16, -2⟩ ⟨107074916367, 78125000000, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (29/64 : ℝ)^(199/50 : ℝ) ≤ (107074916367/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(29/64:ℚ)) (y:=(107074916367/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨29, 16, -2⟩ ⟨107074916367, 78125000000, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (79326916024937/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (4005444707499/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(79326916024937/5000000000000:ℚ)) (y:=(4005444707499/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨79326916024937, 40000000000000, 3⟩ ⟨4005444707499, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (29/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (3005714345407/2500000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (4005444707499/2000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (29/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(3005714345407/2500000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_2 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (19/32 : ℝ) ≤ t) (hu : t ≤ (79/128 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (754541534851/625000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(19/32 : ℝ),1,1] := by
    have h0 : (19/32 : ℝ)^(4 : ℝ) ≥ (1242837905883/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (21242837905883/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (754541534851/625000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(21242837905883/10000000000000:ℚ)) (y:=(754541534851/625000000000:ℚ)) (p:=(1/4:ℚ)) ⟨21242837905883, 20000000000000, 1⟩ ⟨754541534851, 625000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (19/32 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(13/32 : ℝ),(13/32 : ℝ)] ≤ (20017640238759/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (13/32 : ℝ)^(199/50 : ℝ) ≤ (34666312007/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13/32:ℚ)) (y:=(34666312007/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, -2⟩ ⟨34666312007, 19531250000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (13/32 : ℝ)^(199/50 : ℝ) ≤ (34666312007/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13/32:ℚ)) (y:=(34666312007/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, -2⟩ ⟨34666312007, 19531250000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (3167037874221/200000000000 : ℝ)^(50/199 : ℝ) ≤ (20017640238759/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3167037874221/200000000000:ℚ)) (y:=(20017640238759/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3167037874221, 1600000000000, 3⟩ ⟨20017640238759, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (13/32 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (754541534851/625000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20017640238759/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (13/32 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(754541534851/625000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_3 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (79/128 : ℝ) ≤ t) (hu : t ≤ (41/64 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6051066255507/5000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(79/128 : ℝ),1,1] := by
    have h0 : (79/128 : ℝ)^(4 : ℝ) ≥ (11335965537/78125000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (167585965537/78125000000 : ℝ)^(1/4 : ℝ) ≥ (6051066255507/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(167585965537/78125000000:ℚ)) (y:=(6051066255507/5000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨167585965537, 156250000000, 1⟩ ⟨6051066255507, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (79/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(49/128 : ℝ),(49/128 : ℝ)] ≤ (4002785746637/2000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (49/128 : ℝ)^(199/50 : ℝ) ≤ (218919636983/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(49/128:ℚ)) (y:=(218919636983/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨49, 32, -2⟩ ⟨218919636983, 156250000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (49/128 : ℝ)^(199/50 : ℝ) ≤ (218919636983/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(49/128:ℚ)) (y:=(218919636983/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨49, 32, -2⟩ ⟨218919636983, 156250000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (19779383999113/1250000000000 : ℝ)^(50/199 : ℝ) ≤ (4002785746637/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(19779383999113/1250000000000:ℚ)) (y:=(4002785746637/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨19779383999113, 10000000000000, 3⟩ ⟨4002785746637, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (49/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6051066255507/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (4002785746637/2000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (49/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6051066255507/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_4 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (41/64 : ℝ) ≤ t) (hu : t ≤ (85/128 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (2426980412961/2000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(41/64 : ℝ),1,1] := by
    have h0 : (41/64 : ℝ)^(4 : ℝ) ≥ (1684284806251/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (21684284806251/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (2426980412961/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(21684284806251/10000000000000:ℚ)) (y:=(2426980412961/2000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨21684284806251, 20000000000000, 1⟩ ⟨2426980412961, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (41/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(23/64 : ℝ),(23/64 : ℝ)] ≤ (10005417232801/5000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (23/64 : ℝ)^(199/50 : ℝ) ≤ (170247401081/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(23/64:ℚ)) (y:=(170247401081/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨23, 16, -2⟩ ⟨170247401081, 156250000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (23/64 : ℝ)^(199/50 : ℝ) ≤ (170247401081/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(23/64:ℚ)) (y:=(170247401081/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨23, 16, -2⟩ ⟨170247401081, 156250000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (1581377275211/100000000000 : ℝ)^(50/199 : ℝ) ≤ (10005417232801/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1581377275211/100000000000:ℚ)) (y:=(10005417232801/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨1581377275211, 800000000000, 3⟩ ⟨10005417232801, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (23/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (2426980412961/2000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (10005417232801/5000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (23/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(2426980412961/2000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_5 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (85/128 : ℝ) ≤ t) (hu : t ≤ (11/16 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6085580958953/5000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(85/128 : ℝ),1,1] := by
    have h0 : (85/128 : ℝ)^(4 : ℝ) ≥ (1944624818861/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (21944624818861/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (6085580958953/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(21944624818861/10000000000000:ℚ)) (y:=(6085580958953/5000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨21944624818861, 20000000000000, 1⟩ ⟨6085580958953, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (85/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(43/128 : ℝ),(43/128 : ℝ)] ≤ (20008285490877/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (43/128 : ℝ)^(199/50 : ℝ) ≤ (130169361331/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(43/128:ℚ)) (y:=(130169361331/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨43, 32, -2⟩ ⟨130169361331, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (43/128 : ℝ)^(199/50 : ℝ) ≤ (130169361331/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(43/128:ℚ)) (y:=(130169361331/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨43, 32, -2⟩ ⟨130169361331, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (98785982151/6250000000 : ℝ)^(50/199 : ℝ) ≤ (20008285490877/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(98785982151/6250000000:ℚ)) (y:=(20008285490877/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨98785982151, 50000000000, 3⟩ ⟨20008285490877, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (43/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6085580958953/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20008285490877/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (43/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6085580958953/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_6 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (11/16 : ℝ) ≤ t) (hu : t ≤ (179/256 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6105547251029/5000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(11/16 : ℝ),1,1] := by
    have h0 : (11/16 : ℝ)^(4 : ℝ) ≥ (27925491333/125000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (277925491333/125000000000 : ℝ)^(1/4 : ℝ) ≥ (6105547251029/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(277925491333/125000000000:ℚ)) (y:=(6105547251029/5000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨277925491333, 250000000000, 1⟩ ⟨6105547251029, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (11/16 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(5/16 : ℝ),(5/16 : ℝ)] ≤ (20006214119071/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (5/16 : ℝ)^(199/50 : ℝ) ≤ (48805985957/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/16:ℚ)) (y:=(48805985957/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -2⟩ ⟨48805985957, 39062500000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (5/16 : ℝ)^(199/50 : ℝ) ≤ (48805985957/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/16:ℚ)) (y:=(48805985957/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -2⟩ ⟨48805985957, 39062500000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78996228331383/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (20006214119071/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78996228331383/5000000000000:ℚ)) (y:=(20006214119071/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78996228331383, 40000000000000, 3⟩ ⟨20006214119071, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (5/16 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6105547251029/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20006214119071/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (5/16 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6105547251029/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_7 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (179/256 : ℝ) ≤ t) (hu : t ≤ (91/128 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12232492951141/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(179/256 : ℝ),1,1] := by
    have h0 : (179/256 : ℝ)^(4 : ℝ) ≥ (597574795247/2500000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (5597574795247/2500000000000 : ℝ)^(1/4 : ℝ) ≥ (12232492951141/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5597574795247/2500000000000:ℚ)) (y:=(12232492951141/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨5597574795247, 5000000000000, 1⟩ ⟨12232492951141, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (179/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(77/256 : ℝ),(77/256 : ℝ)] ≤ (2500667195151/1250000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (77/256 : ℝ)^(199/50 : ℝ) ≤ (83837443033/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(77/256:ℚ)) (y:=(83837443033/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨77, 64, -2⟩ ⟨83837443033, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (77/256 : ℝ)^(199/50 : ℝ) ≤ (83837443033/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(77/256:ℚ)) (y:=(83837443033/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨77, 64, -2⟩ ⟨83837443033, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39491226901251/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (2500667195151/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39491226901251/2500000000000:ℚ)) (y:=(2500667195151/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39491226901251, 20000000000000, 3⟩ ⟨2500667195151, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (77/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12232492951141/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (2500667195151/1250000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (77/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12232492951141/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_8 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (91/128 : ℝ) ≤ t) (hu : t ≤ (185/256 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12254874304483/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(91/128 : ℝ),1,1] := by
    have h0 : (91/128 : ℝ)^(4 : ℝ) ≥ (2554616369307/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (22554616369307/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (12254874304483/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(22554616369307/10000000000000:ℚ)) (y:=(12254874304483/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨22554616369307, 20000000000000, 1⟩ ⟨12254874304483, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (91/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(37/128 : ℝ),(37/128 : ℝ)] ≤ (625142405677/312500000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (37/128 : ℝ)^(199/50 : ℝ) ≤ (71572664039/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(37/128:ℚ)) (y:=(71572664039/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨37, 32, -2⟩ ⟨71572664039, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (37/128 : ℝ)^(199/50 : ℝ) ≤ (71572664039/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(37/128:ℚ)) (y:=(71572664039/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨37, 32, -2⟩ ⟨71572664039, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (19742547255877/1250000000000 : ℝ)^(50/199 : ℝ) ≤ (625142405677/312500000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(19742547255877/1250000000000:ℚ)) (y:=(625142405677/312500000000:ℚ)) (p:=(50/199:ℚ)) ⟨19742547255877, 10000000000000, 3⟩ ⟨625142405677, 625000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (37/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12254874304483/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (625142405677/312500000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (37/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12254874304483/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_9 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (185/256 : ℝ) ≤ t) (hu : t ≤ (47/64 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (3069564715571/2500000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(185/256 : ℝ),1,1] := by
    have h0 : (185/256 : ℝ)^(4 : ℝ) ≥ (2727263199631/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (22727263199631/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (3069564715571/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(22727263199631/10000000000000:ℚ)) (y:=(3069564715571/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨22727263199631, 20000000000000, 1⟩ ⟨3069564715571, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (185/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(71/256 : ℝ),(71/256 : ℝ)] ≤ (1250241571483/625000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (71/256 : ℝ)^(199/50 : ℝ) ≤ (15175855219/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(71/256:ℚ)) (y:=(15175855219/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨71, 64, -2⟩ ⟨15175855219, 9765625000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (71/256 : ℝ)^(199/50 : ℝ) ≤ (15175855219/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(71/256:ℚ)) (y:=(15175855219/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨71, 64, -2⟩ ⟨15175855219, 9765625000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (15791863956069/1000000000000 : ℝ)^(50/199 : ℝ) ≤ (1250241571483/625000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(15791863956069/1000000000000:ℚ)) (y:=(1250241571483/625000000000:ℚ)) (p:=(50/199:ℚ)) ⟨15791863956069, 8000000000000, 3⟩ ⟨1250241571483, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (71/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (3069564715571/2500000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (1250241571483/625000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (71/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(3069564715571/2500000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_10 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (47/64 : ℝ) ≤ t) (hu : t ≤ (191/256 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (61513331133/50000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(47/64 : ℝ),1,1] := by
    have h0 : (47/64 : ℝ)^(4 : ℝ) ≥ (1454258263111/5000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (11454258263111/5000000000000 : ℝ)^(1/4 : ℝ) ≥ (61513331133/50000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(11454258263111/5000000000000:ℚ)) (y:=(61513331133/50000000000:ℚ)) (p:=(1/4:ℚ)) ⟨11454258263111, 10000000000000, 1⟩ ⟨61513331133, 50000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (47/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(17/64 : ℝ),(17/64 : ℝ)] ≤ (2500406885903/1250000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (17/64 : ℝ)^(199/50 : ℝ) ≤ (25559974427/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(17/64:ℚ)) (y:=(25559974427/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨17, 16, -2⟩ ⟨25559974427, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (17/64 : ℝ)^(199/50 : ℝ) ≤ (25559974427/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(17/64:ℚ)) (y:=(25559974427/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨17, 16, -2⟩ ⟨25559974427, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78949736308323/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (2500406885903/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78949736308323/5000000000000:ℚ)) (y:=(2500406885903/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78949736308323, 40000000000000, 3⟩ ⟨2500406885903, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (17/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (61513331133/50000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (2500406885903/1250000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (17/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(61513331133/50000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_11 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (191/256 : ℝ) ≤ t) (hu : t ≤ (97/128 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (1232811525441/1000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(191/256 : ℝ),1,1] := by
    have h0 : (191/256 : ℝ)^(4 : ℝ) ≥ (3098657729569/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (23098657729569/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (1232811525441/1000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(23098657729569/10000000000000:ℚ)) (y:=(1232811525441/1000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨23098657729569, 20000000000000, 1⟩ ⟨1232811525441, 1000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (191/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(65/256 : ℝ),(65/256 : ℝ)] ≤ (10001360064891/5000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (65/256 : ℝ)^(199/50 : ℝ) ≤ (21358468169/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(65/256:ℚ)) (y:=(21358468169/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨65, 64, -2⟩ ⟨21358468169, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (65/256 : ℝ)^(199/50 : ℝ) ≤ (21358468169/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(65/256:ℚ)) (y:=(21358468169/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨65, 64, -2⟩ ⟨21358468169, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78941333295807/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (10001360064891/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78941333295807/5000000000000:ℚ)) (y:=(10001360064891/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78941333295807, 40000000000000, 3⟩ ⟨10001360064891, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (65/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (1232811525441/1000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (10001360064891/5000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (65/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(1232811525441/1000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_12 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (97/128 : ℝ) ≤ t) (hu : t ≤ (197/256 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (3088656003143/2500000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(97/128 : ℝ),1,1] := by
    have h0 : (97/128 : ℝ)^(4 : ℝ) ≥ (3297972716391/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (23297972716391/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (3088656003143/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(23297972716391/10000000000000:ℚ)) (y:=(3088656003143/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨23297972716391, 20000000000000, 1⟩ ⟨3088656003143, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (97/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(31/128 : ℝ),(31/128 : ℝ)] ≤ (20002253867991/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (31/128 : ℝ)^(199/50 : ℝ) ≤ (35393528597/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(31/128:ℚ)) (y:=(35393528597/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨31, 16, -3⟩ ⟨35393528597, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (31/128 : ℝ)^(199/50 : ℝ) ≤ (35393528597/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(31/128:ℚ)) (y:=(35393528597/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨31, 16, -3⟩ ⟨35393528597, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39467004944033/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20002253867991/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39467004944033/2500000000000:ℚ)) (y:=(20002253867991/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39467004944033, 20000000000000, 3⟩ ⟨20002253867991, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (31/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (3088656003143/2500000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20002253867991/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (31/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(3088656003143/2500000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_13 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (197/256 : ℝ) ≤ t) (hu : t ≤ (25/32 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (309555243373/250000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(197/256 : ℝ),1,1] := by
    have h0 : (197/256 : ℝ)^(4 : ℝ) ≥ (350675191963/1000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (2350675191963/1000000000000 : ℝ)^(1/4 : ℝ) ≥ (309555243373/250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2350675191963/1000000000000:ℚ)) (y:=(309555243373/250000000000:ℚ)) (p:=(1/4:ℚ)) ⟨2350675191963, 2000000000000, 1⟩ ⟨309555243373, 250000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (197/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(59/256 : ℝ),(59/256 : ℝ)] ≤ (10000925089227/5000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (59/256 : ℝ)^(199/50 : ℝ) ≤ (29053331831/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(59/256:ℚ)) (y:=(29053331831/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨59, 32, -3⟩ ⟨29053331831, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (59/256 : ℝ)^(199/50 : ℝ) ≤ (29053331831/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(59/256:ℚ)) (y:=(29053331831/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨59, 32, -3⟩ ⟨29053331831, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (789276696913/50000000000 : ℝ)^(50/199 : ℝ) ≤ (10000925089227/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(789276696913/50000000000:ℚ)) (y:=(10000925089227/5000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨789276696913, 400000000000, 3⟩ ⟨10000925089227, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (59/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (309555243373/250000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (10000925089227/5000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (59/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(309555243373/250000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_14 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (25/32 : ℝ) ≤ t) (hu : t ≤ (203/256 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12410888781763/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(25/32 : ℝ),1,1] := by
    have h0 : (25/32 : ℝ)^(4 : ℝ) ≥ (3725290298461/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (23725290298461/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (12410888781763/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(23725290298461/10000000000000:ℚ)) (y:=(12410888781763/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨23725290298461, 20000000000000, 1⟩ ⟨12410888781763, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (25/32 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(7/32 : ℝ),(7/32 : ℝ)] ≤ (5000375804689/2500000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (7/32 : ℝ)^(199/50 : ℝ) ≤ (23604417391/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7/32:ℚ)) (y:=(23604417391/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨7, 4, -3⟩ ⟨23604417391, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (7/32 : ℝ)^(199/50 : ℝ) ≤ (23604417391/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7/32:ℚ)) (y:=(23604417391/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨7, 4, -3⟩ ⟨23604417391, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (3946111038843/250000000000 : ℝ)^(50/199 : ℝ) ≤ (5000375804689/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3946111038843/250000000000:ℚ)) (y:=(5000375804689/2500000000000:ℚ)) (p:=(50/199:ℚ)) ⟨3946111038843, 2000000000000, 3⟩ ⟨5000375804689, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (7/32 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12410888781763/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (5000375804689/2500000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (7/32 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12410888781763/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_15 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (203/256 : ℝ) ≤ t) (hu : t ≤ (103/128 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12440676602007/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(203/256 : ℝ),1,1] := by
    have h0 : (203/256 : ℝ)^(4 : ℝ) ≥ (988471834571/2500000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (5988471834571/2500000000000 : ℝ)^(1/4 : ℝ) ≥ (12440676602007/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5988471834571/2500000000000:ℚ)) (y:=(12440676602007/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨5988471834571, 5000000000000, 1⟩ ⟨12440676602007, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (203/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(53/256 : ℝ),(53/256 : ℝ)] ≤ (20001207428353/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (53/256 : ℝ)^(199/50 : ℝ) ≤ (18959326213/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(53/256:ℚ)) (y:=(18959326213/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨53, 32, -3⟩ ⟨18959326213, 9765625000, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (53/256 : ℝ)^(199/50 : ℝ) ≤ (18959326213/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(53/256:ℚ)) (y:=(18959326213/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨53, 32, -3⟩ ⟨18959326213, 9765625000, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39458787842841/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20001207428353/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39458787842841/2500000000000:ℚ)) (y:=(20001207428353/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39458787842841, 20000000000000, 3⟩ ⟨20001207428353, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (53/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12440676602007/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20001207428353/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (53/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12440676602007/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_16 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (103/128 : ℝ) ≤ t) (hu : t ≤ (209/256 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (3117896924533/2500000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(103/128 : ℝ),1,1] := by
    have h0 : (103/128 : ℝ)^(4 : ℝ) ≥ (2096423525363/5000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (12096423525363/5000000000000 : ℝ)^(1/4 : ℝ) ≥ (3117896924533/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12096423525363/5000000000000:ℚ)) (y:=(3117896924533/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨12096423525363, 10000000000000, 1⟩ ⟨3117896924533, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (103/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(25/128 : ℝ),(25/128 : ℝ)] ≤ (20000957529387/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (25/128 : ℝ)^(199/50 : ℝ) ≤ (15035073493/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(25/128:ℚ)) (y:=(15035073493/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨25, 16, -3⟩ ⟨15035073493, 9765625000, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (25/128 : ℝ)^(199/50 : ℝ) ≤ (15035073493/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(25/128:ℚ)) (y:=(15035073493/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨25, 16, -3⟩ ⟨15035073493, 9765625000, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39456825716481/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20000957529387/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39456825716481/2500000000000:ℚ)) (y:=(20000957529387/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39456825716481, 20000000000000, 3⟩ ⟨20000957529387, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (25/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (3117896924533/2500000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000957529387/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (25/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(3117896924533/2500000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_17 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (209/256 : ℝ) ≤ t) (hu : t ≤ (53/64 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12503635594213/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(209/256 : ℝ),1,1] := by
    have h0 : (209/256 : ℝ)^(4 : ℝ) ≥ (4442477973643/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (24442477973643/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (12503635594213/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(24442477973643/10000000000000:ℚ)) (y:=(12503635594213/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨24442477973643, 20000000000000, 1⟩ ⟨12503635594213, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (209/256 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(47/256 : ℝ),(47/256 : ℝ)] ≤ (20000748527449/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (47/256 : ℝ)^(199/50 : ℝ) ≤ (587657681/500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(47/256:ℚ)) (y:=(587657681/500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨47, 32, -3⟩ ⟨587657681, 488281250, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (47/256 : ℝ)^(199/50 : ℝ) ≤ (587657681/500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(47/256:ℚ)) (y:=(587657681/500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨47, 32, -3⟩ ⟨587657681, 488281250, -10⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78910369513089/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (20000748527449/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78910369513089/5000000000000:ℚ)) (y:=(20000748527449/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78910369513089, 40000000000000, 3⟩ ⟨20000748527449, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (47/256 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12503635594213/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000748527449/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (47/256 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12503635594213/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_18 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (53/64 : ℝ) ≤ t) (hu : t ≤ (109/128 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12536832807181/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(53/64 : ℝ),1,1] := by
    have h0 : (53/64 : ℝ)^(4 : ℝ) ≥ (4703093171119/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (24703093171119/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (12536832807181/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(24703093171119/10000000000000:ℚ)) (y:=(12536832807181/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨24703093171119, 20000000000000, 1⟩ ⟨12536832807181, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (53/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(11/64 : ℝ),(11/64 : ℝ)] ≤ (2000057571229/1000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (11/64 : ℝ)^(199/50 : ℝ) ≤ (2259886351/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11/64:ℚ)) (y:=(2259886351/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨11, 8, -3⟩ ⟨2259886351, 1220703125, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (11/64 : ℝ)^(199/50 : ℝ) ≤ (2259886351/2500000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11/64:ℚ)) (y:=(2259886351/2500000000000:ℚ)) (p:=(199/50:ℚ)) ⟨11, 8, -3⟩ ⟨2259886351, 1220703125, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78907655904873/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (2000057571229/1000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78907655904873/5000000000000:ℚ)) (y:=(2000057571229/1000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78907655904873, 40000000000000, 3⟩ ⟨2000057571229, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (11/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12536832807181/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (2000057571229/1000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (11/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12536832807181/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_19 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (109/128 : ℝ) ≤ t) (hu : t ≤ (7/8 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12606720067249/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(109/128 : ℝ),1,1] := by
    have h0 : (109/128 : ℝ)^(4 : ℝ) ≥ (262927563861/500000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (1262927563861/500000000000 : ℝ)^(1/4 : ℝ) ≥ (12606720067249/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1262927563861/500000000000:ℚ)) (y:=(12606720067249/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨1262927563861, 1000000000000, 1⟩ ⟨12606720067249, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (109/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(19/128 : ℝ),(19/128 : ℝ)] ≤ (20000321226079/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (19/128 : ℝ)^(199/50 : ℝ) ≤ (5043635033/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(19/128:ℚ)) (y:=(5043635033/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨19, 16, -3⟩ ⟨5043635033, 4882812500, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (19/128 : ℝ)^(199/50 : ℝ) ≤ (5043635033/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(19/128:ℚ)) (y:=(5043635033/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨19, 16, -3⟩ ⟨5043635033, 4882812500, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39451829997251/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20000321226079/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39451829997251/2500000000000:ℚ)) (y:=(20000321226079/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39451829997251, 20000000000000, 3⟩ ⟨20000321226079, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (19/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12606720067249/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000321226079/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (19/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12606720067249/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_20 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (7/8 : ℝ) ≤ t) (hu : t ≤ (115/128 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12681328596999/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(7/8 : ℝ),1,1] := by
    have h0 : (7/8 : ℝ)^(4 : ℝ) ≥ (2401/4096 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (10593/4096 : ℝ)^(1/4 : ℝ) ≥ (12681328596999/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10593/4096:ℚ)) (y:=(12681328596999/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨10593, 8192, 1⟩ ⟨12681328596999, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (7/8 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1/8 : ℝ),(1/8 : ℝ)] ≤ (20000162096689/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1/8 : ℝ)^(199/50 : ℝ) ≤ (318135303/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/8:ℚ)) (y:=(318135303/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -3⟩ ⟨1272541212, 1220703125, -12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1/8 : ℝ)^(199/50 : ℝ) ≤ (318135303/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/8:ℚ)) (y:=(318135303/1250000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -3⟩ ⟨1272541212, 1220703125, -12⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78901161441893/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (20000162096689/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78901161441893/5000000000000:ℚ)) (y:=(20000162096689/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78901161441893, 40000000000000, 3⟩ ⟨20000162096689, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1/8 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12681328596999/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000162096689/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1/8 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12681328596999/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_21 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (115/128 : ℝ) ≤ t) (hu : t ≤ (59/64 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (12760720154897/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(115/128 : ℝ),1,1] := by
    have h0 : (115/128 : ℝ)^(4 : ℝ) ≥ (3257778007537/5000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (13257778007537/5000000000000 : ℝ)^(1/4 : ℝ) ≥ (12760720154897/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13257778007537/5000000000000:ℚ)) (y:=(12760720154897/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨13257778007537, 10000000000000, 1⟩ ⟨12760720154897, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (115/128 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(13/128 : ℝ),(13/128 : ℝ)] ≤ (20000070937211/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (13/128 : ℝ)^(199/50 : ℝ) ≤ (222755717/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13/128:ℚ)) (y:=(222755717/2000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, -4⟩ ⟨445511434, 244140625, -14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (13/128 : ℝ)^(199/50 : ℝ) ≤ (222755717/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13/128:ℚ)) (y:=(222755717/2000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨13, 8, -4⟩ ⟨445511434, 244140625, -14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39449865069027/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (20000070937211/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39449865069027/2500000000000:ℚ)) (y:=(20000070937211/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39449865069027, 20000000000000, 3⟩ ⟨20000070937211, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (13/128 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (12760720154897/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20000070937211/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (13/128 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(12760720154897/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_22 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (59/64 : ℝ) ≤ t) (hu : t ≤ (31/32 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (2568987771967/2000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(59/64 : ℝ),1,1] := by
    have h0 : (59/64 : ℝ)^(4 : ℝ) ≥ (7222509980201/10000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (27222509980201/10000000000000 : ℝ)^(1/4 : ℝ) ≥ (2568987771967/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(27222509980201/10000000000000:ℚ)) (y:=(2568987771967/2000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨27222509980201, 20000000000000, 1⟩ ⟨2568987771967, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (59/64 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(5/64 : ℝ),(5/64 : ℝ)] ≤ (4000004993569/2000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (5/64 : ℝ)^(199/50 : ℝ) ≤ (392016477/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/64:ℚ)) (y:=(392016477/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -4⟩ ⟨1568065908, 1220703125, -15⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (5/64 : ℝ)^(199/50 : ℝ) ≤ (392016477/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/64:ℚ)) (y:=(392016477/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -4⟩ ⟨1568065908, 1220703125, -15⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (39449504187973/2500000000000 : ℝ)^(50/199 : ℝ) ≤ (4000004993569/2000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(39449504187973/2500000000000:ℚ)) (y:=(4000004993569/2000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨39449504187973, 20000000000000, 3⟩ ⟨4000004993569, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (5/64 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (2568987771967/2000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (4000004993569/2000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (5/64 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(2568987771967/2000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_23 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (31/32 : ℝ) ≤ t) (hu : t ≤ (17/16 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (13027946009889/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(31/32 : ℝ),1,1] := by
    have h0 : (31/32 : ℝ)^(4 : ℝ) ≥ (4403691291809/5000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (14403691291809/5000000000000 : ℝ)^(1/4 : ℝ) ≥ (13027946009889/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14403691291809/5000000000000:ℚ)) (y:=(13027946009889/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨14403691291809, 10000000000000, 1⟩ ⟨13027946009889, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (31/32 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1/16 : ℝ),(1/16 : ℝ)] ≤ (2500001284073/1250000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1/16 : ℝ)^(199/50 : ℝ) ≤ (80644077/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/16:ℚ)) (y:=(80644077/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -4⟩ ⟨1290305232, 1220703125, -16⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1/16 : ℝ)^(199/50 : ℝ) ≤ (80644077/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/16:ℚ)) (y:=(80644077/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -4⟩ ⟨1290305232, 1220703125, -16⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78898777647623/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (2500001284073/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78898777647623/5000000000000:ℚ)) (y:=(2500001284073/1250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78898777647623, 40000000000000, 3⟩ ⟨2500001284073, 2500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1/16 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (13027946009889/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (2500001284073/1250000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1/16 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(13027946009889/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_24 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (17/16 : ℝ) ≤ t) (hu : t ≤ (5/4 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (6725954258859/5000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(17/16 : ℝ),1,1] := by
    have h0 : (17/16 : ℝ)^(4 : ℝ) ≥ (1274429321289/1000000000000 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (3274429321289/1000000000000 : ℝ)^(1/4 : ℝ) ≥ (6725954258859/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3274429321289/1000000000000:ℚ)) (y:=(6725954258859/5000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3274429321289, 2000000000000, 1⟩ ⟨6725954258859, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (17/16 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1/4 : ℝ),(1/4 : ℝ)] ≤ (1250159836531/625000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1/4 : ℝ)^(199/50 : ℝ) ≤ (20080348177/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/4:ℚ)) (y:=(20080348177/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -2⟩ ⟨20080348177, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (1/4 : ℝ)^(199/50 : ℝ) ≤ (20080348177/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/4:ℚ)) (y:=(20080348177/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, -2⟩ ⟨20080348177, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (78938777055823/5000000000000 : ℝ)^(50/199 : ℝ) ≤ (1250159836531/625000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(78938777055823/5000000000000:ℚ)) (y:=(1250159836531/625000000000:ℚ)) (p:=(50/199:ℚ)) ⟨78938777055823, 40000000000000, 3⟩ ⟨1250159836531, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (6725954258859/5000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (1250159836531/625000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1/4 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(6725954258859/5000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_25 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (5/4 : ℝ) ≤ t) (hu : t ≤ (13/8 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (14517108570617/10000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(5/4 : ℝ),1,1] := by
    have h0 : (5/4 : ℝ)^(4 : ℝ) ≥ (625/256 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (1137/256 : ℝ)^(1/4 : ℝ) ≥ (14517108570617/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1137/256:ℚ)) (y:=(14517108570617/10000000000000:ℚ)) (p:=(1/4:ℚ)) ⟨1137, 1024, 2⟩ ⟨14517108570617, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (5/4 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(5/8 : ℝ),(5/8 : ℝ)] ≤ (502434838513/250000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (5/8 : ℝ)^(199/50 : ℝ) ≤ (1540289904827/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/8:ℚ)) (y:=(1540289904827/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -1⟩ ⟨1540289904827, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h2 : (5/8 : ℝ)^(199/50 : ℝ) ≤ (1540289904827/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/8:ℚ)) (y:=(1540289904827/10000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨5, 4, -1⟩ ⟨1540289904827, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hroot : (10054863283037/625000000000 : ℝ)^(50/199 : ℝ) ≤ (502434838513/250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10054863283037/625000000000:ℚ)) (y:=(502434838513/250000000000:ℚ)) (p:=(50/199:ℚ)) ⟨10054863283037, 10000000000000, 4⟩ ⟨502434838513, 500000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (5/8 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (14517108570617/10000000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (502434838513/250000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (5/8 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(14517108570617/10000000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

private theorem window_ratio_26 (p t : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ))
    (ht : t ∈ Set.Icc (1/2:ℝ) 2) (hl : (13/8 : ℝ) ≤ t) (hu : t ≤ (2 : ℝ)) :
    cyclicRatio p t ≤ (37/25 : ℝ) := by
  have hp : 1 < p := by linarith only [ha]
  have hpt : 0 ≤ t := by linarith only [ht.1]
  have hnormA : (2163431877741/1250000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![(13/8 : ℝ),1,1] := by
    have h0 : (13/8 : ℝ)^(4 : ℝ) ≥ (28561/4096 : ℝ) := by exact (by rw [← show ((4:ℕ):ℝ)=(4:ℝ) by norm_num,Real.rpow_natCast]; norm_num)
    have h1 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(4 : ℝ) ≥ (1 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (36753/4096 : ℝ)^(1/4 : ℝ) ≥ (2163431877741/1250000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(36753/4096:ℚ)) (y:=(2163431877741/1250000000000:ℚ)) (p:=(1/4:ℚ)) ⟨36753, 32768, 3⟩ ⟨2163431877741, 1250000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (13/8 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnormB : lpNorm (199/50 : ℝ) ![2,(1 : ℝ),(1 : ℝ)] ≤ (20608743161601/10000000000000 : ℝ) := by
    have h0 : (2 : ℝ)^(199/50 : ℝ) ≤ (78898616359469/5000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(78898616359469/5000000000000:ℚ)) (p:=(199/50:ℚ)) ⟨1, 1, 1⟩ ⟨78898616359469, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have h1 : (1 : ℝ)^(199/50 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have h2 : (1 : ℝ)^(199/50 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by norm_num [Real.zero_rpow])
    have hroot : (8889861635947/500000000000 : ℝ)^(50/199 : ℝ) ≤ (20608743161601/10000000000000 : ℝ) := by exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(8889861635947/500000000000:ℚ)) (y:=(20608743161601/10000000000000:ℚ)) (p:=(50/199:ℚ)) ⟨8889861635947, 8000000000000, 4⟩ ⟨20608743161601, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(199/50 : ℝ) = (50/199 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hAA : (2163431877741/1250000000000 : ℝ) ≤ cyclicA p t := by
    rw [cyclicA_eq_norm hpt]
    apply hnormA.trans
    apply (lpNorm_antitone_exponent_three hp.le hb _).trans
    apply lp_mono_coordinatewise p (by linarith only [hp])
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,abs_of_nonneg hpt] <;> exact hl
  have hBB : cyclicB p t ≤ (20608743161601/10000000000000 : ℝ) := by
    rw [cyclicB_eq_norm]
    refine (lpNorm_antitone_exponent_three (by norm_num) ha _).trans (?_ : _ ≤ _)
    apply le_trans _ hnormB
    apply lp_mono_coordinatewise _ (by norm_num)
    have hh : |1-t| ≤ (1 : ℝ) := abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
    intro j
    fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> exact hh
  have hC : (3290185032381/2500000000000 : ℝ) ≤ (3:ℝ)^(1/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(3290185032381/2500000000000:ℚ)) (p:=(1/4:ℚ)) ⟨3, 2, 1⟩ ⟨3290185032381, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by linarith only [hp]) hb)
  rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num] at hc
  have hAA' : (0:ℝ)*t+(2163431877741/1250000000000 : ℝ) ≤ cyclicA p t := by simpa only [zero_mul,zero_add] using hAA
  exact cyclicRatio_upper_from_affine hp ht (by norm_num) hAA' (hC.trans hc) hBB
    (by linarith only [hu])

theorem upper_window_cyclic_upper (p : ℝ) (ha : (199/50 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ)) :
    cyclicConstant p ≤ (37/25 : ℝ) := by
  apply cyclicConstant_upper_of_ratios (by linarith only [ha])
  intro t ht
  by_cases h0 : t ≤ (35/64 : ℝ)
  · exact window_ratio_0 p t ha hb ht
      (by linarith only [ht.1]) h0
  by_cases h1 : t ≤ (19/32 : ℝ)
  · exact window_ratio_1 p t ha hb ht
      (by linarith only [h0]) h1
  by_cases h2 : t ≤ (79/128 : ℝ)
  · exact window_ratio_2 p t ha hb ht
      (by linarith only [h1]) h2
  by_cases h3 : t ≤ (41/64 : ℝ)
  · exact window_ratio_3 p t ha hb ht
      (by linarith only [h2]) h3
  by_cases h4 : t ≤ (85/128 : ℝ)
  · exact window_ratio_4 p t ha hb ht
      (by linarith only [h3]) h4
  by_cases h5 : t ≤ (11/16 : ℝ)
  · exact window_ratio_5 p t ha hb ht
      (by linarith only [h4]) h5
  by_cases h6 : t ≤ (179/256 : ℝ)
  · exact window_ratio_6 p t ha hb ht
      (by linarith only [h5]) h6
  by_cases h7 : t ≤ (91/128 : ℝ)
  · exact window_ratio_7 p t ha hb ht
      (by linarith only [h6]) h7
  by_cases h8 : t ≤ (185/256 : ℝ)
  · exact window_ratio_8 p t ha hb ht
      (by linarith only [h7]) h8
  by_cases h9 : t ≤ (47/64 : ℝ)
  · exact window_ratio_9 p t ha hb ht
      (by linarith only [h8]) h9
  by_cases h10 : t ≤ (191/256 : ℝ)
  · exact window_ratio_10 p t ha hb ht
      (by linarith only [h9]) h10
  by_cases h11 : t ≤ (97/128 : ℝ)
  · exact window_ratio_11 p t ha hb ht
      (by linarith only [h10]) h11
  by_cases h12 : t ≤ (197/256 : ℝ)
  · exact window_ratio_12 p t ha hb ht
      (by linarith only [h11]) h12
  by_cases h13 : t ≤ (25/32 : ℝ)
  · exact window_ratio_13 p t ha hb ht
      (by linarith only [h12]) h13
  by_cases h14 : t ≤ (203/256 : ℝ)
  · exact window_ratio_14 p t ha hb ht
      (by linarith only [h13]) h14
  by_cases h15 : t ≤ (103/128 : ℝ)
  · exact window_ratio_15 p t ha hb ht
      (by linarith only [h14]) h15
  by_cases h16 : t ≤ (209/256 : ℝ)
  · exact window_ratio_16 p t ha hb ht
      (by linarith only [h15]) h16
  by_cases h17 : t ≤ (53/64 : ℝ)
  · exact window_ratio_17 p t ha hb ht
      (by linarith only [h16]) h17
  by_cases h18 : t ≤ (109/128 : ℝ)
  · exact window_ratio_18 p t ha hb ht
      (by linarith only [h17]) h18
  by_cases h19 : t ≤ (7/8 : ℝ)
  · exact window_ratio_19 p t ha hb ht
      (by linarith only [h18]) h19
  by_cases h20 : t ≤ (115/128 : ℝ)
  · exact window_ratio_20 p t ha hb ht
      (by linarith only [h19]) h20
  by_cases h21 : t ≤ (59/64 : ℝ)
  · exact window_ratio_21 p t ha hb ht
      (by linarith only [h20]) h21
  by_cases h22 : t ≤ (31/32 : ℝ)
  · exact window_ratio_22 p t ha hb ht
      (by linarith only [h21]) h22
  by_cases h23 : t ≤ (17/16 : ℝ)
  · exact window_ratio_23 p t ha hb ht
      (by linarith only [h22]) h23
  by_cases h24 : t ≤ (5/4 : ℝ)
  · exact window_ratio_24 p t ha hb ht
      (by linarith only [h23]) h24
  by_cases h25 : t ≤ (13/8 : ℝ)
  · exact window_ratio_25 p t ha hb ht
      (by linarith only [h24]) h25
  exact window_ratio_26 p t ha hb ht (by linarith only [h25]) ht.2

end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.MiddlePrimal
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option Elab.async false

private def publicHessianCellBounds (code : ℕ) (Y : Triple) : Prop :=
    (∀ i j : Fin 3,
      let lo : ℚ := if i=j then -133/200 else 151/200
      let hi : ℚ := if i=j then -11/20 else 22/25
      let mid := (lo+hi)/2
      if code.testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ))

private theorem publicHessianCellBounds_iff (code : Fin 512) (Y : Triple) :
    publicHessianCellBounds code.val Y ↔
      ∀ i j,(upperWideCellBounds (decodedUpperWideCell code) i j).Contains (Y i j) := by
  unfold publicHessianCellBounds
  constructor <;> intro h i j
  all_goals
    have H := h i j
    by_cases he : i=j
    · subst j
      cases hb : code.val.testBit (8-(i.val*3+i.val)) <;>
        simpa [decodedUpperWideCell,upperWideCellBounds,upperWideHalfInterval,upperWideEntry,
          RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,hb] using H
    · cases hb : code.val.testBit (8-(i.val*3+j.val)) <;>
        simpa [decodedUpperWideCell,upperWideCellBounds,upperWideHalfInterval,upperWideEntry,
          RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,he,hb] using H

private theorem publicHessianCellInBox (code : Fin 512) (Y : Triple)
    (h : publicHessianCellBounds code.val Y) : UpperWideWindowBox Y := by
  intro i j
  have H := h i j
  change (if i=j then -(133/200:ℝ)≤Y i j ∧ Y i j≤ -(11/20:ℝ)
      else (151/200:ℝ)≤Y i j ∧ Y i j≤22/25)
  split_ifs at H ⊢ <;> norm_num at H <;> constructor <;> linarith only [H.1,H.2]

theorem solution (p : ℝ) (Y Z : Fin 3 → Fin 3 → ℝ) :
    (199/50:ℝ)≤p → p≤4 →
    (∀ i j, if i=j then -(133/200:ℝ)≤Y i j ∧ Y i j≤ -(11/20:ℝ)
      else (151/200:ℝ)≤Y i j ∧ Y i j≤22/25) →
    ((Z 0 0 + Z 1 1 + Z 2 2)/3=0 ∧
      (Z 0 1 + Z 0 2 + Z 1 0 + Z 1 2 + Z 2 0 + Z 2 1)/6=0) →
    0≤deficitHessian p (cyclicConstant p) Y Z := by
  intro hp hp' hY hZ
  change UpperWideWindowBox Y at hY
  change TransverseDirection Z at hZ
  have hK : (729/500:ℝ)≤cyclicConstant p := by
    linarith only [(HlawkaSchatten.DiagonalCutoff4.upper_window_scalar_bounds p hp hp').1]
  have hK' := HlawkaSchatten.DiagonalCutoff4.upper_window_cyclic_upper p hp hp'
  obtain ⟨code,hC⟩ := upperWideBox_cell hY
  obtain ⟨i,r,hr⟩ := upperWideHessianOrbitCover code
  let e := HlawkaSchatten.DiagonalCutoff4.permutation3 r
  have hY' := (publicHessianCellBounds_iff _ _).mpr (upperWideCell_conjugate e hC hr)
  fin_cases i
  · have H := Hlawka398.h0 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h0 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h0 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h0 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h0 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h0 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h1 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h1 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h1 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h1 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h1 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h1 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h2 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h2 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h2 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h2 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h2 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h2 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h3 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h3 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h3 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h3 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h3 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h3 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h4 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h4 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h4 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h4 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h4 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h4 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h5 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h5 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h5 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h5 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h5 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h5 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h6 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h6 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h6 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h6 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h6 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h6 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h7 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h7 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h7 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h7 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h7 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h7 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h8 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h8 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h8 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h8 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h8 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h8 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h9 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h9 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h9 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h9 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h9 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h9 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h10 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h10 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h10 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h10 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h10 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h10 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h11 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h11 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h11 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h11 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h11 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h11 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h12 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h12 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h12 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h12 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h12 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h12 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h13 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h13 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h13 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h13 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h13 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h13 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h14 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h14 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h14 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h14 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h14 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h14 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h15 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h15 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h15 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h15 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h15 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h15 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h16 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h16 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h16 2 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h16 3 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h16 4 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h16 5 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h17 0 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
  · have H := Hlawka398.h17 1 p (cyclicConstant p) (conjugate e Y) (conjugate e Z)
      hp hp' hK hK' (transverse_conjugate e hZ) hY'
    rwa [deficitHessian_conjugate] at H
#print axioms solution
