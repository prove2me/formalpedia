-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p011_b036
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T23:59:06.804984+00:00
-- url     : https://prove2.me/submissions/4fb2eaab-885c-4a28-bd6a-5a865ce6bd6a

import Theorems.hex_bf.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311086_s0
import Theorems.hex_36.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311086_s1
import Theorems.hex_c7.hex_ce.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311086_s2
import Theorems.hex_36.hex_00.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311086_s3
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c311086 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]]) : False := by
  have h0 := collision_c311086_s0 p hpa hpb X hX
  have h1 := collision_c311086_s1 p hpa hpb X hX h0
  have h2 := collision_c311086_s2 p hpa hpb X hX h1
  exact collision_c311086_s3 p hpa hpb X hX h2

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
namespace HlawkaSchatten.DiagonalRealBundle
theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem collision_support_c311085_s0_2 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (786460373/2000000000 : ℝ)*x 0 + (-3224433879/10000000000 : ℝ)*x 1 + (-344801613/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (786460373/2000000000 : ℝ)^9 ≤ (6023676761487/20000000000000 : ℝ)^7 := by
    have hnat : (786460373 : ℕ)^9*20000000000000^7 ≤ 6023676761487^7*2000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      786460373 2000000000 6023676761487 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3224433879/10000000000 : ℝ)^9 ≤ (2916900564499/12500000000000 : ℝ)^7 := by
    have hnat : (3224433879 : ℕ)^9*12500000000000^7 ≤ 2916900564499^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3224433879 10000000000 2916900564499 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (344801613/625000000 : ℝ)^9 ≤ (11636602916167/25000000000000 : ℝ)^7 := by
    have hnat : (344801613 : ℕ)^9*25000000000000^7 ≤ 11636602916167^7*625000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      344801613 625000000 11636602916167 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(786460373/2000000000 : ℝ), (-3224433879/10000000000 : ℝ), (-344801613/625000000 : ℝ)] ![(6023676761487/20000000000000 : ℝ), (2916900564499/12500000000000 : ℝ), (11636602916167/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(786460373/2000000000 : ℝ)|^9 ≤ (6023676761487/20000000000000 : ℝ)^7
        have hw : |(786460373/2000000000 : ℝ)|=(786460373/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3224433879/10000000000 : ℝ)|^9 ≤ (2916900564499/12500000000000 : ℝ)^7
        have hw : |(-3224433879/10000000000 : ℝ)|=(3224433879/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-344801613/625000000 : ℝ)|^9 ≤ (11636602916167/25000000000000 : ℝ)^7
        have hw : |(-344801613/625000000 : ℝ)|=(344801613/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_6 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (3375452331/5000000000 : ℝ)*x 0 + (-274388161/1250000000 : ℝ)*x 1 + (3447028607/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3375452331/5000000000 : ℝ)^9 ≤ (7542551190033/12500000000000 : ℝ)^7 := by
    have hnat : (3375452331 : ℕ)^9*12500000000000^7 ≤ 7542551190033^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3375452331 5000000000 7542551190033 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (274388161/1250000000 : ℝ)^9 ≤ (3558276988679/25000000000000 : ℝ)^7 := by
    have hnat : (274388161 : ℕ)^9*25000000000000^7 ≤ 3558276988679^7*1250000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      274388161 1250000000 3558276988679 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3447028607/10000000000 : ℝ)^9 ≤ (12713241252683/50000000000000 : ℝ)^7 := by
    have hnat : (3447028607 : ℕ)^9*50000000000000^7 ≤ 12713241252683^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3447028607 10000000000 12713241252683 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3375452331/5000000000 : ℝ), (-274388161/1250000000 : ℝ), (3447028607/10000000000 : ℝ)] ![(7542551190033/12500000000000 : ℝ), (3558276988679/25000000000000 : ℝ), (12713241252683/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3375452331/5000000000 : ℝ)|^9 ≤ (7542551190033/12500000000000 : ℝ)^7
        have hw : |(3375452331/5000000000 : ℝ)|=(3375452331/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-274388161/1250000000 : ℝ)|^9 ≤ (3558276988679/25000000000000 : ℝ)^7
        have hw : |(-274388161/1250000000 : ℝ)|=(274388161/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3447028607/10000000000 : ℝ)|^9 ≤ (12713241252683/50000000000000 : ℝ)^7
        have hw : |(3447028607/10000000000 : ℝ)|=(3447028607/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_7 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-24905961/156250000 : ℝ)*x 0 + (-399487437/500000000 : ℝ)*x 1 + (1180600789/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (24905961/156250000 : ℝ)^9 ≤ (147380960669/1562500000000 : ℝ)^7 := by
    have hnat : (24905961 : ℕ)^9*1562500000000^7 ≤ 147380960669^7*156250000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      24905961 156250000 147380960669 1562500000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (399487437/500000000 : ℝ)^9 ≤ (37467563050193/50000000000000 : ℝ)^7 := by
    have hnat : (399487437 : ℕ)^9*50000000000000^7 ≤ 37467563050193^7*500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      399487437 500000000 37467563050193 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1180600789/5000000000 : ℝ)^9 ≤ (15632492398031/100000000000000 : ℝ)^7 := by
    have hnat : (1180600789 : ℕ)^9*100000000000000^7 ≤ 15632492398031^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1180600789 5000000000 15632492398031 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-24905961/156250000 : ℝ), (-399487437/500000000 : ℝ), (1180600789/5000000000 : ℝ)] ![(147380960669/1562500000000 : ℝ), (37467563050193/50000000000000 : ℝ), (15632492398031/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-24905961/156250000 : ℝ)|^9 ≤ (147380960669/1562500000000 : ℝ)^7
        have hw : |(-24905961/156250000 : ℝ)|=(24905961/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-399487437/500000000 : ℝ)|^9 ≤ (37467563050193/50000000000000 : ℝ)^7
        have hw : |(-399487437/500000000 : ℝ)|=(399487437/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1180600789/5000000000 : ℝ)|^9 ≤ (15632492398031/100000000000000 : ℝ)^7
        have hw : |(1180600789/5000000000 : ℝ)|=(1180600789/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_8 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2841013843/5000000000 : ℝ)*x 0 + (2553567571/10000000000 : ℝ)*x 1 + (4357166349/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2841013843/5000000000 : ℝ)^9 ≤ (48346099802027/100000000000000 : ℝ)^7 := by
    have hnat : (2841013843 : ℕ)^9*100000000000000^7 ≤ 48346099802027^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2841013843 5000000000 48346099802027 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2553567571/10000000000 : ℝ)^9 ≤ (2161080264221/12500000000000 : ℝ)^7 := by
    have hnat : (2553567571 : ℕ)^9*12500000000000^7 ≤ 2161080264221^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2553567571 10000000000 2161080264221 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4357166349/10000000000 : ℝ)^9 ≤ (17182629036177/50000000000000 : ℝ)^7 := by
    have hnat : (4357166349 : ℕ)^9*50000000000000^7 ≤ 17182629036177^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4357166349 10000000000 17182629036177 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2841013843/5000000000 : ℝ), (2553567571/10000000000 : ℝ), (4357166349/10000000000 : ℝ)] ![(48346099802027/100000000000000 : ℝ), (2161080264221/12500000000000 : ℝ), (17182629036177/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2841013843/5000000000 : ℝ)|^9 ≤ (48346099802027/100000000000000 : ℝ)^7
        have hw : |(2841013843/5000000000 : ℝ)|=(2841013843/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2553567571/10000000000 : ℝ)|^9 ≤ (2161080264221/12500000000000 : ℝ)^7
        have hw : |(2553567571/10000000000 : ℝ)|=(2553567571/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4357166349/10000000000 : ℝ)|^9 ≤ (17182629036177/50000000000000 : ℝ)^7
        have hw : |(4357166349/10000000000 : ℝ)|=(4357166349/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_9 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1035971137/2500000000 : ℝ)*x 0 + (-1356792367/5000000000 : ℝ)*x 1 + (-5749765037/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1035971137/2500000000 : ℝ)^9 ≤ (644355503093/2000000000000 : ℝ)^7 := by
    have hnat : (1035971137 : ℕ)^9*2000000000000^7 ≤ 644355503093^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1035971137 2500000000 644355503093 2000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1356792367/5000000000 : ℝ)^9 ≤ (3738769029731/20000000000000 : ℝ)^7 := by
    have hnat : (1356792367 : ℕ)^9*20000000000000^7 ≤ 3738769029731^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1356792367 5000000000 3738769029731 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5749765037/10000000000 : ℝ)^9 ≤ (24544189839289/50000000000000 : ℝ)^7 := by
    have hnat : (5749765037 : ℕ)^9*50000000000000^7 ≤ 24544189839289^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5749765037 10000000000 24544189839289 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1035971137/2500000000 : ℝ), (-1356792367/5000000000 : ℝ), (-5749765037/10000000000 : ℝ)] ![(644355503093/2000000000000 : ℝ), (3738769029731/20000000000000 : ℝ), (24544189839289/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1035971137/2500000000 : ℝ)|^9 ≤ (644355503093/2000000000000 : ℝ)^7
        have hw : |(1035971137/2500000000 : ℝ)|=(1035971137/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1356792367/5000000000 : ℝ)|^9 ≤ (3738769029731/20000000000000 : ℝ)^7
        have hw : |(-1356792367/5000000000 : ℝ)|=(1356792367/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5749765037/10000000000 : ℝ)|^9 ≤ (24544189839289/50000000000000 : ℝ)^7
        have hw : |(-5749765037/10000000000 : ℝ)|=(5749765037/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_13 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1626716537/2000000000 : ℝ)*x 0 + (-94954107/1250000000 : ℝ)*x 1 + (88289301/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1626716537/2000000000 : ℝ)^9 ≤ (2396062602813/3125000000000 : ℝ)^7 := by
    have hnat : (1626716537 : ℕ)^9*3125000000000^7 ≤ 2396062602813^7*2000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1626716537 2000000000 2396062602813 3125000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (94954107/1250000000 : ℝ)^9 ≤ (1818637921107/50000000000000 : ℝ)^7 := by
    have hnat : (94954107 : ℕ)^9*50000000000000^7 ≤ 1818637921107^7*1250000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      94954107 1250000000 1818637921107 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (88289301/312500000 : ℝ)^9 ≤ (9844360426129/50000000000000 : ℝ)^7 := by
    have hnat : (88289301 : ℕ)^9*50000000000000^7 ≤ 9844360426129^7*312500000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      88289301 312500000 9844360426129 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1626716537/2000000000 : ℝ), (-94954107/1250000000 : ℝ), (88289301/312500000 : ℝ)] ![(2396062602813/3125000000000 : ℝ), (1818637921107/50000000000000 : ℝ), (9844360426129/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1626716537/2000000000 : ℝ)|^9 ≤ (2396062602813/3125000000000 : ℝ)^7
        have hw : |(1626716537/2000000000 : ℝ)|=(1626716537/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-94954107/1250000000 : ℝ)|^9 ≤ (1818637921107/50000000000000 : ℝ)^7
        have hw : |(-94954107/1250000000 : ℝ)|=(94954107/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(88289301/312500000 : ℝ)|^9 ≤ (9844360426129/50000000000000 : ℝ)^7
        have hw : |(88289301/312500000 : ℝ)|=(88289301/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_14 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-482437153/2500000000 : ℝ)*x 0 + (-7355850137/10000000000 : ℝ)*x 1 + (23376389/80000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (482437153/2500000000 : ℝ)^9 ≤ (12060299436509/100000000000000 : ℝ)^7 := by
    have hnat : (482437153 : ℕ)^9*100000000000000^7 ≤ 12060299436509^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      482437153 2500000000 12060299436509 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7355850137/10000000000 : ℝ)^9 ≤ (13475906057007/20000000000000 : ℝ)^7 := by
    have hnat : (7355850137 : ℕ)^9*20000000000000^7 ≤ 13475906057007^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7355850137 10000000000 13475906057007 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (23376389/80000000 : ℝ)^9 ≤ (2570021282833/12500000000000 : ℝ)^7 := by
    have hnat : (23376389 : ℕ)^9*12500000000000^7 ≤ 2570021282833^7*80000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      23376389 80000000 2570021282833 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-482437153/2500000000 : ℝ), (-7355850137/10000000000 : ℝ), (23376389/80000000 : ℝ)] ![(12060299436509/100000000000000 : ℝ), (13475906057007/20000000000000 : ℝ), (2570021282833/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-482437153/2500000000 : ℝ)|^9 ≤ (12060299436509/100000000000000 : ℝ)^7
        have hw : |(-482437153/2500000000 : ℝ)|=(482437153/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-7355850137/10000000000 : ℝ)|^9 ≤ (13475906057007/20000000000000 : ℝ)^7
        have hw : |(-7355850137/10000000000 : ℝ)|=(7355850137/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(23376389/80000000 : ℝ)|^9 ≤ (2570021282833/12500000000000 : ℝ)^7
        have hw : |(23376389/80000000 : ℝ)|=(23376389/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_15 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (603013451/1250000000 : ℝ)*x 0 + (1477901199/5000000000 : ℝ)*x 1 + (4899798707/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (603013451/1250000000 : ℝ)^9 ≤ (7834200692869/20000000000000 : ℝ)^7 := by
    have hnat : (603013451 : ℕ)^9*20000000000000^7 ≤ 7834200692869^7*1250000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      603013451 1250000000 7834200692869 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1477901199/5000000000 : ℝ)^9 ≤ (20866028504193/100000000000000 : ℝ)^7 := by
    have hnat : (1477901199 : ℕ)^9*100000000000000^7 ≤ 20866028504193^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1477901199 5000000000 20866028504193 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4899798707/10000000000 : ℝ)^9 ≤ (39962968025767/100000000000000 : ℝ)^7 := by
    have hnat : (4899798707 : ℕ)^9*100000000000000^7 ≤ 39962968025767^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4899798707 10000000000 39962968025767 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(603013451/1250000000 : ℝ), (1477901199/5000000000 : ℝ), (4899798707/10000000000 : ℝ)] ![(7834200692869/20000000000000 : ℝ), (20866028504193/100000000000000 : ℝ), (39962968025767/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(603013451/1250000000 : ℝ)|^9 ≤ (7834200692869/20000000000000 : ℝ)^7
        have hw : |(603013451/1250000000 : ℝ)|=(603013451/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1477901199/5000000000 : ℝ)|^9 ≤ (20866028504193/100000000000000 : ℝ)^7
        have hw : |(1477901199/5000000000 : ℝ)|=(1477901199/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4899798707/10000000000 : ℝ)|^9 ≤ (39962968025767/100000000000000 : ℝ)^7
        have hw : |(4899798707/10000000000 : ℝ)|=(4899798707/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_16 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2020812409/5000000000 : ℝ)*x 0 + (-3046205899/10000000000 : ℝ)*x 1 + (-111375469/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2020812409/5000000000 : ℝ)^9 ≤ (15599598740613/50000000000000 : ℝ)^7 := by
    have hnat : (2020812409 : ℕ)^9*50000000000000^7 ≤ 15599598740613^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2020812409 5000000000 15599598740613 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3046205899/10000000000 : ℝ)^9 ≤ (21690117217647/100000000000000 : ℝ)^7 := by
    have hnat : (3046205899 : ℕ)^9*100000000000000^7 ≤ 21690117217647^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3046205899 10000000000 21690117217647 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (111375469/200000000 : ℝ)^9 ≤ (47110685287433/100000000000000 : ℝ)^7 := by
    have hnat : (111375469 : ℕ)^9*100000000000000^7 ≤ 47110685287433^7*200000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      111375469 200000000 47110685287433 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2020812409/5000000000 : ℝ), (-3046205899/10000000000 : ℝ), (-111375469/200000000 : ℝ)] ![(15599598740613/50000000000000 : ℝ), (21690117217647/100000000000000 : ℝ), (47110685287433/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2020812409/5000000000 : ℝ)|^9 ≤ (15599598740613/50000000000000 : ℝ)^7
        have hw : |(2020812409/5000000000 : ℝ)|=(2020812409/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3046205899/10000000000 : ℝ)|^9 ≤ (21690117217647/100000000000000 : ℝ)^7
        have hw : |(-3046205899/10000000000 : ℝ)|=(3046205899/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-111375469/200000000 : ℝ)|^9 ≤ (47110685287433/100000000000000 : ℝ)^7
        have hw : |(-111375469/200000000 : ℝ)|=(111375469/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_20 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2045191619/2500000000 : ℝ)*x 0 + (-88467637/625000000 : ℝ)*x 1 + (561446229/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2045191619/2500000000 : ℝ)^9 ≤ (19311588696499/25000000000000 : ℝ)^7 := by
    have hnat : (2045191619 : ℕ)^9*25000000000000^7 ≤ 19311588696499^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2045191619 2500000000 19311588696499 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (88467637/625000000 : ℝ)^9 ≤ (2024163915983/25000000000000 : ℝ)^7 := by
    have hnat : (88467637 : ℕ)^9*25000000000000^7 ≤ 2024163915983^7*625000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      88467637 625000000 2024163915983 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (561446229/2500000000 : ℝ)^9 ≤ (7328494768521/50000000000000 : ℝ)^7 := by
    have hnat : (561446229 : ℕ)^9*50000000000000^7 ≤ 7328494768521^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      561446229 2500000000 7328494768521 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2045191619/2500000000 : ℝ), (-88467637/625000000 : ℝ), (561446229/2500000000 : ℝ)] ![(19311588696499/25000000000000 : ℝ), (2024163915983/25000000000000 : ℝ), (7328494768521/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2045191619/2500000000 : ℝ)|^9 ≤ (19311588696499/25000000000000 : ℝ)^7
        have hw : |(2045191619/2500000000 : ℝ)|=(2045191619/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-88467637/625000000 : ℝ)|^9 ≤ (2024163915983/25000000000000 : ℝ)^7
        have hw : |(-88467637/625000000 : ℝ)|=(88467637/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(561446229/2500000000 : ℝ)|^9 ≤ (7328494768521/50000000000000 : ℝ)^7
        have hw : |(561446229/2500000000 : ℝ)|=(561446229/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_21 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-1499445861/10000000000 : ℝ)*x 0 + (-7822593717/10000000000 : ℝ)*x 1 + (2675268837/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1499445861/10000000000 : ℝ)^9 ≤ (1089914566689/12500000000000 : ℝ)^7 := by
    have hnat : (1499445861 : ℕ)^9*12500000000000^7 ≤ 1089914566689^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1499445861 10000000000 1089914566689 12500000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7822593717/10000000000 : ℝ)^9 ≤ (36462762776107/50000000000000 : ℝ)^7 := by
    have hnat : (7822593717 : ℕ)^9*50000000000000^7 ≤ 36462762776107^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7822593717 10000000000 36462762776107 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2675268837/10000000000 : ℝ)^9 ≤ (18355157912233/100000000000000 : ℝ)^7 := by
    have hnat : (2675268837 : ℕ)^9*100000000000000^7 ≤ 18355157912233^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2675268837 10000000000 18355157912233 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1499445861/10000000000 : ℝ), (-7822593717/10000000000 : ℝ), (2675268837/10000000000 : ℝ)] ![(1089914566689/12500000000000 : ℝ), (36462762776107/50000000000000 : ℝ), (18355157912233/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1499445861/10000000000 : ℝ)|^9 ≤ (1089914566689/12500000000000 : ℝ)^7
        have hw : |(-1499445861/10000000000 : ℝ)|=(1499445861/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-7822593717/10000000000 : ℝ)|^9 ≤ (36462762776107/50000000000000 : ℝ)^7
        have hw : |(-7822593717/10000000000 : ℝ)|=(7822593717/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2675268837/10000000000 : ℝ)|^9 ≤ (18355157912233/100000000000000 : ℝ)^7
        have hw : |(2675268837/10000000000 : ℝ)|=(2675268837/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_22 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1526817047/2500000000 : ℝ)*x 0 + (514017937/2000000000 : ℝ)*x 1 + (967862083/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1526817047/2500000000 : ℝ)^9 ≤ (26523474942389/50000000000000 : ℝ)^7 := by
    have hnat : (1526817047 : ℕ)^9*50000000000000^7 ≤ 26523474942389^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1526817047 2500000000 26523474942389 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (514017937/2000000000 : ℝ)^9 ≤ (3486519255917/20000000000000 : ℝ)^7 := by
    have hnat : (514017937 : ℕ)^9*20000000000000^7 ≤ 3486519255917^7*2000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      514017937 2000000000 3486519255917 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (967862083/2500000000 : ℝ)^9 ≤ (29520453827353/100000000000000 : ℝ)^7 := by
    have hnat : (967862083 : ℕ)^9*100000000000000^7 ≤ 29520453827353^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      967862083 2500000000 29520453827353 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1526817047/2500000000 : ℝ), (514017937/2000000000 : ℝ), (967862083/2500000000 : ℝ)] ![(26523474942389/50000000000000 : ℝ), (3486519255917/20000000000000 : ℝ), (29520453827353/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1526817047/2500000000 : ℝ)|^9 ≤ (26523474942389/50000000000000 : ℝ)^7
        have hw : |(1526817047/2500000000 : ℝ)|=(1526817047/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(514017937/2000000000 : ℝ)|^9 ≤ (3486519255917/20000000000000 : ℝ)^7
        have hw : |(514017937/2000000000 : ℝ)|=(514017937/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(967862083/2500000000 : ℝ)|^9 ≤ (29520453827353/100000000000000 : ℝ)^7
        have hw : |(967862083/2500000000 : ℝ)|=(967862083/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_23 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (3524820327/10000000000 : ℝ)*x 0 + (-1664154107/5000000000 : ℝ)*x 1 + (-2894853471/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3524820327/10000000000 : ℝ)^9 ≤ (6541653851779/25000000000000 : ℝ)^7 := by
    have hnat : (3524820327 : ℕ)^9*25000000000000^7 ≤ 6541653851779^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3524820327 10000000000 6541653851779 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1664154107/5000000000 : ℝ)^9 ≤ (24306138927537/100000000000000 : ℝ)^7 := by
    have hnat : (1664154107 : ℕ)^9*100000000000000^7 ≤ 24306138927537^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1664154107 5000000000 24306138927537 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2894853471/5000000000 : ℝ)^9 ≤ (9905449129829/20000000000000 : ℝ)^7 := by
    have hnat : (2894853471 : ℕ)^9*20000000000000^7 ≤ 9905449129829^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2894853471 5000000000 9905449129829 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3524820327/10000000000 : ℝ), (-1664154107/5000000000 : ℝ), (-2894853471/5000000000 : ℝ)] ![(6541653851779/25000000000000 : ℝ), (24306138927537/100000000000000 : ℝ), (9905449129829/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3524820327/10000000000 : ℝ)|^9 ≤ (6541653851779/25000000000000 : ℝ)^7
        have hw : |(3524820327/10000000000 : ℝ)|=(3524820327/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1664154107/5000000000 : ℝ)|^9 ≤ (24306138927537/100000000000000 : ℝ)^7
        have hw : |(-1664154107/5000000000 : ℝ)|=(1664154107/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2894853471/5000000000 : ℝ)|^9 ≤ (9905449129829/20000000000000 : ℝ)^7
        have hw : |(-2894853471/5000000000 : ℝ)|=(2894853471/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s0_27 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (512950559/625000000 : ℝ)*x 0 + (-832394543/10000000000 : ℝ)*x 1 + (1336847033/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (512950559/625000000 : ℝ)^9 ≤ (7756752169517/10000000000000 : ℝ)^7 := by
    have hnat : (512950559 : ℕ)^9*10000000000000^7 ≤ 7756752169517^7*625000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      512950559 625000000 7756752169517 10000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (832394543/10000000000 : ℝ)^9 ≤ (4091210826527/100000000000000 : ℝ)^7 := by
    have hnat : (832394543 : ℕ)^9*100000000000000^7 ≤ 4091210826527^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      832394543 10000000000 4091210826527 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1336847033/5000000000 : ℝ)^9 ≤ (4585316867719/25000000000000 : ℝ)^7 := by
    have hnat : (1336847033 : ℕ)^9*25000000000000^7 ≤ 4585316867719^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1336847033 5000000000 4585316867719 25000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(512950559/625000000 : ℝ), (-832394543/10000000000 : ℝ), (1336847033/5000000000 : ℝ)] ![(7756752169517/10000000000000 : ℝ), (4091210826527/100000000000000 : ℝ), (4585316867719/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(512950559/625000000 : ℝ)|^9 ≤ (7756752169517/10000000000000 : ℝ)^7
        have hw : |(512950559/625000000 : ℝ)|=(512950559/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-832394543/10000000000 : ℝ)|^9 ≤ (4091210826527/100000000000000 : ℝ)^7
        have hw : |(-832394543/10000000000 : ℝ)|=(832394543/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1336847033/5000000000 : ℝ)|^9 ≤ (4585316867719/25000000000000 : ℝ)^7
        have hw : |(1336847033/5000000000 : ℝ)|=(1336847033/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s1_0 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (-3260186393/10000000000 : ℝ)*x 0 + (-5463049673/10000000000 : ℝ)*x 1 + (989399801/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3260186393/10000000000 : ℝ)^9 ≤ (46227337243/195312500000 : ℝ)^7 := by
    have hnat : (3260186393 : ℕ)^9*195312500000^7 ≤ 46227337243^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3260186393 10000000000 46227337243 195312500000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5463049673/10000000000 : ℝ)^9 ≤ (22981936744301/50000000000000 : ℝ)^7 := by
    have hnat : (5463049673 : ℕ)^9*50000000000000^7 ≤ 22981936744301^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5463049673 10000000000 22981936744301 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (989399801/2500000000 : ℝ)^9 ≤ (15183864919771/50000000000000 : ℝ)^7 := by
    have hnat : (989399801 : ℕ)^9*50000000000000^7 ≤ 15183864919771^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      989399801 2500000000 15183864919771 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-3260186393/10000000000 : ℝ), (-5463049673/10000000000 : ℝ), (989399801/2500000000 : ℝ)] ![(46227337243/195312500000 : ℝ), (22981936744301/50000000000000 : ℝ), (15183864919771/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-3260186393/10000000000 : ℝ)|^9 ≤ (46227337243/195312500000 : ℝ)^7
        have hw : |(-3260186393/10000000000 : ℝ)|=(3260186393/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-5463049673/10000000000 : ℝ)|^9 ≤ (22981936744301/50000000000000 : ℝ)^7
        have hw : |(-5463049673/10000000000 : ℝ)|=(5463049673/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(989399801/2500000000 : ℝ)|^9 ≤ (15183864919771/50000000000000 : ℝ)^7
        have hw : |(989399801/2500000000 : ℝ)|=(989399801/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s1_1 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (2615752373/5000000000 : ℝ)*x 0 + (3347142077/10000000000 : ℝ)*x 1 + (4126331289/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2615752373/5000000000 : ℝ)^9 ≤ (21737231706891/50000000000000 : ℝ)^7 := by
    have hnat : (2615752373 : ℕ)^9*50000000000000^7 ≤ 21737231706891^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2615752373 5000000000 21737231706891 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3347142077/10000000000 : ℝ)^9 ≤ (24483119982271/100000000000000 : ℝ)^7 := by
    have hnat : (3347142077 : ℕ)^9*100000000000000^7 ≤ 24483119982271^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3347142077 10000000000 24483119982271 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4126331289/10000000000 : ℝ)^9 ≤ (16021208295889/50000000000000 : ℝ)^7 := by
    have hnat : (4126331289 : ℕ)^9*50000000000000^7 ≤ 16021208295889^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4126331289 10000000000 16021208295889 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2615752373/5000000000 : ℝ), (3347142077/10000000000 : ℝ), (4126331289/10000000000 : ℝ)] ![(21737231706891/50000000000000 : ℝ), (24483119982271/100000000000000 : ℝ), (16021208295889/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2615752373/5000000000 : ℝ)|^9 ≤ (21737231706891/50000000000000 : ℝ)^7
        have hw : |(2615752373/5000000000 : ℝ)|=(2615752373/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3347142077/10000000000 : ℝ)|^9 ≤ (24483119982271/100000000000000 : ℝ)^7
        have hw : |(3347142077/10000000000 : ℝ)|=(3347142077/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4126331289/10000000000 : ℝ)|^9 ≤ (16021208295889/50000000000000 : ℝ)^7
        have hw : |(4126331289/10000000000 : ℝ)|=(4126331289/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s1_2 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (1996610219/5000000000 : ℝ)*x 0 + (-156264369/400000000 : ℝ)*x 1 + (-1211860621/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1996610219/5000000000 : ℝ)^9 ≤ (15359803395509/50000000000000 : ℝ)^7 := by
    have hnat : (1996610219 : ℕ)^9*50000000000000^7 ≤ 15359803395509^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1996610219 5000000000 15359803395509 50000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (156264369/400000000 : ℝ)^9 ≤ (5973122028399/20000000000000 : ℝ)^7 := by
    have hnat : (156264369 : ℕ)^9*20000000000000^7 ≤ 5973122028399^7*400000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      156264369 400000000 5973122028399 20000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1211860621/2500000000 : ℝ)^9 ≤ (39414783050301/100000000000000 : ℝ)^7 := by
    have hnat : (1211860621 : ℕ)^9*100000000000000^7 ≤ 39414783050301^7*2500000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1211860621 2500000000 39414783050301 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1996610219/5000000000 : ℝ), (-156264369/400000000 : ℝ), (-1211860621/2500000000 : ℝ)] ![(15359803395509/50000000000000 : ℝ), (5973122028399/20000000000000 : ℝ), (39414783050301/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1996610219/5000000000 : ℝ)|^9 ≤ (15359803395509/50000000000000 : ℝ)^7
        have hw : |(1996610219/5000000000 : ℝ)|=(1996610219/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-156264369/400000000 : ℝ)|^9 ≤ (5973122028399/20000000000000 : ℝ)^7
        have hw : |(-156264369/400000000 : ℝ)|=(156264369/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1211860621/2500000000 : ℝ)|^9 ≤ (39414783050301/100000000000000 : ℝ)^7
        have hw : |(-1211860621/2500000000 : ℝ)|=(1211860621/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311085_s1_6 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) (x : Fin 3 → ℝ) :
    (4758519763/10000000000 : ℝ)*x 0 + (-2118198533/5000000000 : ℝ)*x 1 + (1876633009/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4758519763/10000000000 : ℝ)^9 ≤ (38487613723619/100000000000000 : ℝ)^7 := by
    have hnat : (4758519763 : ℕ)^9*100000000000000^7 ≤ 38487613723619^7*10000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4758519763 10000000000 38487613723619 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2118198533/5000000000 : ℝ)^9 ≤ (3314547714881/10000000000000 : ℝ)^7 := by
    have hnat : (2118198533 : ℕ)^9*10000000000000^7 ≤ 3314547714881^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2118198533 5000000000 3314547714881 10000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1876633009/5000000000 : ℝ)^9 ≤ (28366909114417/100000000000000 : ℝ)^7 := by
    have hnat : (1876633009 : ℕ)^9*100000000000000^7 ≤ 28366909114417^7*5000000000^9 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1876633009 5000000000 28366909114417 100000000000000 9 7 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (9/2 : ℝ)) 9 7 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4758519763/10000000000 : ℝ), (-2118198533/5000000000 : ℝ), (1876633009/5000000000 : ℝ)] ![(38487613723619/100000000000000 : ℝ), (3314547714881/10000000000000 : ℝ), (28366909114417/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4758519763/10000000000 : ℝ)|^9 ≤ (38487613723619/100000000000000 : ℝ)^7
        have hw : |(4758519763/10000000000 : ℝ)|=(4758519763/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2118198533/5000000000 : ℝ)|^9 ≤ (3314547714881/10000000000000 : ℝ)^7
        have hw : |(-2118198533/5000000000 : ℝ)|=(2118198533/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1876633009/5000000000 : ℝ)|^9 ≤ (28366909114417/100000000000000 : ℝ)^7
        have hw : |(1876633009/5000000000 : ℝ)|=(1876633009/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c311085 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (19517/25000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (19517/25000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (19517/25000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (19517/25000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (19517/25000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (19517/25000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base3 : ((1 : ℝ)*N 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have base22 : ((-1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).1]
  have base27 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 1 0+(1 : ℝ)*X 2 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [(f.column 0).2]
  have base33 : ((-1 : ℝ)*N 1+(-1 : ℝ)*N 2+(1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 0,f.sum]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base49 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 2 0) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base59 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.1]
  have base62 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base63 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base64 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base65 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base66 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base67 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base68 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base69 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base70 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base71 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base72 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base73 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base74 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base75 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base76 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base77 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base78 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base79 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base80 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base81 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base82 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base83 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base84 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base85 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base86 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base87 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base88 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base89 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base90 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base91 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base92 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have base93 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have s0_pow0 : (1 : ℝ) ^ (71/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^71 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^71*1^16 ≤ 1^16*1^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (2338125084112429/2000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (2338125084112429/2000000000000000 : ℝ)^71 := by
      have hnat : (2 : ℕ)^16*2000000000000000^71 ≤ 2338125084112429^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2338125084112429 2000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2338125084112429/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (12809149154094097/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12809149154094097/10000000000000000 : ℝ)^71 := by
      have hnat : (3 : ℕ)^16*10000000000000000^71 ≤ 12809149154094097^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12809149154094097 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12809149154094097/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (338125084112429/2000000000000000 : ℝ)) (beta := (69907733345747/625000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (71/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^71 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^71*1^16 ≤ 1^16*1^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (2338125084112429/2000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (2338125084112429/2000000000000000 : ℝ)^71 := by
      have hnat : (2 : ℕ)^16*2000000000000000^71 ≤ 2338125084112429^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2338125084112429 2000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2338125084112429/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (12809149154094097/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12809149154094097/10000000000000000 : ℝ)^71 := by
      have hnat : (3 : ℕ)^16*10000000000000000^71 ≤ 12809149154094097^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12809149154094097 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12809149154094097/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(338125084112429/2000000000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (338125084112429/2000000000000000 : ℝ)) (beta := (69907733345747/625000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(338125084112429/2000000000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (71/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^71 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^71*1^16 ≤ 1^16*1^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (2338125084112429/2000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (2338125084112429/2000000000000000 : ℝ)^71 := by
      have hnat : (2 : ℕ)^16*2000000000000000^71 ≤ 2338125084112429^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2338125084112429 2000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2338125084112429/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (12809149154094097/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12809149154094097/10000000000000000 : ℝ)^71 := by
      have hnat : (3 : ℕ)^16*10000000000000000^71 ≤ 12809149154094097^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12809149154094097 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12809149154094097/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(69907733345747/625000000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (338125084112429/2000000000000000 : ℝ)) (beta := (69907733345747/625000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(69907733345747/625000000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_2 : ((786460373/2000000000 : ℝ)*X 2 0+(-3224433879/10000000000 : ℝ)*X 2 1+(-344801613/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_6 : ((3375452331/5000000000 : ℝ)*X 0 0+(-274388161/1250000000 : ℝ)*X 0 1+(3447028607/10000000000 : ℝ)*X 0 2+(3375452331/5000000000 : ℝ)*X 1 0+(-274388161/1250000000 : ℝ)*X 1 1+(3447028607/10000000000 : ℝ)*X 1 2+(3375452331/5000000000 : ℝ)*X 2 0+(-274388161/1250000000 : ℝ)*X 2 1+(3447028607/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-24905961/156250000 : ℝ)*X 0 0+(-399487437/500000000 : ℝ)*X 0 1+(1180600789/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((2841013843/5000000000 : ℝ)*X 1 0+(2553567571/10000000000 : ℝ)*X 1 1+(4357166349/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((1035971137/2500000000 : ℝ)*X 2 0+(-1356792367/5000000000 : ℝ)*X 2 1+(-5749765037/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((1626716537/2000000000 : ℝ)*X 0 0+(-94954107/1250000000 : ℝ)*X 0 1+(88289301/312500000 : ℝ)*X 0 2+(1626716537/2000000000 : ℝ)*X 1 0+(-94954107/1250000000 : ℝ)*X 1 1+(88289301/312500000 : ℝ)*X 1 2+(1626716537/2000000000 : ℝ)*X 2 0+(-94954107/1250000000 : ℝ)*X 2 1+(88289301/312500000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-482437153/2500000000 : ℝ)*X 0 0+(-7355850137/10000000000 : ℝ)*X 0 1+(23376389/80000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((603013451/1250000000 : ℝ)*X 1 0+(1477901199/5000000000 : ℝ)*X 1 1+(4899798707/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((2020812409/5000000000 : ℝ)*X 2 0+(-3046205899/10000000000 : ℝ)*X 2 1+(-111375469/200000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((2045191619/2500000000 : ℝ)*X 0 0+(-88467637/625000000 : ℝ)*X 0 1+(561446229/2500000000 : ℝ)*X 0 2+(2045191619/2500000000 : ℝ)*X 1 0+(-88467637/625000000 : ℝ)*X 1 1+(561446229/2500000000 : ℝ)*X 1 2+(2045191619/2500000000 : ℝ)*X 2 0+(-88467637/625000000 : ℝ)*X 2 1+(561446229/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((-1499445861/10000000000 : ℝ)*X 0 0+(-7822593717/10000000000 : ℝ)*X 0 1+(2675268837/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((1526817047/2500000000 : ℝ)*X 1 0+(514017937/2000000000 : ℝ)*X 1 1+(967862083/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_23 : ((3524820327/10000000000 : ℝ)*X 2 0+(-1664154107/5000000000 : ℝ)*X 2 1+(-2894853471/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_27 : ((512950559/625000000 : ℝ)*X 0 0+(-832394543/10000000000 : ℝ)*X 0 1+(1336847033/5000000000 : ℝ)*X 0 2+(512950559/625000000 : ℝ)*X 1 0+(-832394543/10000000000 : ℝ)*X 1 1+(1336847033/5000000000 : ℝ)*X 1 2+(512950559/625000000 : ℝ)*X 2 0+(-832394543/10000000000 : ℝ)*X 2 1+(1336847033/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((15273/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15273/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (67077282541583772387933/5000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1428363325081/500000000000 : ℝ)*(base3) + (565243969647/500000000000 : ℝ)*(base40) + (2360314203337/1000000000000 : ℝ)*(base50) + (4700154796273/1000000000000 : ℝ)*(major_s0_0) + (4700154796273/1000000000000 : ℝ)*(major_s0_1) + (4700154796273/1000000000000 : ℝ)*(major_s0_2) + (13713047/500000000000 : ℝ)*(sp_s0_6) + (102193315277/15625000000 : ℝ)*(sp_s0_7) + (1174638738213/125000000000 : ℝ)*(sp_s0_8) + (6540370392117/1000000000000 : ℝ)*(sp_s0_9) + (1562722707/500000000000 : ℝ)*(sp_s0_13) + (4234351/100000000000 : ℝ)*(sp_s0_15) + (13355331/250000000000 : ℝ)*(sp_s0_21) + (11041387/200000000000 : ℝ)*(sp_s0_23) + (2859879521669/1000000000000 : ℝ)*(f.failure) + (1635106399763/250000000000 : ℝ)*(f.sum) + (1336344964900481/10000000000000000000000000000 : ℝ)*base63 + (94412511749069/625000000000000000000000000 : ℝ)*base65 + (379743342222883/2000000000000000000000000000 : ℝ)*base67 + (1112454846222883/2000000000000000000000000000 : ℝ)*base68 + (3913831806870689/10000000000000000000000000000 : ℝ)*base71 + (505735979749069/625000000000000000000000000 : ℝ)*base72 + (18900538563431/625000000000000000000000000 : ℝ)*base75 + (1163298206977117/2000000000000000000000000000 : ℝ)*base77 + (1612500921870689/10000000000000000000000000000 : ℝ)*base78 + (10797/25000000000000000 : ℝ)*base86 + (10797/25000000000000000 : ℝ)*base88 + (10797/25000000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((-1167/10000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(-1167/10000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (37264399953987409108161/5000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1243132357787/1000000000000 : ℝ)*(base40) + (54740312713/250000000000 : ℝ)*(base50) + (1345755617/12500000000 : ℝ)*(base59) + (4237268516059/1000000000000 : ℝ)*(major_s0_0) + (4237268516059/1000000000000 : ℝ)*(major_s0_1) + (4237268516059/1000000000000 : ℝ)*(major_s0_2) + (9170921/500000000000 : ℝ)*(sp_s0_8) + (227528157/1000000000000 : ℝ)*(sp_s0_9) + (2948152077383/500000000000 : ℝ)*(sp_s0_14) + (5896286768407/1000000000000 : ℝ)*(sp_s0_15) + (589605584711/100000000000 : ℝ)*(sp_s0_16) + (2578229437571/1000000000000 : ℝ)*(sp_s0_20) + (477741/500000000000 : ℝ)*(sp_s0_21) + (10867491/500000000000 : ℝ)*(sp_s0_23) + (2578229437571/1000000000000 : ℝ)*(f.failure) + (5896305110249/1000000000000 : ℝ)*(f.sum) + (2569694639603723/10000000000000000000000000000 : ℝ)*base63 + (71259045851073/625000000000000000000000000 : ℝ)*base64 + (381036008002689/2000000000000000000000000000 : ℝ)*base67 + (1237543624802689/2000000000000000000000000000 : ℝ)*base68 + (6802270297630613/10000000000000000000000000000 : ℝ)*base70 + (186063358836427/625000000000000000000000000 : ℝ)*base72 + (102653314023927/625000000000000000000000000 : ℝ)*base74 + (269072929597311/2000000000000000000000000000 : ℝ)*base77 + (10256702478630613/10000000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base80 + (4677/25000000000000000 : ℝ)*base87 + (4677/25000000000000000 : ℝ)*base89 + (4677/25000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(35309/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(35309/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (10105088284613680514397/1250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (218477087513/125000000000 : ℝ)*(base3) + (510372832667/200000000000 : ℝ)*(base40) + (1180010305473/500000000000 : ℝ)*(base50) + (61940425027/1000000000000 : ℝ)*(base59) + (1896916645543/250000000000 : ℝ)*(major_s0_0) + (1896916645543/250000000000 : ℝ)*(major_s0_1) + (1896916645543/250000000000 : ℝ)*(major_s0_2) + (25268889/250000000000 : ℝ)*(sp_s0_2) + (1108933/50000000000 : ℝ)*(sp_s0_7) + (30890871/500000000000 : ℝ)*(sp_s0_20) + (10558479012769/1000000000000 : ℝ)*(sp_s0_21) + (12306317891533/1000000000000 : ℝ)*(sp_s0_22) + (10558400115873/1000000000000 : ℝ)*(sp_s0_23) + (358618849547/125000000000 : ℝ)*(sp_s0_27) + (2308414639111/500000000000 : ℝ)*(f.failure) + (10558501191429/1000000000000 : ℝ)*(f.sum) + (1344045120909671/2500000000000000000000000000 : ℝ)*base63 + (1718040634219/9765625000000000000000000 : ℝ)*base65 + (147757165196053/500000000000000000000000000 : ℝ)*base67 + (83353863246053/500000000000000000000000000 : ℝ)*base68 + (553520298370201/2500000000000000000000000000 : ℝ)*base70 + (20187182006879/156250000000000000000000000 : ℝ)*base72 + (32563837879373/78125000000000000000000000 : ℝ)*base75 + (5600012653947/500000000000000000000000000 : ℝ)*base77 + (1359547461620201/2500000000000000000000000000 : ℝ)*base79 + (3657/12500000000000000 : ℝ)*base87 + (3657/12500000000000000 : ℝ)*base89 + (3657/12500000000000000 : ℝ)*base91 + hcertificate_margin
  have s1_pow0 : (15273/100000 : ℝ) ^ (71/16 : ℝ) ≤ (2391466551373123/10000000000000000000 : ℝ) := by
    have hpowers : (15273/100000 : ℝ)^71 ≤ (2391466551373123/10000000000000000000 : ℝ)^16 := by
      have hnat : (15273 : ℕ)^71*10000000000000000000^16 ≤ 2391466551373123^16*100000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        15273 100000 2391466551373123 10000000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (15273/100000 : ℝ)) (X := (2391466551373123/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (10002391466551373123/10000000000000000000 : ℝ) ≤ (5000269436063977/5000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (10002391466551373123/10000000000000000000 : ℝ)^16 ≤ (5000269436063977/5000000000000000 : ℝ)^71 := by
      have hnat : (10002391466551373123 : ℕ)^16*5000000000000000^71 ≤ 5000269436063977^71*10000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10002391466551373123 10000000000000000000 5000269436063977 5000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000269436063977/5000000000000000 : ℝ)) (X := (10002391466551373123/10000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (5002391466551373123/5000000000000000000 : ℝ) ≤ (2000215528892111/2000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (5002391466551373123/5000000000000000000 : ℝ)^16 ≤ (2000215528892111/2000000000000000 : ℝ)^71 := by
      have hnat : (5002391466551373123 : ℕ)^16*2000000000000000^71 ≤ 2000215528892111^71*5000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5002391466551373123 5000000000000000000 2000215528892111 2000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000215528892111/2000000000000000 : ℝ)) (X := (5002391466551373123/5000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(269436063977/763650000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(538772332601/1527300000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (15273/100000 : ℝ)) (alpha := (269436063977/763650000000000 : ℝ)) (beta := (538772332601/1527300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (15273/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(269436063977/763650000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(538772332601/1527300000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (1167/10000 : ℝ) ^ (71/16 : ℝ) ≤ (1449295418649759/20000000000000000000 : ℝ) := by
    have hpowers : (1167/10000 : ℝ)^71 ≤ (1449295418649759/20000000000000000000 : ℝ)^16 := by
      have hnat : (1167 : ℕ)^71*20000000000000000000^16 ≤ 1449295418649759^16*10000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1167 10000 1449295418649759 20000000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1167/10000 : ℝ)) (X := (1449295418649759/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (20001449295418649759/20000000000000000000 : ℝ) ≤ (10000163296309017/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (20001449295418649759/20000000000000000000 : ℝ)^16 ≤ (10000163296309017/10000000000000000 : ℝ)^71 := by
      have hnat : (20001449295418649759 : ℕ)^16*10000000000000000^71 ≤ 10000163296309017^71*20000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20001449295418649759 20000000000000000000 10000163296309017 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000163296309017/10000000000000000 : ℝ)) (X := (20001449295418649759/20000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (10001449295418649759/10000000000000000000 : ℝ) ≤ (10000326583452369/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (10001449295418649759/10000000000000000000 : ℝ)^16 ≤ (10000326583452369/10000000000000000 : ℝ)^71 := by
      have hnat : (10001449295418649759 : ℕ)^16*10000000000000000^71 ≤ 10000326583452369^71*10000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10001449295418649759 10000000000000000000 10000326583452369 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000326583452369/10000000000000000 : ℝ)) (X := (10001449295418649759/10000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(163296309017/1167000000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2))+(6803630973/48625000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (1167/10000 : ℝ)) (alpha := (163296309017/1167000000000000 : ℝ)) (beta := (6803630973/48625000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 1 (by
        change ((-1 : ℝ)*pair X 1 2) ≤ (1167/10000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(163296309017/1167000000000000 : ℝ)*((-1 : ℝ)*pair X 1 2)+(6803630973/48625000000000 : ℝ)*((1 : ℝ)*pair X 1 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (35309/100000 : ℝ) ^ (71/16 : ℝ) ≤ (985692704065993213/100000000000000000000 : ℝ) := by
    have hpowers : (35309/100000 : ℝ)^71 ≤ (985692704065993213/100000000000000000000 : ℝ)^16 := by
      have hnat : (35309 : ℕ)^71*100000000000000000000^16 ≤ 985692704065993213^16*100000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        35309 100000 985692704065993213 100000000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (35309/100000 : ℝ)) (X := (985692704065993213/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (100985692704065993213/100000000000000000000 : ℝ) ≤ (10022128479926029/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (100985692704065993213/100000000000000000000 : ℝ)^16 ≤ (10022128479926029/10000000000000000 : ℝ)^71 := by
      have hnat : (100985692704065993213 : ℕ)^16*10000000000000000^71 ≤ 10022128479926029^71*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100985692704065993213 100000000000000000000 10022128479926029 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10022128479926029/10000000000000000 : ℝ)) (X := (100985692704065993213/100000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (50985692704065993213/50000000000000000000 : ℝ) ≤ (5022045135548001/5000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (50985692704065993213/50000000000000000000 : ℝ)^16 ≤ (5022045135548001/5000000000000000 : ℝ)^71 := by
      have hnat : (50985692704065993213 : ℕ)^16*5000000000000000^71 ≤ 5022045135548001^71*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50985692704065993213 50000000000000000000 5022045135548001 5000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5022045135548001/5000000000000000 : ℝ)) (X := (50985692704065993213/50000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(22128479926029/3530900000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(21961791169973/3530900000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (35309/100000 : ℝ)) (alpha := (22128479926029/3530900000000000 : ℝ)) (beta := (21961791169973/3530900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (35309/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(22128479926029/3530900000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(21961791169973/3530900000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-3260186393/10000000000 : ℝ)*X 0 0+(-5463049673/10000000000 : ℝ)*X 0 1+(989399801/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((2615752373/5000000000 : ℝ)*X 1 0+(3347142077/10000000000 : ℝ)*X 1 1+(4126331289/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((1996610219/5000000000 : ℝ)*X 2 0+(-156264369/400000000 : ℝ)*X 2 1+(-1211860621/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((4758519763/10000000000 : ℝ)*X 0 0+(-2118198533/5000000000 : ℝ)*X 0 1+(1876633009/5000000000 : ℝ)*X 0 2+(4758519763/10000000000 : ℝ)*X 1 0+(-2118198533/5000000000 : ℝ)*X 1 1+(1876633009/5000000000 : ℝ)*X 1 2+(4758519763/10000000000 : ℝ)*X 2 0+(-2118198533/5000000000 : ℝ)*X 2 1+(1876633009/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311085_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-85761/12500 : ℝ) < ((-41087/25000 : ℝ)*P 0+(-41087/25000 : ℝ)*P 1+(-41087/25000 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-85761/12500 : ℝ) < (-9446728333960518113661968837707439/1398518165820000000000000000000000 : ℝ) := by norm_num
    linear_combination (2357/62500000000 : ℝ)*(base3) + (1993/500000000000 : ℝ)*(base22) + (14719/250000000000 : ℝ)*(base27) + (2201/500000000000 : ℝ)*(base33) + (339646670483/1000000000000 : ℝ)*(base40) + (10719/1000000000000 : ℝ)*(base43) + (54042995549/500000000000 : ℝ)*(base49) + (376828750949/1000000000000 : ℝ)*(base50) + (821739997799/500000000000 : ℝ)*(major_s1_0) + (1643479989281/1000000000000 : ℝ)*(major_s1_1) + (41087/25000 : ℝ)*(major_s1_2) + (562901059603/250000000000 : ℝ)*(sp_s1_0) + (2251604282441/1000000000000 : ℝ)*(sp_s1_1) + (281450528753/125000000000 : ℝ)*(sp_s1_2) + (249999975853/250000000000 : ℝ)*(sp_s1_6) + (2251604249131/1000000000000 : ℝ)*(f.sum) + (1207924964127660383/1716900125000000000000000000000 : ℝ)*base62 + (29707594594153/88272500000000000000000000 : ℝ)*base65 + (135531703695577/1167000000000000000000000000 : ℝ)*base66 + (47024995369839/176545000000000000000000000 : ℝ)*base68 + (12108848724872227489/26963717850000000000000000000000 : ℝ)*base71 + (156099781497763/381825000000000000000000000 : ℝ)*base72 + (17025204982737/48625000000000000000000000 : ℝ)*base74 + (402440557990663/381825000000000000000000000 : ℝ)*base77 + (4879391960813953487/5941197000000000000000000000000 : ℝ)*base78 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p011_b036 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (c : Fin 88) (hlo : 85 ≤ c.val) (hhi : c.val < 88)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=85 ∨ c=86 ∨ c=87 := by omega
  rcases hc with rfl|rfl|rfl
  · exact collision_c311085 p hpa (by linarith only [hpb]) X hX
  · exact collision_c311086 p hpa (by linarith only [hpb]) X hX
  · exact (hn87 rfl).elim

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (c : Fin 88) (hlo : 85 ≤ c.val) (hhi : c.val < 88)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p011_b036 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution
