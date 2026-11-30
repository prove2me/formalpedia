-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c309063_s4
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T22:05:25.056791+00:00
-- url     : https://prove2.me/submissions/1852445d-9ca7-41c9-97a5-318b8bffd92f

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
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
theorem collision_support_c309063_s4_s4_0 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-754943781/5000000000 : ℝ)*x 0 + (5442169347/10000000000 : ℝ)*x 1 + (685894833/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (754943781/5000000000 : ℝ)^35 ≤ (8623209466963/100000000000000 : ℝ)^27 := by
    have hnat : (754943781 : ℕ)^35*100000000000000^27 ≤ 8623209466963^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      754943781 5000000000 8623209466963 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5442169347/10000000000 : ℝ)^35 ≤ (45444600446723/100000000000000 : ℝ)^27 := by
    have hnat : (5442169347 : ℕ)^35*100000000000000^27 ≤ 45444600446723^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5442169347 10000000000 45444600446723 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (685894833/1250000000 : ℝ)^35 ≤ (22966095033027/50000000000000 : ℝ)^27 := by
    have hnat : (685894833 : ℕ)^35*50000000000000^27 ≤ 22966095033027^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      685894833 1250000000 22966095033027 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-754943781/5000000000 : ℝ), (5442169347/10000000000 : ℝ), (685894833/1250000000 : ℝ)] ![(8623209466963/100000000000000 : ℝ), (45444600446723/100000000000000 : ℝ), (22966095033027/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-754943781/5000000000 : ℝ)|^35 ≤ (8623209466963/100000000000000 : ℝ)^27
        have hw : |(-754943781/5000000000 : ℝ)|=(754943781/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5442169347/10000000000 : ℝ)|^35 ≤ (45444600446723/100000000000000 : ℝ)^27
        have hw : |(5442169347/10000000000 : ℝ)|=(5442169347/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(685894833/1250000000 : ℝ)|^35 ≤ (22966095033027/50000000000000 : ℝ)^27
        have hw : |(685894833/1250000000 : ℝ)|=(685894833/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_1 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2721838493/5000000000 : ℝ)*x 0 + (-1524162351/10000000000 : ℝ)*x 1 + (684487297/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2721838493/5000000000 : ℝ)^35 ≤ (4546092080557/10000000000000 : ℝ)^27 := by
    have hnat : (2721838493 : ℕ)^35*10000000000000^27 ≤ 4546092080557^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2721838493 5000000000 4546092080557 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1524162351/10000000000 : ℝ)^35 ≤ (872903849843/10000000000000 : ℝ)^27 := by
    have hnat : (1524162351 : ℕ)^35*10000000000000^27 ≤ 872903849843^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1524162351 10000000000 872903849843 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (684487297/1250000000 : ℝ)^35 ≤ (9162008135523/20000000000000 : ℝ)^27 := by
    have hnat : (684487297 : ℕ)^35*20000000000000^27 ≤ 9162008135523^27*1250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      684487297 1250000000 9162008135523 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2721838493/5000000000 : ℝ), (-1524162351/10000000000 : ℝ), (684487297/1250000000 : ℝ)] ![(4546092080557/10000000000000 : ℝ), (872903849843/10000000000000 : ℝ), (9162008135523/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2721838493/5000000000 : ℝ)|^35 ≤ (4546092080557/10000000000000 : ℝ)^27
        have hw : |(2721838493/5000000000 : ℝ)|=(2721838493/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1524162351/10000000000 : ℝ)|^35 ≤ (872903849843/10000000000000 : ℝ)^27
        have hw : |(-1524162351/10000000000 : ℝ)|=(1524162351/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(684487297/1250000000 : ℝ)|^35 ≤ (9162008135523/20000000000000 : ℝ)^27
        have hw : |(684487297/1250000000 : ℝ)|=(684487297/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_2 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (136841969/250000000 : ℝ)*x 0 + (2734427509/5000000000 : ℝ)*x 1 + (-93159679/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (136841969/250000000 : ℝ)^35 ≤ (22892985747509/50000000000000 : ℝ)^27 := by
    have hnat : (136841969 : ℕ)^35*50000000000000^27 ≤ 22892985747509^27*250000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      136841969 250000000 22892985747509 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2734427509/5000000000 : ℝ)^35 ≤ (5716709191653/12500000000000 : ℝ)^27 := by
    have hnat : (2734427509 : ℕ)^35*12500000000000^27 ≤ 5716709191653^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2734427509 5000000000 5716709191653 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (93159679/625000000 : ℝ)^35 ≤ (4240177473247/50000000000000 : ℝ)^27 := by
    have hnat : (93159679 : ℕ)^35*50000000000000^27 ≤ 4240177473247^27*625000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      93159679 625000000 4240177473247 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(136841969/250000000 : ℝ), (2734427509/5000000000 : ℝ), (-93159679/625000000 : ℝ)] ![(22892985747509/50000000000000 : ℝ), (5716709191653/12500000000000 : ℝ), (4240177473247/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(136841969/250000000 : ℝ)|^35 ≤ (22892985747509/50000000000000 : ℝ)^27
        have hw : |(136841969/250000000 : ℝ)|=(136841969/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2734427509/5000000000 : ℝ)|^35 ≤ (5716709191653/12500000000000 : ℝ)^27
        have hw : |(2734427509/5000000000 : ℝ)|=(2734427509/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-93159679/625000000 : ℝ)|^35 ≤ (4240177473247/50000000000000 : ℝ)^27
        have hw : |(-93159679/625000000 : ℝ)|=(93159679/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_6 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4310185117/10000000000 : ℝ)*x 0 + (429252501/1000000000 : ℝ)*x 1 + (1062940063/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4310185117/10000000000 : ℝ)^35 ≤ (33589103968969/100000000000000 : ℝ)^27 := by
    have hnat : (4310185117 : ℕ)^35*100000000000000^27 ≤ 33589103968969^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4310185117 10000000000 33589103968969 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (429252501/1000000000 : ℝ)^35 ≤ (16705405102661/50000000000000 : ℝ)^27 := by
    have hnat : (429252501 : ℕ)^35*50000000000000^27 ≤ 16705405102661^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      429252501 1000000000 16705405102661 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1062940063/2500000000 : ℝ)^35 ≤ (33000085802359/100000000000000 : ℝ)^27 := by
    have hnat : (1062940063 : ℕ)^35*100000000000000^27 ≤ 33000085802359^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1062940063 2500000000 33000085802359 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4310185117/10000000000 : ℝ), (429252501/1000000000 : ℝ), (1062940063/2500000000 : ℝ)] ![(33589103968969/100000000000000 : ℝ), (16705405102661/50000000000000 : ℝ), (33000085802359/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4310185117/10000000000 : ℝ)|^35 ≤ (33589103968969/100000000000000 : ℝ)^27
        have hw : |(4310185117/10000000000 : ℝ)|=(4310185117/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(429252501/1000000000 : ℝ)|^35 ≤ (16705405102661/50000000000000 : ℝ)^27
        have hw : |(429252501/1000000000 : ℝ)|=(429252501/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1062940063/2500000000 : ℝ)|^35 ≤ (33000085802359/100000000000000 : ℝ)^27
        have hw : |(1062940063/2500000000 : ℝ)|=(1062940063/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_7 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-1326713659/10000000000 : ℝ)*x 0 + (449899131/1000000000 : ℝ)*x 1 + (1299789919/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1326713659/10000000000 : ℝ)^35 ≤ (7292212802669/100000000000000 : ℝ)^27 := by
    have hnat : (1326713659 : ℕ)^35*100000000000000^27 ≤ 7292212802669^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1326713659 10000000000 7292212802669 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (449899131/1000000000 : ℝ)^35 ≤ (35508674370937/100000000000000 : ℝ)^27 := by
    have hnat : (449899131 : ℕ)^35*100000000000000^27 ≤ 35508674370937^27*1000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      449899131 1000000000 35508674370937 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1299789919/2000000000 : ℝ)^35 ≤ (14299778202389/25000000000000 : ℝ)^27 := by
    have hnat : (1299789919 : ℕ)^35*25000000000000^27 ≤ 14299778202389^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1299789919 2000000000 14299778202389 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1326713659/10000000000 : ℝ), (449899131/1000000000 : ℝ), (1299789919/2000000000 : ℝ)] ![(7292212802669/100000000000000 : ℝ), (35508674370937/100000000000000 : ℝ), (14299778202389/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1326713659/10000000000 : ℝ)|^35 ≤ (7292212802669/100000000000000 : ℝ)^27
        have hw : |(-1326713659/10000000000 : ℝ)|=(1326713659/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(449899131/1000000000 : ℝ)|^35 ≤ (35508674370937/100000000000000 : ℝ)^27
        have hw : |(449899131/1000000000 : ℝ)|=(449899131/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1299789919/2000000000 : ℝ)|^35 ≤ (14299778202389/25000000000000 : ℝ)^27
        have hw : |(1299789919/2000000000 : ℝ)|=(1299789919/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_8 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2473024957/5000000000 : ℝ)*x 0 + (-630979007/10000000000 : ℝ)*x 1 + (3243766783/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2473024957/5000000000 : ℝ)^35 ≤ (2007420817261/5000000000000 : ℝ)^27 := by
    have hnat : (2473024957 : ℕ)^35*5000000000000^27 ≤ 2007420817261^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2473024957 5000000000 2007420817261 5000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (630979007/10000000000 : ℝ)^35 ≤ (347835405239/12500000000000 : ℝ)^27 := by
    have hnat : (630979007 : ℕ)^35*12500000000000^27 ≤ 347835405239^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      630979007 10000000000 347835405239 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3243766783/5000000000 : ℝ)^35 ≤ (14267225099139/25000000000000 : ℝ)^27 := by
    have hnat : (3243766783 : ℕ)^35*25000000000000^27 ≤ 14267225099139^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3243766783 5000000000 14267225099139 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2473024957/5000000000 : ℝ), (-630979007/10000000000 : ℝ), (3243766783/5000000000 : ℝ)] ![(2007420817261/5000000000000 : ℝ), (347835405239/12500000000000 : ℝ), (14267225099139/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2473024957/5000000000 : ℝ)|^35 ≤ (2007420817261/5000000000000 : ℝ)^27
        have hw : |(2473024957/5000000000 : ℝ)|=(2473024957/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-630979007/10000000000 : ℝ)|^35 ≤ (347835405239/12500000000000 : ℝ)^27
        have hw : |(-630979007/10000000000 : ℝ)|=(630979007/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3243766783/5000000000 : ℝ)|^35 ≤ (14267225099139/25000000000000 : ℝ)^27
        have hw : |(3243766783/5000000000 : ℝ)|=(3243766783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_9 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2351925611/5000000000 : ℝ)*x 0 + (3367099553/5000000000 : ℝ)*x 1 + (-578065427/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2351925611/5000000000 : ℝ)^35 ≤ (18809306757349/50000000000000 : ℝ)^27 := by
    have hnat : (2351925611 : ℕ)^35*50000000000000^27 ≤ 18809306757349^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2351925611 5000000000 18809306757349 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3367099553/5000000000 : ℝ)^35 ≤ (1497434122189/2500000000000 : ℝ)^27 := by
    have hnat : (3367099553 : ℕ)^35*2500000000000^27 ≤ 1497434122189^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3367099553 5000000000 1497434122189 2500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (578065427/10000000000 : ℝ)^35 ≤ (496804316557/20000000000000 : ℝ)^27 := by
    have hnat : (578065427 : ℕ)^35*20000000000000^27 ≤ 496804316557^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      578065427 10000000000 496804316557 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2351925611/5000000000 : ℝ), (3367099553/5000000000 : ℝ), (-578065427/10000000000 : ℝ)] ![(18809306757349/50000000000000 : ℝ), (1497434122189/2500000000000 : ℝ), (496804316557/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2351925611/5000000000 : ℝ)|^35 ≤ (18809306757349/50000000000000 : ℝ)^27
        have hw : |(2351925611/5000000000 : ℝ)|=(2351925611/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3367099553/5000000000 : ℝ)|^35 ≤ (1497434122189/2500000000000 : ℝ)^27
        have hw : |(3367099553/5000000000 : ℝ)|=(3367099553/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-578065427/10000000000 : ℝ)|^35 ≤ (496804316557/20000000000000 : ℝ)^27
        have hw : |(-578065427/10000000000 : ℝ)|=(578065427/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_13 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (4458676001/10000000000 : ℝ)*x 0 + (29634497/50000000 : ℝ)*x 1 + (2211676297/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4458676001/10000000000 : ℝ)^35 ≤ (17548375976091/50000000000000 : ℝ)^27 := by
    have hnat : (4458676001 : ℕ)^35*50000000000000^27 ≤ 17548375976091^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4458676001 10000000000 17548375976091 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (29634497/50000000 : ℝ)^35 ≤ (50759484397807/100000000000000 : ℝ)^27 := by
    have hnat : (29634497 : ℕ)^35*100000000000000^27 ≤ 50759484397807^27*50000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      29634497 50000000 50759484397807 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2211676297/10000000000 : ℝ)^35 ≤ (14143763628549/100000000000000 : ℝ)^27 := by
    have hnat : (2211676297 : ℕ)^35*100000000000000^27 ≤ 14143763628549^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2211676297 10000000000 14143763628549 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4458676001/10000000000 : ℝ), (29634497/50000000 : ℝ), (2211676297/10000000000 : ℝ)] ![(17548375976091/50000000000000 : ℝ), (50759484397807/100000000000000 : ℝ), (14143763628549/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4458676001/10000000000 : ℝ)|^35 ≤ (17548375976091/50000000000000 : ℝ)^27
        have hw : |(4458676001/10000000000 : ℝ)|=(4458676001/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(29634497/50000000 : ℝ)|^35 ≤ (50759484397807/100000000000000 : ℝ)^27
        have hw : |(29634497/50000000 : ℝ)|=(29634497/50000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2211676297/10000000000 : ℝ)|^35 ≤ (14143763628549/100000000000000 : ℝ)^27
        have hw : |(2211676297/10000000000 : ℝ)|=(2211676297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_14 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-611778193/10000000000 : ℝ)*x 0 + (991627901/2000000000 : ℝ)*x 1 + (1621489/2500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (611778193/10000000000 : ℝ)^35 ≤ (534682884217/20000000000000 : ℝ)^27 := by
    have hnat : (611778193 : ℕ)^35*20000000000000^27 ≤ 534682884217^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      611778193 10000000000 534682884217 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (991627901/2000000000 : ℝ)^35 ≤ (20137836860059/50000000000000 : ℝ)^27 := by
    have hnat : (991627901 : ℕ)^35*50000000000000^27 ≤ 20137836860059^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      991627901 2000000000 20137836860059 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1621489/2500000 : ℝ)^35 ≤ (57050911850683/100000000000000 : ℝ)^27 := by
    have hnat : (1621489 : ℕ)^35*100000000000000^27 ≤ 57050911850683^27*2500000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1621489 2500000 57050911850683 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-611778193/10000000000 : ℝ), (991627901/2000000000 : ℝ), (1621489/2500000 : ℝ)] ![(534682884217/20000000000000 : ℝ), (20137836860059/50000000000000 : ℝ), (57050911850683/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-611778193/10000000000 : ℝ)|^35 ≤ (534682884217/20000000000000 : ℝ)^27
        have hw : |(-611778193/10000000000 : ℝ)|=(611778193/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(991627901/2000000000 : ℝ)|^35 ≤ (20137836860059/50000000000000 : ℝ)^27
        have hw : |(991627901/2000000000 : ℝ)|=(991627901/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1621489/2500000 : ℝ)|^35 ≤ (57050911850683/100000000000000 : ℝ)^27
        have hw : |(1621489/2500000 : ℝ)|=(1621489/2500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_15 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (2263731991/5000000000 : ℝ)*x 0 + (-331213313/2500000000 : ℝ)*x 1 + (1618635179/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2263731991/5000000000 : ℝ)^35 ≤ (8950063672021/25000000000000 : ℝ)^27 := by
    have hnat : (2263731991 : ℕ)^35*25000000000000^27 ≤ 8950063672021^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2263731991 5000000000 8950063672021 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (331213313/2500000000 : ℝ)^35 ≤ (291158404411/4000000000000 : ℝ)^27 := by
    have hnat : (331213313 : ℕ)^35*4000000000000^27 ≤ 291158404411^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      331213313 2500000000 291158404411 4000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1618635179/2500000000 : ℝ)^35 ≤ (2276831407503/4000000000000 : ℝ)^27 := by
    have hnat : (1618635179 : ℕ)^35*4000000000000^27 ≤ 2276831407503^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1618635179 2500000000 2276831407503 4000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2263731991/5000000000 : ℝ), (-331213313/2500000000 : ℝ), (1618635179/2500000000 : ℝ)] ![(8950063672021/25000000000000 : ℝ), (291158404411/4000000000000 : ℝ), (2276831407503/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2263731991/5000000000 : ℝ)|^35 ≤ (8950063672021/25000000000000 : ℝ)^27
        have hw : |(2263731991/5000000000 : ℝ)|=(2263731991/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-331213313/2500000000 : ℝ)|^35 ≤ (291158404411/4000000000000 : ℝ)^27
        have hw : |(-331213313/2500000000 : ℝ)|=(331213313/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1618635179/2500000000 : ℝ)|^35 ≤ (2276831407503/4000000000000 : ℝ)^27
        have hw : |(1618635179/2500000000 : ℝ)|=(1618635179/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_16 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (6471170547/10000000000 : ℝ)*x 0 + (1246303089/2500000000 : ℝ)*x 1 + (-147764671/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6471170547/10000000000 : ℝ)^35 ≤ (56882380487339/100000000000000 : ℝ)^27 := by
    have hnat : (6471170547 : ℕ)^35*100000000000000^27 ≤ 56882380487339^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6471170547 10000000000 56882380487339 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1246303089/2500000000 : ℝ)^35 ≤ (40560981141547/100000000000000 : ℝ)^27 := by
    have hnat : (1246303089 : ℕ)^35*100000000000000^27 ≤ 40560981141547^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1246303089 2500000000 40560981141547 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (147764671/2500000000 : ℝ)^35 ≤ (2556638352383/100000000000000 : ℝ)^27 := by
    have hnat : (147764671 : ℕ)^35*100000000000000^27 ≤ 2556638352383^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      147764671 2500000000 2556638352383 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6471170547/10000000000 : ℝ), (1246303089/2500000000 : ℝ), (-147764671/2500000000 : ℝ)] ![(56882380487339/100000000000000 : ℝ), (40560981141547/100000000000000 : ℝ), (2556638352383/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6471170547/10000000000 : ℝ)|^35 ≤ (56882380487339/100000000000000 : ℝ)^27
        have hw : |(6471170547/10000000000 : ℝ)|=(6471170547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1246303089/2500000000 : ℝ)|^35 ≤ (40560981141547/100000000000000 : ℝ)^27
        have hw : |(1246303089/2500000000 : ℝ)|=(1246303089/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-147764671/2500000000 : ℝ)|^35 ≤ (2556638352383/100000000000000 : ℝ)^27
        have hw : |(-147764671/2500000000 : ℝ)|=(147764671/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_20 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (6481344717/10000000000 : ℝ)*x 0 + (952410593/2500000000 : ℝ)*x 1 + (2240064577/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6481344717/10000000000 : ℝ)^35 ≤ (56998338108021/100000000000000 : ℝ)^27 := by
    have hnat : (6481344717 : ℕ)^35*100000000000000^27 ≤ 56998338108021^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6481344717 10000000000 56998338108021 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (952410593/2500000000 : ℝ)^35 ≤ (14311058467423/50000000000000 : ℝ)^27 := by
    have hnat : (952410593 : ℕ)^35*50000000000000^27 ≤ 14311058467423^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      952410593 2500000000 14311058467423 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2240064577/10000000000 : ℝ)^35 ≤ (14379544939533/100000000000000 : ℝ)^27 := by
    have hnat : (2240064577 : ℕ)^35*100000000000000^27 ≤ 14379544939533^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2240064577 10000000000 14379544939533 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6481344717/10000000000 : ℝ), (952410593/2500000000 : ℝ), (2240064577/10000000000 : ℝ)] ![(56998338108021/100000000000000 : ℝ), (14311058467423/50000000000000 : ℝ), (14379544939533/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6481344717/10000000000 : ℝ)|^35 ≤ (56998338108021/100000000000000 : ℝ)^27
        have hw : |(6481344717/10000000000 : ℝ)|=(6481344717/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(952410593/2500000000 : ℝ)|^35 ≤ (14311058467423/50000000000000 : ℝ)^27
        have hw : |(952410593/2500000000 : ℝ)|=(952410593/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2240064577/10000000000 : ℝ)|^35 ≤ (14379544939533/100000000000000 : ℝ)^27
        have hw : |(2240064577/10000000000 : ℝ)|=(2240064577/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_21 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (-22088137/400000000 : ℝ)*x 0 + (3042599921/5000000000 : ℝ)*x 1 + (5413569377/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (22088137/400000000 : ℝ)^35 ≤ (468185234257/20000000000000 : ℝ)^27 := by
    have hnat : (22088137 : ℕ)^35*20000000000000^27 ≤ 468185234257^27*400000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      22088137 400000000 468185234257 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3042599921/5000000000 : ℝ)^35 ≤ (328273857343/625000000000 : ℝ)^27 := by
    have hnat : (3042599921 : ℕ)^35*625000000000^27 ≤ 328273857343^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3042599921 5000000000 328273857343 625000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5413569377/10000000000 : ℝ)^35 ≤ (11283814160441/25000000000000 : ℝ)^27 := by
    have hnat : (5413569377 : ℕ)^35*25000000000000^27 ≤ 11283814160441^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5413569377 10000000000 11283814160441 25000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-22088137/400000000 : ℝ), (3042599921/5000000000 : ℝ), (5413569377/10000000000 : ℝ)] ![(468185234257/20000000000000 : ℝ), (328273857343/625000000000 : ℝ), (11283814160441/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-22088137/400000000 : ℝ)|^35 ≤ (468185234257/20000000000000 : ℝ)^27
        have hw : |(-22088137/400000000 : ℝ)|=(22088137/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3042599921/5000000000 : ℝ)|^35 ≤ (328273857343/625000000000 : ℝ)^27
        have hw : |(3042599921/5000000000 : ℝ)|=(3042599921/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5413569377/10000000000 : ℝ)|^35 ≤ (11283814160441/25000000000000 : ℝ)^27
        have hw : |(5413569377/10000000000 : ℝ)|=(5413569377/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_22 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (6500324651/10000000000 : ℝ)*x 0 + (-552250567/10000000000 : ℝ)*x 1 + (99482371/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6500324651/10000000000 : ℝ)^35 ≤ (57214801417201/100000000000000 : ℝ)^27 := by
    have hnat : (6500324651 : ℕ)^35*100000000000000^27 ≤ 57214801417201^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6500324651 10000000000 57214801417201 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (552250567/10000000000 : ℝ)^35 ≤ (468237046977/20000000000000 : ℝ)^27 := by
    have hnat : (552250567 : ℕ)^35*20000000000000^27 ≤ 468237046977^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      552250567 10000000000 468237046977 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (99482371/200000000 : ℝ)^35 ≤ (252775083321/625000000000 : ℝ)^27 := by
    have hnat : (99482371 : ℕ)^35*625000000000^27 ≤ 252775083321^27*200000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      99482371 200000000 252775083321 625000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6500324651/10000000000 : ℝ), (-552250567/10000000000 : ℝ), (99482371/200000000 : ℝ)] ![(57214801417201/100000000000000 : ℝ), (468237046977/20000000000000 : ℝ), (252775083321/625000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6500324651/10000000000 : ℝ)|^35 ≤ (57214801417201/100000000000000 : ℝ)^27
        have hw : |(6500324651/10000000000 : ℝ)|=(6500324651/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-552250567/10000000000 : ℝ)|^35 ≤ (468237046977/20000000000000 : ℝ)^27
        have hw : |(-552250567/10000000000 : ℝ)|=(552250567/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(99482371/200000000 : ℝ)|^35 ≤ (252775083321/625000000000 : ℝ)^27
        have hw : |(99482371/200000000 : ℝ)|=(99482371/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_23 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (895623373/2000000000 : ℝ)*x 0 + (3270154477/5000000000 : ℝ)*x 1 + (-645114083/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (895623373/2000000000 : ℝ)^35 ≤ (35295252182179/100000000000000 : ℝ)^27 := by
    have hnat : (895623373 : ℕ)^35*100000000000000^27 ≤ 35295252182179^27*2000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      895623373 2000000000 35295252182179 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3270154477/5000000000 : ℝ)^35 ≤ (11534285806177/20000000000000 : ℝ)^27 := by
    have hnat : (3270154477 : ℕ)^35*20000000000000^27 ≤ 11534285806177^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3270154477 5000000000 11534285806177 20000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (645114083/5000000000 : ℝ)^35 ≤ (7033318775383/100000000000000 : ℝ)^27 := by
    have hnat : (645114083 : ℕ)^35*100000000000000^27 ≤ 7033318775383^27*5000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      645114083 5000000000 7033318775383 100000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(895623373/2000000000 : ℝ), (3270154477/5000000000 : ℝ), (-645114083/5000000000 : ℝ)] ![(35295252182179/100000000000000 : ℝ), (11534285806177/20000000000000 : ℝ), (7033318775383/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(895623373/2000000000 : ℝ)|^35 ≤ (35295252182179/100000000000000 : ℝ)^27
        have hw : |(895623373/2000000000 : ℝ)|=(895623373/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3270154477/5000000000 : ℝ)|^35 ≤ (11534285806177/20000000000000 : ℝ)^27
        have hw : |(3270154477/5000000000 : ℝ)|=(3270154477/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-645114083/5000000000 : ℝ)|^35 ≤ (7033318775383/100000000000000 : ℝ)^27
        have hw : |(-645114083/5000000000 : ℝ)|=(645114083/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c309063_s4_s4_27 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ)) (x : Fin 3 → ℝ) :
    (6655630719/10000000000 : ℝ)*x 0 + (3056788531/10000000000 : ℝ)*x 1 + (708117827/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6655630719/10000000000 : ℝ)^35 ≤ (7374131035429/12500000000000 : ℝ)^27 := by
    have hnat : (6655630719 : ℕ)^35*12500000000000^27 ≤ 7374131035429^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6655630719 10000000000 7374131035429 12500000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3056788531/10000000000 : ℝ)^35 ≤ (2151549975811/10000000000000 : ℝ)^27 := by
    have hnat : (3056788531 : ℕ)^35*10000000000000^27 ≤ 2151549975811^27*10000000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3056788531 10000000000 2151549975811 10000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (708117827/2500000000 : ℝ)^35 ≤ (9745725976269/50000000000000 : ℝ)^27 := by
    have hnat : (708117827 : ℕ)^35*50000000000000^27 ≤ 9745725976269^27*2500000000^35 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      708117827 2500000000 9745725976269 50000000000000 35 27 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (35/8 : ℝ)) 35 27 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6655630719/10000000000 : ℝ), (3056788531/10000000000 : ℝ), (708117827/2500000000 : ℝ)] ![(7374131035429/12500000000000 : ℝ), (2151549975811/10000000000000 : ℝ), (9745725976269/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6655630719/10000000000 : ℝ)|^35 ≤ (7374131035429/12500000000000 : ℝ)^27
        have hw : |(6655630719/10000000000 : ℝ)|=(6655630719/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3056788531/10000000000 : ℝ)|^35 ≤ (2151549975811/10000000000000 : ℝ)^27
        have hw : |(3056788531/10000000000 : ℝ)|=(3056788531/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(708117827/2500000000 : ℝ)|^35 ≤ (9745725976269/50000000000000 : ℝ)^27
        have hw : |(708117827/2500000000 : ℝ)|=(708117827/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c309063_s4 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((27353/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(27353/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(55683/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(55683/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5333/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(5333/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1259/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1259/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40899/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(40899/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9759/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(9759/25000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (77509/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (77509/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (77509/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (77509/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (77509/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (77509/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base49 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base50 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.2.1]
  have base60 : ((-1 : ℝ)*X 0 0+(1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 0+(1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
    linarith only [order2.2.1]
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
  rcases hprev3 with ⟨ratio_s3_0,ratio_s3_1,ratio_s3_2⟩
  have s4_pow0 : (27353/50000 : ℝ) ^ (69/16 : ℝ) ≤ (1854452776775824277/25000000000000000000 : ℝ) := by
    have hpowers : (27353/50000 : ℝ)^69 ≤ (1854452776775824277/25000000000000000000 : ℝ)^16 := by
      have hnat : (27353 : ℕ)^69*25000000000000000000^16 ≤ 1854452776775824277^16*50000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        27353 50000 1854452776775824277 25000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (27353/50000 : ℝ)) (X := (1854452776775824277/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner0a : (26854452776775824277/25000000000000000000 : ℝ) ≤ (5083655384233317/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (26854452776775824277/25000000000000000000 : ℝ)^16 ≤ (5083655384233317/5000000000000000 : ℝ)^69 := by
      have hnat : (26854452776775824277 : ℕ)^16*5000000000000000^69 ≤ 5083655384233317^69*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        26854452776775824277 25000000000000000000 5083655384233317 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5083655384233317/5000000000000000 : ℝ)) (X := (26854452776775824277/25000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner0b : (14354452776775824277/12500000000000000000 : ℝ) ≤ (10325968889723437/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (14354452776775824277/12500000000000000000 : ℝ)^16 ≤ (10325968889723437/10000000000000000 : ℝ)^69 := by
      have hnat : (14354452776775824277 : ℕ)^16*10000000000000000^69 ≤ 10325968889723437^69*12500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14354452776775824277 12500000000000000000 10325968889723437 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10325968889723437/10000000000000000 : ℝ)) (X := (14354452776775824277/12500000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s4_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(4920904954901/160900000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(158658121256803/5470600000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (27353/50000 : ℝ)) (alpha := (4920904954901/160900000000000 : ℝ)) (beta := (158658121256803/5470600000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow0,s4_corner0a]) (by linarith only [s4_pow0,s4_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (27353/50000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(4920904954901/160900000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(158658121256803/5470600000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow1 : (55683/100000 : ℝ) ^ (69/16 : ℝ) ≤ (800624401237533123/10000000000000000000 : ℝ) := by
    have hpowers : (55683/100000 : ℝ)^69 ≤ (800624401237533123/10000000000000000000 : ℝ)^16 := by
      have hnat : (55683 : ℕ)^69*10000000000000000000^16 ≤ 800624401237533123^16*100000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        55683 100000 800624401237533123 10000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (55683/100000 : ℝ)) (X := (800624401237533123/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner1a : (10800624401237533123/10000000000000000000 : ℝ) ≤ (10180198780376131/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (10800624401237533123/10000000000000000000 : ℝ)^16 ≤ (10180198780376131/10000000000000000 : ℝ)^69 := by
      have hnat : (10800624401237533123 : ℕ)^16*10000000000000000^69 ≤ 10180198780376131^69*10000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10800624401237533123 10000000000000000000 10180198780376131 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10180198780376131/10000000000000000 : ℝ)) (X := (10800624401237533123/10000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner1b : (5800624401237533123/5000000000000000000 : ℝ) ≤ (5175205806481649/5000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (5800624401237533123/5000000000000000000 : ℝ)^16 ≤ (5175205806481649/5000000000000000 : ℝ)^69 := by
      have hnat : (5800624401237533123 : ℕ)^16*5000000000000000^69 ≤ 5175205806481649^69*5000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5800624401237533123 5000000000000000000 5175205806481649 5000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5175205806481649/5000000000000000 : ℝ)) (X := (5800624401237533123/5000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s4_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(20022086708459/618700000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(56737610862389/1856100000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (55683/100000 : ℝ)) (alpha := (20022086708459/618700000000000 : ℝ)) (beta := (56737610862389/1856100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow1,s4_corner1a]) (by linarith only [s4_pow1,s4_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (55683/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(20022086708459/618700000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(56737610862389/1856100000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s4_pow2 : (5333/10000 : ℝ) ^ (69/16 : ℝ) ≤ (6646070664791441979/100000000000000000000 : ℝ) := by
    have hpowers : (5333/10000 : ℝ)^69 ≤ (6646070664791441979/100000000000000000000 : ℝ)^16 := by
      have hnat : (5333 : ℕ)^69*100000000000000000000^16 ≤ 6646070664791441979^16*10000^69 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5333 10000 6646070664791441979 100000000000000000000 69 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5333/10000 : ℝ)) (X := (6646070664791441979/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner2a : (106646070664791441979/100000000000000000000 : ℝ) ≤ (10150325449161483/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (106646070664791441979/100000000000000000000 : ℝ)^16 ≤ (10150325449161483/10000000000000000 : ℝ)^69 := by
      have hnat : (106646070664791441979 : ℕ)^16*10000000000000000^69 ≤ 10150325449161483^69*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        106646070664791441979 100000000000000000000 10150325449161483 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10150325449161483/10000000000000000 : ℝ)) (X := (106646070664791441979/100000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have s4_corner2b : (56646070664791441979/50000000000000000000 : ℝ) ≤ (10293618445812969/10000000000000000 : ℝ) ^ (69/16 : ℝ) := by
    have hpowers : (56646070664791441979/50000000000000000000 : ℝ)^16 ≤ (10293618445812969/10000000000000000 : ℝ)^69 := by
      have hnat : (56646070664791441979 : ℕ)^16*10000000000000000^69 ≤ 10293618445812969^69*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        56646070664791441979 50000000000000000000 10293618445812969 10000000000000000 16 69 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10293618445812969/10000000000000000 : ℝ)) (X := (56646070664791441979/50000000000000000000 : ℝ)) (by norm_num) 69 16 (by norm_num) hpowers
    exact h
  have major_s4_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(150325449161483/5333000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(71646498325743/2666500000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (69/16 : ℝ)) (rho := (5333/10000 : ℝ)) (alpha := (150325449161483/5333000000000000 : ℝ)) (beta := (71646498325743/2666500000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s4_pow2,s4_corner2a]) (by linarith only [s4_pow2,s4_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (5333/10000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s3_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(150325449161483/5333000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(71646498325743/2666500000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s4_0 : ((-754943781/5000000000 : ℝ)*X 0 0+(5442169347/10000000000 : ℝ)*X 0 1+(685894833/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_1 : ((2721838493/5000000000 : ℝ)*X 1 0+(-1524162351/10000000000 : ℝ)*X 1 1+(684487297/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_2 : ((136841969/250000000 : ℝ)*X 2 0+(2734427509/5000000000 : ℝ)*X 2 1+(-93159679/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_6 : ((4310185117/10000000000 : ℝ)*X 0 0+(429252501/1000000000 : ℝ)*X 0 1+(1062940063/2500000000 : ℝ)*X 0 2+(4310185117/10000000000 : ℝ)*X 1 0+(429252501/1000000000 : ℝ)*X 1 1+(1062940063/2500000000 : ℝ)*X 1 2+(4310185117/10000000000 : ℝ)*X 2 0+(429252501/1000000000 : ℝ)*X 2 1+(1062940063/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_7 : ((-1326713659/10000000000 : ℝ)*X 0 0+(449899131/1000000000 : ℝ)*X 0 1+(1299789919/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_8 : ((2473024957/5000000000 : ℝ)*X 1 0+(-630979007/10000000000 : ℝ)*X 1 1+(3243766783/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_9 : ((2351925611/5000000000 : ℝ)*X 2 0+(3367099553/5000000000 : ℝ)*X 2 1+(-578065427/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_13 : ((4458676001/10000000000 : ℝ)*X 0 0+(29634497/50000000 : ℝ)*X 0 1+(2211676297/10000000000 : ℝ)*X 0 2+(4458676001/10000000000 : ℝ)*X 1 0+(29634497/50000000 : ℝ)*X 1 1+(2211676297/10000000000 : ℝ)*X 1 2+(4458676001/10000000000 : ℝ)*X 2 0+(29634497/50000000 : ℝ)*X 2 1+(2211676297/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_14 : ((-611778193/10000000000 : ℝ)*X 0 0+(991627901/2000000000 : ℝ)*X 0 1+(1621489/2500000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_15 : ((2263731991/5000000000 : ℝ)*X 1 0+(-331213313/2500000000 : ℝ)*X 1 1+(1618635179/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_16 : ((6471170547/10000000000 : ℝ)*X 2 0+(1246303089/2500000000 : ℝ)*X 2 1+(-147764671/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_20 : ((6481344717/10000000000 : ℝ)*X 0 0+(952410593/2500000000 : ℝ)*X 0 1+(2240064577/10000000000 : ℝ)*X 0 2+(6481344717/10000000000 : ℝ)*X 1 0+(952410593/2500000000 : ℝ)*X 1 1+(2240064577/10000000000 : ℝ)*X 1 2+(6481344717/10000000000 : ℝ)*X 2 0+(952410593/2500000000 : ℝ)*X 2 1+(2240064577/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_21 : ((-22088137/400000000 : ℝ)*X 0 0+(3042599921/5000000000 : ℝ)*X 0 1+(5413569377/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_22 : ((6500324651/10000000000 : ℝ)*X 1 0+(-552250567/10000000000 : ℝ)*X 1 1+(99482371/200000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_23 : ((895623373/2000000000 : ℝ)*X 2 0+(3270154477/5000000000 : ℝ)*X 2 1+(-645114083/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s4_27 : ((6655630719/10000000000 : ℝ)*X 0 0+(3056788531/10000000000 : ℝ)*X 0 1+(708117827/2500000000 : ℝ)*X 0 2+(6655630719/10000000000 : ℝ)*X 1 0+(3056788531/10000000000 : ℝ)*X 1 1+(708117827/2500000000 : ℝ)*X 1 2+(6655630719/10000000000 : ℝ)*X 2 0+(3056788531/10000000000 : ℝ)*X 2 1+(708117827/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c309063_s4_s4_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s4_0 : (0 : ℝ) ≤ ((1259/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1259/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1543422397587249147146669/128887777343750000000000000000 : ℝ) := by norm_num
    linear_combination (1978401/1000000000000 : ℝ)*(base50) + (70426026069/500000000000 : ℝ)*(base60) + (1882815458413/500000000000 : ℝ)*(major_s4_0) + (1882815458413/500000000000 : ℝ)*(major_s4_1) + (1882815458413/500000000000 : ℝ)*(major_s4_2) + (23859003/1000000000000 : ℝ)*(sp_s4_0) + (2542521/200000000000 : ℝ)*(sp_s4_6) + (1291638260757/250000000000 : ℝ)*(sp_s4_7) + (516653819391/100000000000 : ℝ)*(sp_s4_8) + (1291634522719/250000000000 : ℝ)*(sp_s4_9) + (1182317617407/500000000000 : ℝ)*(sp_s4_13) + (8248139/250000000000 : ℝ)*(sp_s4_14) + (71700677/1000000000000 : ℝ)*(sp_s4_15) + (71803711/1000000000000 : ℝ)*(sp_s4_23) + (2364647947419/1000000000000 : ℝ)*(f.failure) + (5166609894587/1000000000000 : ℝ)*(f.sum) + (6972218951543099467/16497635500000000000000000000000 : ℝ)*base62 + (3065281900587/41664062500000000000000000 : ℝ)*base65 + (69680495083307/928050000000000000000000000 : ℝ)*base67 + (786630330590971/2666500000000000000000000000 : ℝ)*base68 + (23047513334231997/268149906250000000000000000000 : ℝ)*base71 + (246561953741661/2735300000000000000000000000 : ℝ)*base72 + (75620324069843/309350000000000000000000000 : ℝ)*base74 + (15324533018887/80450000000000000000000000 : ℝ)*base76 + (5821669742126077121/50769903300000000000000000000000 : ℝ)*base79 + (33493/100000000000000000 : ℝ)*base87 + (33493/100000000000000000 : ℝ)*base89 + (33493/100000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s4_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40899/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(40899/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (26921535276579450815150949/1692330110000000000000000000000 : ℝ) := by norm_num
    linear_combination (544119/200000000000 : ℝ)*(base39) + (267759/100000000000 : ℝ)*(base49) + (69823/31250000000 : ℝ)*(base60) + (1904684000127/500000000000 : ℝ)*(major_s4_0) + (1904684000127/500000000000 : ℝ)*(major_s4_1) + (1904684000127/500000000000 : ℝ)*(major_s4_2) + (11017811/1000000000000 : ℝ)*(sp_s4_2) + (9150843/250000000000 : ℝ)*(sp_s4_7) + (8615869/125000000000 : ℝ)*(sp_s4_8) + (1306645303267/250000000000 : ℝ)*(sp_s4_14) + (326659305593/62500000000 : ℝ)*(sp_s4_15) + (522660679863/100000000000 : ℝ)*(sp_s4_16) + (2392010756501/1000000000000 : ℝ)*(sp_s4_20) + (51062453/500000000000 : ℝ)*(sp_s4_27) + (2392112881407/1000000000000 : ℝ)*(f.failure) + (130665445411/25000000000 : ℝ)*(f.sum) + (297877993201862993/16497635500000000000000000000000 : ℝ)*base62 + (361003817487011/1333250000000000000000000000 : ℝ)*base65 + (139333193691513/154675000000000000000000000 : ℝ)*base67 + (1693787966274591/2666500000000000000000000000 : ℝ)*base69 + (441706395786327923/1072599625000000000000000000000 : ℝ)*base70 + (1867369273995531/2735300000000000000000000000 : ℝ)*base73 + (24694406481321/154675000000000000000000000 : ℝ)*base74 + (1879621574307/80450000000000000000000000 : ℝ)*base77 + (4912508347435716843/16923301100000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base85 + (20529/100000000000000000 : ℝ)*base87 + (20529/100000000000000000 : ℝ)*base89 + (20529/100000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s4_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9759/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(9759/25000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (369635520779832553687954847337/56407477978937500000000000000000000 : ℝ) := by norm_num
    linear_combination (5481377/1000000000000 : ℝ)*(base15) + (208532637171/1000000000000 : ℝ)*(base40) + (1775386656941/500000000000 : ℝ)*(major_s4_0) + (1775386656941/500000000000 : ℝ)*(major_s4_1) + (1775386656941/500000000000 : ℝ)*(major_s4_2) + (15323527/500000000000 : ℝ)*(sp_s4_0) + (28312639/1000000000000 : ℝ)*(sp_s4_1) + (11905407/1000000000000 : ℝ)*(sp_s4_2) + (2381747/100000000000 : ℝ)*(sp_s4_9) + (18274333/500000000000 : ℝ)*(sp_s4_20) + (1217946705659/250000000000 : ℝ)*(sp_s4_21) + (194871347027/40000000000 : ℝ)*(sp_s4_22) + (4871781746813/1000000000000 : ℝ)*(sp_s4_23) + (55742260627/25000000000 : ℝ)*(sp_s4_27) + (1114863486873/500000000000 : ℝ)*(f.failure) + (4871817469691/1000000000000 : ℝ)*(f.sum) + (2480743846441784631/16497635500000000000000000000000 : ℝ)*base63 + (889408814919513/1333250000000000000000000000 : ℝ)*base65 + (550244621039299/928050000000000000000000000 : ℝ)*base67 + (347383514878853/2666500000000000000000000000 : ℝ)*base69 + (457092708194655941/1072599625000000000000000000000 : ℝ)*base71 + (319742418459457/2735300000000000000000000000 : ℝ)*base72 + (108358049589237/154675000000000000000000000 : ℝ)*base75 + (77801646533741/80450000000000000000000000 : ℝ)*base77 + (11669793371510711483/50769903300000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base80 + (1/1000000000000 : ℝ)*base84 + (35369/50000000000000000 : ℝ)*base86 + (35369/50000000000000000 : ℝ)*base88 + (35369/50000000000000000 : ℝ)*base90 + hcertificate_margin
  exact ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((27353/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(27353/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(55683/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(55683/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(5333/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(5333/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1259/3125 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1259/3125 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40899/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(40899/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9759/25000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(9759/25000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c309063_s4 p hpa hpb X hX hprev3

#print axioms solution
