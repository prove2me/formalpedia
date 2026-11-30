-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1103_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:02:21.012191+00:00
-- url     : https://prove2.me/submissions/cc8be4be-7615-4acf-859c-582dda6bfa8f

import Theorems.hex_2f.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_majorant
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
theorem frame_box_of_interval_base {p k A d ell u v w rho lo : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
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
    · intro i j hij
      rw [pair_relabel]
      exact hlower (e i) (e j) (e.injective.ne hij)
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

theorem frame_interval_of_base {p k A d rho lo R L : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      (∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) →
      L*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → L*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      L*pair X (e 0) (e 0) ≤ pair X (e 0) (e 1) ∧
        pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hlower (e i) (e j) (e.injective.ne hij))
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


theorem rectangle_pair_majorant {p a lo hi c alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1) (halpha : 0 ≤ alpha)
    (hc : 1 ≤ c+2*alpha*lo)
    (hcorner00 : 1+2*lo^a ≤ (c+2*alpha*lo)^a)
    (hcorner10 : 1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a)
    (hcorner11 : 1+2*hi^a ≤ (c+2*alpha*hi)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hmain : ∀ i, 0 ≤ pair X i i)
    (hlower : ∀ i h, i ≠ h → lo*pair X i i ≤ pair X i h)
    (hupper : ∀ i h, i ≠ h → |pair X i h| ≤ hi*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ c*pair X i i+alpha*(pair X i j+pair X i l) := by
  have hh := rectangle_majorant hp ha hap hlo hlohi hhi halpha hc hcorner00 hcorner10 hcorner11
    (hmain i) (hlower i j hij) ((le_abs_self _).trans (hupper i j hij))
    (hlower i l hil) ((le_abs_self _).trans (hupper i l hil))
  have he : lpNorm p (pair X i) =
      (|pair X i i|^p+|pair X i j|^p+|pair X i l|^p)^(1/p) := by
    simp only [lpNorm,Real.norm_eq_abs]
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
    all_goals simp [Fin.sum_univ_three] <;> ring
  rw [he]
  exact hh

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
theorem support_rectangle_w1103_s3_0 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-2181418907/10000000000 : ℝ)*x 0 + (5433338383/10000000000 : ℝ)*x 1 + (5228267103/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2181418907/10000000000 : ℝ)^1037 ≤ (827690078439/6250000000000 : ℝ)^781 := by
    have hnat : (2181418907 : ℕ)^1037*6250000000000^781 ≤ 827690078439^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2181418907 10000000000 827690078439 6250000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5433338383/10000000000 : ℝ)^1037 ≤ (22243116792537/50000000000000 : ℝ)^781 := by
    have hnat : (5433338383 : ℕ)^1037*50000000000000^781 ≤ 22243116792537^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5433338383 10000000000 22243116792537 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5228267103/10000000000 : ℝ)^1037 ≤ (5283840642503/12500000000000 : ℝ)^781 := by
    have hnat : (5228267103 : ℕ)^1037*12500000000000^781 ≤ 5283840642503^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5228267103 10000000000 5283840642503 12500000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2181418907/10000000000 : ℝ), (5433338383/10000000000 : ℝ), (5228267103/10000000000 : ℝ)] ![(827690078439/6250000000000 : ℝ), (22243116792537/50000000000000 : ℝ), (5283840642503/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2181418907/10000000000 : ℝ)|^1037 ≤ (827690078439/6250000000000 : ℝ)^781
        have hw : |(-2181418907/10000000000 : ℝ)|=(2181418907/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5433338383/10000000000 : ℝ)|^1037 ≤ (22243116792537/50000000000000 : ℝ)^781
        have hw : |(5433338383/10000000000 : ℝ)|=(5433338383/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5228267103/10000000000 : ℝ)|^1037 ≤ (5283840642503/12500000000000 : ℝ)^781
        have hw : |(5228267103/10000000000 : ℝ)|=(5228267103/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s3_1 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (267737577/500000000 : ℝ)*x 0 + (-457267437/2000000000 : ℝ)*x 1 + (2614133621/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (267737577/500000000 : ℝ)^1037 ≤ (21816957103351/50000000000000 : ℝ)^781 := by
    have hnat : (267737577 : ℕ)^1037*50000000000000^781 ≤ 21816957103351^781*500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      267737577 500000000 21816957103351 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (457267437/2000000000 : ℝ)^1037 ≤ (7047679574101/50000000000000 : ℝ)^781 := by
    have hnat : (457267437 : ℕ)^1037*50000000000000^781 ≤ 7047679574101^781*2000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      457267437 2000000000 7047679574101 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2614133621/5000000000 : ℝ)^1037 ≤ (8454145326443/20000000000000 : ℝ)^781 := by
    have hnat : (2614133621 : ℕ)^1037*20000000000000^781 ≤ 8454145326443^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2614133621 5000000000 8454145326443 20000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(267737577/500000000 : ℝ), (-457267437/2000000000 : ℝ), (2614133621/5000000000 : ℝ)] ![(21816957103351/50000000000000 : ℝ), (7047679574101/50000000000000 : ℝ), (8454145326443/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(267737577/500000000 : ℝ)|^1037 ≤ (21816957103351/50000000000000 : ℝ)^781
        have hw : |(267737577/500000000 : ℝ)|=(267737577/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-457267437/2000000000 : ℝ)|^1037 ≤ (7047679574101/50000000000000 : ℝ)^781
        have hw : |(-457267437/2000000000 : ℝ)|=(457267437/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2614133621/5000000000 : ℝ)|^1037 ≤ (8454145326443/20000000000000 : ℝ)^781
        have hw : |(2614133621/5000000000 : ℝ)|=(2614133621/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s3_2 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (2677375841/5000000000 : ℝ)*x 0 + (2614133669/5000000000 : ℝ)*x 1 + (-2286336871/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2677375841/5000000000 : ℝ)^1037 ≤ (4363391574309/10000000000000 : ℝ)^781 := by
    have hnat : (2677375841 : ℕ)^1037*10000000000000^781 ≤ 4363391574309^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2677375841 5000000000 4363391574309 10000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2614133669/5000000000 : ℝ)^1037 ≤ (42270727662793/100000000000000 : ℝ)^781 := by
    have hnat : (2614133669 : ℕ)^1037*100000000000000^781 ≤ 42270727662793^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2614133669 5000000000 42270727662793 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2286336871/10000000000 : ℝ)^1037 ≤ (7047678288923/50000000000000 : ℝ)^781 := by
    have hnat : (2286336871 : ℕ)^1037*50000000000000^781 ≤ 7047678288923^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2286336871 10000000000 7047678288923 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2677375841/5000000000 : ℝ), (2614133669/5000000000 : ℝ), (-2286336871/10000000000 : ℝ)] ![(4363391574309/10000000000000 : ℝ), (42270727662793/100000000000000 : ℝ), (7047678288923/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2677375841/5000000000 : ℝ)|^1037 ≤ (4363391574309/10000000000000 : ℝ)^781
        have hw : |(2677375841/5000000000 : ℝ)|=(2677375841/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2614133669/5000000000 : ℝ)|^1037 ≤ (42270727662793/100000000000000 : ℝ)^781
        have hw : |(2614133669/5000000000 : ℝ)|=(2614133669/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2286336871/10000000000 : ℝ)|^1037 ≤ (7047678288923/50000000000000 : ℝ)^781
        have hw : |(-2286336871/10000000000 : ℝ)|=(2286336871/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s3_3 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (4265307/9765625 : ℝ)*x 0 + (4169946061/10000000000 : ℝ)*x 1 + (4574810457/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4265307/9765625 : ℝ)^1037 ≤ (16645610359161/50000000000000 : ℝ)^781 := by
    have hnat : (4265307 : ℕ)^1037*50000000000000^781 ≤ 16645610359161^781*9765625^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4265307 9765625 16645610359161 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4169946061/10000000000 : ℝ)^1037 ≤ (1252203534801/4000000000000 : ℝ)^781 := by
    have hnat : (4169946061 : ℕ)^1037*4000000000000^781 ≤ 1252203534801^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4169946061 10000000000 1252203534801 4000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4574810457/10000000000 : ℝ)^1037 ≤ (8850922724659/25000000000000 : ℝ)^781 := by
    have hnat : (4574810457 : ℕ)^1037*25000000000000^781 ≤ 8850922724659^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4574810457 10000000000 8850922724659 25000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4265307/9765625 : ℝ), (4169946061/10000000000 : ℝ), (4574810457/10000000000 : ℝ)] ![(16645610359161/50000000000000 : ℝ), (1252203534801/4000000000000 : ℝ), (8850922724659/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4265307/9765625 : ℝ)|^1037 ≤ (16645610359161/50000000000000 : ℝ)^781
        have hw : |(4265307/9765625 : ℝ)|=(4265307/9765625 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4169946061/10000000000 : ℝ)|^1037 ≤ (1252203534801/4000000000000 : ℝ)^781
        have hw : |(4169946061/10000000000 : ℝ)|=(4169946061/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4574810457/10000000000 : ℝ)|^1037 ≤ (8850922724659/25000000000000 : ℝ)^781
        have hw : |(4574810457/10000000000 : ℝ)|=(4574810457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s3_4 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-545359851/2500000000 : ℝ)*x 0 + (1045817059/2000000000 : ℝ)*x 1 + (2716257603/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (545359851/2500000000 : ℝ)^1037 ≤ (1655400809603/12500000000000 : ℝ)^781 := by
    have hnat : (545359851 : ℕ)^1037*12500000000000^781 ≤ 1655400809603^781*2500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      545359851 2500000000 1655400809603 12500000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1045817059/2000000000 : ℝ)^1037 ≤ (21139754405111/50000000000000 : ℝ)^781 := by
    have hnat : (1045817059 : ℕ)^1037*50000000000000^781 ≤ 21139754405111^781*2000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1045817059 2000000000 21139754405111 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2716257603/5000000000 : ℝ)^1037 ≤ (8895456939507/20000000000000 : ℝ)^781 := by
    have hnat : (2716257603 : ℕ)^1037*20000000000000^781 ≤ 8895456939507^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2716257603 5000000000 8895456939507 20000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-545359851/2500000000 : ℝ), (1045817059/2000000000 : ℝ), (2716257603/5000000000 : ℝ)] ![(1655400809603/12500000000000 : ℝ), (21139754405111/50000000000000 : ℝ), (8895456939507/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-545359851/2500000000 : ℝ)|^1037 ≤ (1655400809603/12500000000000 : ℝ)^781
        have hw : |(-545359851/2500000000 : ℝ)|=(545359851/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1045817059/2000000000 : ℝ)|^1037 ≤ (21139754405111/50000000000000 : ℝ)^781
        have hw : |(1045817059/2000000000 : ℝ)|=(1045817059/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2716257603/5000000000 : ℝ)|^1037 ≤ (8895456939507/20000000000000 : ℝ)^781
        have hw : |(2716257603/5000000000 : ℝ)|=(2716257603/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s3_5 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (1060589567/2000000000 : ℝ)*x 0 + (-1041044687/5000000000 : ℝ)*x 1 + (5432515317/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1060589567/2000000000 : ℝ)^1037 ≤ (10768576927083/25000000000000 : ℝ)^781 := by
    have hnat : (1060589567 : ℕ)^1037*25000000000000^781 ≤ 10768576927083^781*2000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1060589567 2000000000 10768576927083 25000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1041044687/5000000000 : ℝ)^1037 ≤ (12448406370571/100000000000000 : ℝ)^781 := by
    have hnat : (1041044687 : ℕ)^1037*100000000000000^781 ≤ 12448406370571^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1041044687 5000000000 12448406370571 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5432515317/10000000000 : ℝ)^1037 ≤ (44477285904203/100000000000000 : ℝ)^781 := by
    have hnat : (5432515317 : ℕ)^1037*100000000000000^781 ≤ 44477285904203^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5432515317 10000000000 44477285904203 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1060589567/2000000000 : ℝ), (-1041044687/5000000000 : ℝ), (5432515317/10000000000 : ℝ)] ![(10768576927083/25000000000000 : ℝ), (12448406370571/100000000000000 : ℝ), (44477285904203/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1060589567/2000000000 : ℝ)|^1037 ≤ (10768576927083/25000000000000 : ℝ)^781
        have hw : |(1060589567/2000000000 : ℝ)|=(1060589567/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1041044687/5000000000 : ℝ)|^1037 ≤ (12448406370571/100000000000000 : ℝ)^781
        have hw : |(-1041044687/5000000000 : ℝ)|=(1041044687/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5432515317/10000000000 : ℝ)|^1037 ≤ (44477285904203/100000000000000 : ℝ)^781
        have hw : |(5432515317/10000000000 : ℝ)|=(5432515317/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s3_6 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (2651474191/5000000000 : ℝ)*x 0 + (1086503107/2000000000 : ℝ)*x 1 + (-2082088333/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2651474191/5000000000 : ℝ)^1037 ≤ (43074313607843/100000000000000 : ℝ)^781 := by
    have hnat : (2651474191 : ℕ)^1037*100000000000000^781 ≤ 43074313607843^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2651474191 5000000000 43074313607843 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1086503107/2000000000 : ℝ)^1037 ≤ (44477288274057/100000000000000 : ℝ)^781 := by
    have hnat : (1086503107 : ℕ)^1037*100000000000000^781 ≤ 44477288274057^781*2000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1086503107 2000000000 44477288274057 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2082088333/10000000000 : ℝ)^1037 ≤ (12448398106523/100000000000000 : ℝ)^781 := by
    have hnat : (2082088333 : ℕ)^1037*100000000000000^781 ≤ 12448398106523^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2082088333 10000000000 12448398106523 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2651474191/5000000000 : ℝ), (1086503107/2000000000 : ℝ), (-2082088333/10000000000 : ℝ)] ![(43074313607843/100000000000000 : ℝ), (44477288274057/100000000000000 : ℝ), (12448398106523/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2651474191/5000000000 : ℝ)|^1037 ≤ (43074313607843/100000000000000 : ℝ)^781
        have hw : |(2651474191/5000000000 : ℝ)|=(2651474191/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1086503107/2000000000 : ℝ)|^1037 ≤ (44477288274057/100000000000000 : ℝ)^781
        have hw : |(1086503107/2000000000 : ℝ)|=(1086503107/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2082088333/10000000000 : ℝ)|^1037 ≤ (12448398106523/100000000000000 : ℝ)^781
        have hw : |(-2082088333/10000000000 : ℝ)|=(2082088333/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s3_7 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (4367713613/10000000000 : ℝ)*x 0 + (4573195963/10000000000 : ℝ)*x 1 + (4171570299/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4367713613/10000000000 : ℝ)^1037 ≤ (6658323580541/20000000000000 : ℝ)^781 := by
    have hnat : (4367713613 : ℕ)^1037*20000000000000^781 ≤ 6658323580541^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4367713613 10000000000 6658323580541 20000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4573195963/10000000000 : ℝ)^1037 ≤ (7077420423547/20000000000000 : ℝ)^781 := by
    have hnat : (4573195963 : ℕ)^1037*20000000000000^781 ≤ 7077420423547^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4573195963 10000000000 7077420423547 20000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4171570299/10000000000 : ℝ)^1037 ≤ (3132127996409/10000000000000 : ℝ)^781 := by
    have hnat : (4171570299 : ℕ)^1037*10000000000000^781 ≤ 3132127996409^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4171570299 10000000000 3132127996409 10000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4367713613/10000000000 : ℝ), (4573195963/10000000000 : ℝ), (4171570299/10000000000 : ℝ)] ![(6658323580541/20000000000000 : ℝ), (7077420423547/20000000000000 : ℝ), (3132127996409/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4367713613/10000000000 : ℝ)|^1037 ≤ (6658323580541/20000000000000 : ℝ)^781
        have hw : |(4367713613/10000000000 : ℝ)|=(4367713613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4573195963/10000000000 : ℝ)|^1037 ≤ (7077420423547/20000000000000 : ℝ)^781
        have hw : |(4573195963/10000000000 : ℝ)|=(4573195963/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4171570299/10000000000 : ℝ)|^1037 ≤ (3132127996409/10000000000000 : ℝ)^781
        have hw : |(4171570299/10000000000 : ℝ)|=(4171570299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1103_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74356671/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8311/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (889/10000 : ℝ)*pair X i i ≤ pair X i h) :
    (2629/25000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (2971/20000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (8311/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (889/10000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (8311/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (889/10000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (8311/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (889/10000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (8311/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (889/10000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (8311/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (889/10000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (8311/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (889/10000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (889/10000 : ℝ) ^ (8295/2048 : ℝ) ≤ (276512136171347/5000000000000000000 : ℝ) := by
    have hpowers : (889/10000 : ℝ)^8295 ≤ (276512136171347/5000000000000000000 : ℝ)^2048 := by
      have hnat : (889 : ℕ)^8295*5000000000000000000^2048 ≤ 276512136171347^2048*10000^8295 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        889 10000 276512136171347 5000000000000000000 8295 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (889/10000 : ℝ)) (X := (276512136171347/5000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (8311/50000 : ℝ) ^ (8295/2048 : ℝ) ≤ (17437289142746061/25000000000000000000 : ℝ) := by
    have hpowers : (8311/50000 : ℝ)^8295 ≤ (17437289142746061/25000000000000000000 : ℝ)^2048 := by
      have hnat : (8311 : ℕ)^8295*25000000000000000000^2048 ≤ 17437289142746061^2048*50000^8295 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8311 50000 17437289142746061 25000000000000000000 8295 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8311/50000 : ℝ)) (X := (17437289142746061/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (2500276512136171347/2500000000000000000 : ℝ) ≤ (10000273067279563/10000000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (2500276512136171347/2500000000000000000 : ℝ)^2048 ≤ (10000273067279563/10000000000000000 : ℝ)^8295 := by
      have hnat : (2500276512136171347 : ℕ)^2048*10000000000000000^8295 ≤ 10000273067279563^8295*2500000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2500276512136171347 2500000000000000000 10000273067279563 10000000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000273067279563/10000000000000000 : ℝ)) (X := (2500276512136171347/2500000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (6254704962455900699/6250000000000000000 : ℝ) ≤ (10001858089528167/10000000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (6254704962455900699/6250000000000000000 : ℝ)^2048 ≤ (10001858089528167/10000000000000000 : ℝ)^8295 := by
      have hnat : (6254704962455900699 : ℕ)^2048*10000000000000000^8295 ≤ 10001858089528167^8295*6250000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6254704962455900699 6250000000000000000 10001858089528167 10000000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001858089528167/10000000000000000 : ℝ)) (X := (6254704962455900699/6250000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (12517437289142746061/12500000000000000000 : ℝ) ≤ (10003443111776771/10000000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (12517437289142746061/12500000000000000000 : ℝ)^2048 ≤ (10003443111776771/10000000000000000 : ℝ)^8295 := by
      have hnat : (12517437289142746061 : ℕ)^2048*10000000000000000^8295 ≤ 10003443111776771^8295*12500000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12517437289142746061 12500000000000000000 10003443111776771 10000000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10003443111776771/10000000000000000 : ℝ)) (X := (12517437289142746061/12500000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(276512136171347/5000000000000000000 : ℝ) ≤ ((19323482415156350499/19330000000000000000 : ℝ)+2*(396255562151/193300000000000 : ℝ)*(889/10000 : ℝ))^(8295/2048 : ℝ) := by
    rw [show (19323482415156350499/19330000000000000000 : ℝ)+2*(396255562151/193300000000000 : ℝ)*(889/10000 : ℝ)=(10000273067279563/10000000000000000 : ℝ) by norm_num, show 1+2*(276512136171347/5000000000000000000 : ℝ)=(2500276512136171347/2500000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(17437289142746061/25000000000000000000 : ℝ)+(276512136171347/5000000000000000000 : ℝ) ≤ ((19323482415156350499/19330000000000000000 : ℝ)+(396255562151/193300000000000 : ℝ)*((8311/50000 : ℝ)+(889/10000 : ℝ)))^(8295/2048 : ℝ) := by
    rw [show (19323482415156350499/19330000000000000000 : ℝ)+(396255562151/193300000000000 : ℝ)*((8311/50000 : ℝ)+(889/10000 : ℝ))=(10001858089528167/10000000000000000 : ℝ) by norm_num, show 1+(17437289142746061/25000000000000000000 : ℝ)+(276512136171347/5000000000000000000 : ℝ)=(6254704962455900699/6250000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(17437289142746061/25000000000000000000 : ℝ) ≤ ((19323482415156350499/19330000000000000000 : ℝ)+2*(396255562151/193300000000000 : ℝ)*(8311/50000 : ℝ))^(8295/2048 : ℝ) := by
    rw [show (19323482415156350499/19330000000000000000 : ℝ)+2*(396255562151/193300000000000 : ℝ)*(8311/50000 : ℝ)=(10003443111776771/10000000000000000 : ℝ) by norm_num, show 1+2*(17437289142746061/25000000000000000000 : ℝ)=(12517437289142746061/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (19323482415156350499/19330000000000000000 : ℝ)*(X 1 0+X 2 0)+(396255562151/193300000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (889/10000 : ℝ)) (hi := (8311/50000 : ℝ)) (c := (19323482415156350499/19330000000000000000 : ℝ)) (alpha := (396255562151/193300000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (19323482415156350499/19330000000000000000 : ℝ)*(X 0 1+X 2 1)+(396255562151/193300000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (889/10000 : ℝ)) (hi := (8311/50000 : ℝ)) (c := (19323482415156350499/19330000000000000000 : ℝ)) (alpha := (396255562151/193300000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (19323482415156350499/19330000000000000000 : ℝ)*(X 0 2+X 1 2)+(396255562151/193300000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (889/10000 : ℝ)) (hi := (8311/50000 : ℝ)) (c := (19323482415156350499/19330000000000000000 : ℝ)) (alpha := (396255562151/193300000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2181418907/10000000000 : ℝ)*X 0 0+(5433338383/10000000000 : ℝ)*X 0 1+(5228267103/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((267737577/500000000 : ℝ)*X 1 0+(-457267437/2000000000 : ℝ)*X 1 1+(2614133621/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2677375841/5000000000 : ℝ)*X 2 0+(2614133669/5000000000 : ℝ)*X 2 1+(-2286336871/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4265307/9765625 : ℝ)*X 0 0+(4169946061/10000000000 : ℝ)*X 0 1+(4574810457/10000000000 : ℝ)*X 0 2+(4265307/9765625 : ℝ)*X 1 0+(4169946061/10000000000 : ℝ)*X 1 1+(4574810457/10000000000 : ℝ)*X 1 2+(4265307/9765625 : ℝ)*X 2 0+(4169946061/10000000000 : ℝ)*X 2 1+(4574810457/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-545359851/2500000000 : ℝ)*X 0 0+(1045817059/2000000000 : ℝ)*X 0 1+(2716257603/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1060589567/2000000000 : ℝ)*X 1 0+(-1041044687/5000000000 : ℝ)*X 1 1+(5432515317/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2651474191/5000000000 : ℝ)*X 2 0+(1086503107/2000000000 : ℝ)*X 2 1+(-2082088333/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4367713613/10000000000 : ℝ)*X 0 0+(4573195963/10000000000 : ℝ)*X 0 1+(4171570299/10000000000 : ℝ)*X 0 2+(4367713613/10000000000 : ℝ)*X 1 0+(4573195963/10000000000 : ℝ)*X 1 1+(4171570299/10000000000 : ℝ)*X 1 2+(4367713613/10000000000 : ℝ)*X 2 0+(4573195963/10000000000 : ℝ)*X 2 1+(4171570299/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (443543515584970422421632237/241625000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (855232291/100000000000000 : ℝ)*(base19) + (818798551/100000000000000 : ℝ)*(base23) + (24185567/25000000000000 : ℝ)*(lower2) + (35929013/25000000000000 : ℝ)*(upper5) + (918296709716421/25000000000000 : ℝ)*(major0) + (918296709716421/25000000000000 : ℝ)*(major1) + (918296709716421/25000000000000 : ℝ)*(major2) + (4876370769985961/100000000000000 : ℝ)*(sp0) + (4876393213667161/100000000000000 : ℝ)*(sp1) + (195055791683791/4000000000000 : ℝ)*(sp2) + (617492688256273/25000000000000 : ℝ)*(sp3) + (4968181473/20000000000000 : ℝ)*(sp4) + (1541993873/100000000000000 : ℝ)*(sp5) + (362631199/5000000000000 : ℝ)*(sp7) + (154373625353067/6250000000000 : ℝ)*(f.failure) + (2438197805446663/50000000000000 : ℝ)*(f.sum) + (34362175283201/9665000000000000000000000000 : ℝ)*base66 + (1030838155263555921/483250000000000000000000000000000 : ℝ)*base68 + (290320881698694079/483250000000000000000000000000000 : ℝ)*base69 + (69451134046805921/483250000000000000000000000000000 : ℝ)*base72 + (14661009278059/9665000000000000000000000000 : ℝ)*base73 + (1511948113826194079/483250000000000000000000000000000 : ℝ)*base75 + (3410578161575555921/483250000000000000000000000000000 : ℝ)*base78 + (877077772712555921/483250000000000000000000000000000 : ℝ)*base80 + (5449342570651/9665000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (740043/312500000000000000000 : ℝ)*base90 + (740043/312500000000000000000 : ℝ)*base92 + (740043/312500000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (3602993109023157070027188447/483250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (340169309/20000000000000 : ℝ)*(base19) + (2876504831/100000000000000 : ℝ)*(base23) + (165847811/100000000000000 : ℝ)*(upper2) + (148589301/50000000000000 : ℝ)*(upper3) + (159249479/100000000000000 : ℝ)*(upper5) + (1851395204329351/50000000000000 : ℝ)*(major0) + (1851395204329351/50000000000000 : ℝ)*(major1) + (1851395204329351/50000000000000 : ℝ)*(major2) + (5231331343/20000000000000 : ℝ)*(sp1) + (1564622327/2500000000000 : ℝ)*(sp2) + (2457848048931241/50000000000000 : ℝ)*(sp4) + (2457834120179611/50000000000000 : ℝ)*(sp5) + (1228907659116143/25000000000000 : ℝ)*(sp6) + (497976894185957/20000000000000 : ℝ)*(sp7) + (497976894185957/20000000000000 : ℝ)*(f.failure) + (2457848048931241/50000000000000 : ℝ)*(f.sum) + (3995603252203/9665000000000000000000000000 : ℝ)*base66 + (849552264753203851/966500000000000000000000000000000 : ℝ)*base68 + (986510818123796149/966500000000000000000000000000000 : ℝ)*base69 + (7802383186001796149/966500000000000000000000000000000 : ℝ)*base71 + (4226942904289/4832500000000000000000000000 : ℝ)*base74 + (5594515368124203851/966500000000000000000000000000000 : ℝ)*base76 + (299890303599203851/966500000000000000000000000000000 : ℝ)*base78 + (2487716481608203851/966500000000000000000000000000000 : ℝ)*base80 + (19286975025267/9665000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (2530853/1000000000000000000000 : ℝ)*base90 + (2530853/1000000000000000000000 : ℝ)*base92 + (2530853/1000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1103_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74356671/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8311/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (889/10000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2629/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (2971/20000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1103_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1103_s4_0 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-546187659/2500000000 : ℝ)*x 0 + (2701917669/5000000000 : ℝ)*x 1 + (5255592239/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (546187659/2500000000 : ℝ)^1037 ≤ (13269904267319/100000000000000 : ℝ)^781 := by
    have hnat : (546187659 : ℕ)^1037*100000000000000^781 ≤ 13269904267319^781*2500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      546187659 2500000000 13269904267319 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2701917669/5000000000 : ℝ)^1037 ≤ (44165779132399/100000000000000 : ℝ)^781 := by
    have hnat : (2701917669 : ℕ)^1037*100000000000000^781 ≤ 44165779132399^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2701917669 5000000000 44165779132399 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5255592239/10000000000 : ℝ)^1037 ≤ (21282158292533/50000000000000 : ℝ)^781 := by
    have hnat : (5255592239 : ℕ)^1037*50000000000000^781 ≤ 21282158292533^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5255592239 10000000000 21282158292533 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-546187659/2500000000 : ℝ), (2701917669/5000000000 : ℝ), (5255592239/10000000000 : ℝ)] ![(13269904267319/100000000000000 : ℝ), (44165779132399/100000000000000 : ℝ), (21282158292533/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-546187659/2500000000 : ℝ)|^1037 ≤ (13269904267319/100000000000000 : ℝ)^781
        have hw : |(-546187659/2500000000 : ℝ)|=(546187659/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2701917669/5000000000 : ℝ)|^1037 ≤ (44165779132399/100000000000000 : ℝ)^781
        have hw : |(2701917669/5000000000 : ℝ)|=(2701917669/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5255592239/10000000000 : ℝ)|^1037 ≤ (21282158292533/50000000000000 : ℝ)^781
        have hw : |(5255592239/10000000000 : ℝ)|=(5255592239/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s4_1 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (1336853587/2500000000 : ℝ)*x 0 + (-2260117283/10000000000 : ℝ)*x 1 + (5255592759/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1336853587/2500000000 : ℝ)^1037 ≤ (10888636576859/25000000000000 : ℝ)^781 := by
    have hnat : (1336853587 : ℕ)^1037*25000000000000^781 ≤ 10888636576859^781*2500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1336853587 2500000000 10888636576859 25000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2260117283/10000000000 : ℝ)^1037 ≤ (2776226301697/20000000000000 : ℝ)^781 := by
    have hnat : (2260117283 : ℕ)^1037*20000000000000^781 ≤ 2776226301697^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2260117283 10000000000 2776226301697 20000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5255592759/10000000000 : ℝ)^1037 ≤ (4256432217691/10000000000000 : ℝ)^781 := by
    have hnat : (5255592759 : ℕ)^1037*10000000000000^781 ≤ 4256432217691^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5255592759 10000000000 4256432217691 10000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1336853587/2500000000 : ℝ), (-2260117283/10000000000 : ℝ), (5255592759/10000000000 : ℝ)] ![(10888636576859/25000000000000 : ℝ), (2776226301697/20000000000000 : ℝ), (4256432217691/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1336853587/2500000000 : ℝ)|^1037 ≤ (10888636576859/25000000000000 : ℝ)^781
        have hw : |(1336853587/2500000000 : ℝ)|=(1336853587/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2260117283/10000000000 : ℝ)|^1037 ≤ (2776226301697/20000000000000 : ℝ)^781
        have hw : |(-2260117283/10000000000 : ℝ)|=(2260117283/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5255592759/10000000000 : ℝ)|^1037 ≤ (4256432217691/10000000000000 : ℝ)^781
        have hw : |(5255592759/10000000000 : ℝ)|=(5255592759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s4_2 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (5347414157/10000000000 : ℝ)*x 0 + (5255592747/10000000000 : ℝ)*x 1 + (-2260117551/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5347414157/10000000000 : ℝ)^1037 ≤ (21777272120907/50000000000000 : ℝ)^781 := by
    have hnat : (5347414157 : ℕ)^1037*50000000000000^781 ≤ 21777272120907^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5347414157 10000000000 21777272120907 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5255592747/10000000000 : ℝ)^1037 ≤ (10641080511967/25000000000000 : ℝ)^781 := by
    have hnat : (5255592747 : ℕ)^1037*25000000000000^781 ≤ 10641080511967^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5255592747 10000000000 10641080511967 25000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2260117551/10000000000 : ℝ)^1037 ≤ (13881133694013/100000000000000 : ℝ)^781 := by
    have hnat : (2260117551 : ℕ)^1037*100000000000000^781 ≤ 13881133694013^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2260117551 10000000000 13881133694013 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5347414157/10000000000 : ℝ), (5255592747/10000000000 : ℝ), (-2260117551/10000000000 : ℝ)] ![(21777272120907/50000000000000 : ℝ), (10641080511967/25000000000000 : ℝ), (13881133694013/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5347414157/10000000000 : ℝ)|^1037 ≤ (21777272120907/50000000000000 : ℝ)^781
        have hw : |(5347414157/10000000000 : ℝ)|=(5347414157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5255592747/10000000000 : ℝ)|^1037 ≤ (10641080511967/25000000000000 : ℝ)^781
        have hw : |(5255592747/10000000000 : ℝ)|=(5255592747/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2260117551/10000000000 : ℝ)|^1037 ≤ (13881133694013/100000000000000 : ℝ)^781
        have hw : |(-2260117551/10000000000 : ℝ)|=(2260117551/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s4_3 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (4369659941/10000000000 : ℝ)*x 0 + (4225783767/10000000000 : ℝ)*x 1 + (4518454821/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4369659941/10000000000 : ℝ)^1037 ≤ (16655658724269/50000000000000 : ℝ)^781 := by
    have hnat : (4369659941 : ℕ)^1037*50000000000000^781 ≤ 16655658724269^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4369659941 10000000000 16655658724269 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4225783767/10000000000 : ℝ)^1037 ≤ (31862901855291/100000000000000 : ℝ)^781 := by
    have hnat : (4225783767 : ℕ)^1037*100000000000000^781 ≤ 31862901855291^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4225783767 10000000000 31862901855291 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4518454821/10000000000 : ℝ)^1037 ≤ (34825780678287/100000000000000 : ℝ)^781 := by
    have hnat : (4518454821 : ℕ)^1037*100000000000000^781 ≤ 34825780678287^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4518454821 10000000000 34825780678287 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4369659941/10000000000 : ℝ), (4225783767/10000000000 : ℝ), (4518454821/10000000000 : ℝ)] ![(16655658724269/50000000000000 : ℝ), (31862901855291/100000000000000 : ℝ), (34825780678287/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4369659941/10000000000 : ℝ)|^1037 ≤ (16655658724269/50000000000000 : ℝ)^781
        have hw : |(4369659941/10000000000 : ℝ)|=(4369659941/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4225783767/10000000000 : ℝ)|^1037 ≤ (31862901855291/100000000000000 : ℝ)^781
        have hw : |(4225783767/10000000000 : ℝ)|=(4225783767/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4518454821/10000000000 : ℝ)|^1037 ≤ (34825780678287/100000000000000 : ℝ)^781
        have hw : |(4518454821/10000000000 : ℝ)|=(4518454821/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s4_4 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-546189491/2500000000 : ℝ)*x 0 + (1051204139/2000000000 : ℝ)*x 1 + (5403405313/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (546189491/2500000000 : ℝ)^1037 ≤ (1326996336621/10000000000000 : ℝ)^781 := by
    have hnat : (546189491 : ℕ)^1037*10000000000000^781 ≤ 1326996336621^781*2500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      546189491 2500000000 1326996336621 10000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1051204139/2000000000 : ℝ)^1037 ≤ (42568924068221/100000000000000 : ℝ)^781 := by
    have hnat : (1051204139 : ℕ)^1037*100000000000000^781 ≤ 42568924068221^781*2000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1051204139 2000000000 42568924068221 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5403405313/10000000000 : ℝ)^1037 ≤ (4416111254341/10000000000000 : ℝ)^781 := by
    have hnat : (5403405313 : ℕ)^1037*10000000000000^781 ≤ 4416111254341^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5403405313 10000000000 4416111254341 10000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-546189491/2500000000 : ℝ), (1051204139/2000000000 : ℝ), (5403405313/10000000000 : ℝ)] ![(1326996336621/10000000000000 : ℝ), (42568924068221/100000000000000 : ℝ), (4416111254341/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-546189491/2500000000 : ℝ)|^1037 ≤ (1326996336621/10000000000000 : ℝ)^781
        have hw : |(-546189491/2500000000 : ℝ)|=(546189491/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1051204139/2000000000 : ℝ)|^1037 ≤ (42568924068221/100000000000000 : ℝ)^781
        have hw : |(1051204139/2000000000 : ℝ)|=(1051204139/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5403405313/10000000000 : ℝ)|^1037 ≤ (4416111254341/10000000000000 : ℝ)^781
        have hw : |(5403405313/10000000000 : ℝ)|=(5403405313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s4_5 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (5309968511/10000000000 : ℝ)*x 0 + (-1056152403/5000000000 : ℝ)*x 1 + (5403405457/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5309968511/10000000000 : ℝ)^1037 ≤ (43150043609959/100000000000000 : ℝ)^781 := by
    have hnat : (5309968511 : ℕ)^1037*100000000000000^781 ≤ 43150043609959^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5309968511 10000000000 43150043609959 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1056152403/5000000000 : ℝ)^1037 ≤ (396526320667/3125000000000 : ℝ)^781 := by
    have hnat : (1056152403 : ℕ)^1037*3125000000000^781 ≤ 396526320667^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1056152403 5000000000 396526320667 3125000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5403405457/10000000000 : ℝ)^1037 ≤ (44161114106063/100000000000000 : ℝ)^781 := by
    have hnat : (5403405457 : ℕ)^1037*100000000000000^781 ≤ 44161114106063^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5403405457 10000000000 44161114106063 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5309968511/10000000000 : ℝ), (-1056152403/5000000000 : ℝ), (5403405457/10000000000 : ℝ)] ![(43150043609959/100000000000000 : ℝ), (396526320667/3125000000000 : ℝ), (44161114106063/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5309968511/10000000000 : ℝ)|^1037 ≤ (43150043609959/100000000000000 : ℝ)^781
        have hw : |(5309968511/10000000000 : ℝ)|=(5309968511/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1056152403/5000000000 : ℝ)|^1037 ≤ (396526320667/3125000000000 : ℝ)^781
        have hw : |(-1056152403/5000000000 : ℝ)|=(1056152403/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5403405457/10000000000 : ℝ)|^1037 ≤ (44161114106063/100000000000000 : ℝ)^781
        have hw : |(5403405457/10000000000 : ℝ)|=(5403405457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s4_6 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (5309968629/10000000000 : ℝ)*x 0 + (5403405313/10000000000 : ℝ)*x 1 + (-2112304843/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5309968629/10000000000 : ℝ)^1037 ≤ (21575022441583/50000000000000 : ℝ)^781 := by
    have hnat : (5309968629 : ℕ)^1037*50000000000000^781 ≤ 21575022441583^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5309968629 10000000000 21575022441583 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5403405313/10000000000 : ℝ)^1037 ≤ (4416111254341/10000000000000 : ℝ)^781 := by
    have hnat : (5403405313 : ℕ)^1037*10000000000000^781 ≤ 4416111254341^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5403405313 10000000000 4416111254341 10000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2112304843/10000000000 : ℝ)^1037 ≤ (12688842556461/100000000000000 : ℝ)^781 := by
    have hnat : (2112304843 : ℕ)^1037*100000000000000^781 ≤ 12688842556461^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2112304843 10000000000 12688842556461 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5309968629/10000000000 : ℝ), (5403405313/10000000000 : ℝ), (-2112304843/10000000000 : ℝ)] ![(21575022441583/50000000000000 : ℝ), (4416111254341/10000000000000 : ℝ), (12688842556461/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5309968629/10000000000 : ℝ)|^1037 ≤ (21575022441583/50000000000000 : ℝ)^781
        have hw : |(5309968629/10000000000 : ℝ)|=(5309968629/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5403405313/10000000000 : ℝ)|^1037 ≤ (4416111254341/10000000000000 : ℝ)^781
        have hw : |(5403405313/10000000000 : ℝ)|=(5403405313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2112304843/10000000000 : ℝ)|^1037 ≤ (12688842556461/100000000000000 : ℝ)^781
        have hw : |(-2112304843/10000000000 : ℝ)|=(2112304843/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s4_7 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (4369674733/10000000000 : ℝ)*x 0 + (225880453/500000000 : ℝ)*x 1 + (528329161/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4369674733/10000000000 : ℝ)^1037 ≤ (33311467175161/100000000000000 : ℝ)^781 := by
    have hnat : (4369674733 : ℕ)^1037*100000000000000^781 ≤ 33311467175161^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4369674733 10000000000 33311467175161 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (225880453/500000000 : ℝ)^1037 ≤ (34817125560747/100000000000000 : ℝ)^781 := by
    have hnat : (225880453 : ℕ)^1037*100000000000000^781 ≤ 34817125560747^781*500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225880453 500000000 34817125560747 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (528329161/1250000000 : ℝ)^1037 ≤ (31871407244759/100000000000000 : ℝ)^781 := by
    have hnat : (528329161 : ℕ)^1037*100000000000000^781 ≤ 31871407244759^781*1250000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      528329161 1250000000 31871407244759 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4369674733/10000000000 : ℝ), (225880453/500000000 : ℝ), (528329161/1250000000 : ℝ)] ![(33311467175161/100000000000000 : ℝ), (34817125560747/100000000000000 : ℝ), (31871407244759/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4369674733/10000000000 : ℝ)|^1037 ≤ (33311467175161/100000000000000 : ℝ)^781
        have hw : |(4369674733/10000000000 : ℝ)|=(4369674733/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(225880453/500000000 : ℝ)|^1037 ≤ (34817125560747/100000000000000 : ℝ)^781
        have hw : |(225880453/500000000 : ℝ)|=(225880453/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(528329161/1250000000 : ℝ)|^1037 ≤ (31871407244759/100000000000000 : ℝ)^781
        have hw : |(528329161/1250000000 : ℝ)|=(528329161/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1103_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74356671/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2971/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2629/25000 : ℝ)*pair X i i ≤ pair X i h) :
    (11099/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7119/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2971/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2629/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2971/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2629/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2971/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2629/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2971/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2629/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2971/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2629/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2971/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2629/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (2629/25000 : ℝ) ^ (8295/2048 : ℝ) ≤ (1091963875950427/10000000000000000000 : ℝ) := by
    have hpowers : (2629/25000 : ℝ)^8295 ≤ (1091963875950427/10000000000000000000 : ℝ)^2048 := by
      have hnat : (2629 : ℕ)^8295*10000000000000000000^2048 ≤ 1091963875950427^2048*25000^8295 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2629 25000 1091963875950427 10000000000000000000 8295 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2629/25000 : ℝ)) (X := (1091963875950427/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (2971/20000 : ℝ) ^ (8295/2048 : ℝ) ≤ (1106067548722773/2500000000000000000 : ℝ) := by
    have hpowers : (2971/20000 : ℝ)^8295 ≤ (1106067548722773/2500000000000000000 : ℝ)^2048 := by
      have hnat : (2971 : ℕ)^8295*2500000000000000000^2048 ≤ 1106067548722773^2048*20000^8295 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2971 20000 1106067548722773 2500000000000000000 8295 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2971/20000 : ℝ)) (X := (1106067548722773/2500000000000000000 : ℝ)) (by norm_num) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (5001091963875950427/5000000000000000000 : ℝ) ≤ (10000539158079083/10000000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (5001091963875950427/5000000000000000000 : ℝ)^2048 ≤ (10000539158079083/10000000000000000 : ℝ)^8295 := by
      have hnat : (5001091963875950427 : ℕ)^2048*10000000000000000^8295 ≤ 10000539158079083^8295*5000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5001091963875950427 5000000000000000000 10000539158079083 10000000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000539158079083/10000000000000000 : ℝ)) (X := (5001091963875950427/5000000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (10005516234070841519/10000000000000000000 : ℝ) ≤ (1250170206472661/1250000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (10005516234070841519/10000000000000000000 : ℝ)^2048 ≤ (1250170206472661/1250000000000000 : ℝ)^8295 := by
      have hnat : (10005516234070841519 : ℕ)^2048*1250000000000000^8295 ≤ 1250170206472661^8295*10000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10005516234070841519 10000000000000000000 1250170206472661 1250000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1250170206472661/1250000000000000 : ℝ)) (X := (10005516234070841519/10000000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (1251106067548722773/1250000000000000000 : ℝ) ≤ (10002184145483493/10000000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (1251106067548722773/1250000000000000000 : ℝ)^2048 ≤ (10002184145483493/10000000000000000 : ℝ)^8295 := by
      have hnat : (1251106067548722773 : ℕ)^2048*10000000000000000^8295 ≤ 10002184145483493^8295*1250000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1251106067548722773 1250000000000000000 10002184145483493 10000000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10002184145483493/10000000000000000 : ℝ)) (X := (1251106067548722773/1250000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1091963875950427/10000000000000000000 : ℝ) ≤ ((43375040719360365577/43390000000000000000 : ℝ)+2*(164498740441/86780000000000 : ℝ)*(2629/25000 : ℝ))^(8295/2048 : ℝ) := by
    rw [show (43375040719360365577/43390000000000000000 : ℝ)+2*(164498740441/86780000000000 : ℝ)*(2629/25000 : ℝ)=(10000539158079083/10000000000000000 : ℝ) by norm_num, show 1+2*(1091963875950427/10000000000000000000 : ℝ)=(5001091963875950427/5000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1106067548722773/2500000000000000000 : ℝ)+(1091963875950427/10000000000000000000 : ℝ) ≤ ((43375040719360365577/43390000000000000000 : ℝ)+(164498740441/86780000000000 : ℝ)*((2971/20000 : ℝ)+(2629/25000 : ℝ)))^(8295/2048 : ℝ) := by
    rw [show (43375040719360365577/43390000000000000000 : ℝ)+(164498740441/86780000000000 : ℝ)*((2971/20000 : ℝ)+(2629/25000 : ℝ))=(1250170206472661/1250000000000000 : ℝ) by norm_num, show 1+(1106067548722773/2500000000000000000 : ℝ)+(1091963875950427/10000000000000000000 : ℝ)=(10005516234070841519/10000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1106067548722773/2500000000000000000 : ℝ) ≤ ((43375040719360365577/43390000000000000000 : ℝ)+2*(164498740441/86780000000000 : ℝ)*(2971/20000 : ℝ))^(8295/2048 : ℝ) := by
    rw [show (43375040719360365577/43390000000000000000 : ℝ)+2*(164498740441/86780000000000 : ℝ)*(2971/20000 : ℝ)=(10002184145483493/10000000000000000 : ℝ) by norm_num, show 1+2*(1106067548722773/2500000000000000000 : ℝ)=(1251106067548722773/1250000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (43375040719360365577/43390000000000000000 : ℝ)*(X 1 0+X 2 0)+(164498740441/86780000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (2629/25000 : ℝ)) (hi := (2971/20000 : ℝ)) (c := (43375040719360365577/43390000000000000000 : ℝ)) (alpha := (164498740441/86780000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (43375040719360365577/43390000000000000000 : ℝ)*(X 0 1+X 2 1)+(164498740441/86780000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (2629/25000 : ℝ)) (hi := (2971/20000 : ℝ)) (c := (43375040719360365577/43390000000000000000 : ℝ)) (alpha := (164498740441/86780000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (43375040719360365577/43390000000000000000 : ℝ)*(X 0 2+X 1 2)+(164498740441/86780000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (2629/25000 : ℝ)) (hi := (2971/20000 : ℝ)) (c := (43375040719360365577/43390000000000000000 : ℝ)) (alpha := (164498740441/86780000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-546187659/2500000000 : ℝ)*X 0 0+(2701917669/5000000000 : ℝ)*X 0 1+(5255592239/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1336853587/2500000000 : ℝ)*X 1 0+(-2260117283/10000000000 : ℝ)*X 1 1+(5255592759/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5347414157/10000000000 : ℝ)*X 2 0+(5255592747/10000000000 : ℝ)*X 2 1+(-2260117551/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4369659941/10000000000 : ℝ)*X 0 0+(4225783767/10000000000 : ℝ)*X 0 1+(4518454821/10000000000 : ℝ)*X 0 2+(4369659941/10000000000 : ℝ)*X 1 0+(4225783767/10000000000 : ℝ)*X 1 1+(4518454821/10000000000 : ℝ)*X 1 2+(4369659941/10000000000 : ℝ)*X 2 0+(4225783767/10000000000 : ℝ)*X 2 1+(4518454821/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-546189491/2500000000 : ℝ)*X 0 0+(1051204139/2000000000 : ℝ)*X 0 1+(5403405313/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5309968511/10000000000 : ℝ)*X 1 0+(-1056152403/5000000000 : ℝ)*X 1 1+(5403405457/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5309968629/10000000000 : ℝ)*X 2 0+(5403405313/10000000000 : ℝ)*X 2 1+(-2112304843/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4369674733/10000000000 : ℝ)*X 0 0+(225880453/500000000 : ℝ)*X 0 1+(528329161/1250000000 : ℝ)*X 0 2+(4369674733/10000000000 : ℝ)*X 1 0+(225880453/500000000 : ℝ)*X 1 1+(528329161/1250000000 : ℝ)*X 1 2+(4369674733/10000000000 : ℝ)*X 2 0+(225880453/500000000 : ℝ)*X 2 1+(528329161/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (4445322200786221129327760973/1084750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1854763303/100000000000000 : ℝ)*(base19) + (1401061127/100000000000000 : ℝ)*(base23) + (7339389/50000000000000 : ℝ)*(upper2) + (143807179/25000000000000 : ℝ)*(upper3) + (128447591/100000000000000 : ℝ)*(upper4) + (5081323301076617/100000000000000 : ℝ)*(major0) + (5081323301076617/100000000000000 : ℝ)*(major1) + (5081323301076617/100000000000000 : ℝ)*(major2) + (6745744400984991/100000000000000 : ℝ)*(sp0) + (3372893447317997/50000000000000 : ℝ)*(sp1) + (674578734833817/10000000000000 : ℝ)*(sp2) + (1708413208072413/50000000000000 : ℝ)*(sp3) + (22174207153/50000000000000 : ℝ)*(sp4) + (7825002147/25000000000000 : ℝ)*(sp7) + (683371543230683/20000000000000 : ℝ)*(f.failure) + (6745788749399297/100000000000000 : ℝ)*(f.sum) + (12100046909707/4339000000000000000000000000 : ℝ)*base65 + (61501658155304913009/4339000000000000000000000000000000 : ℝ)*base67 + (24956625244808086991/4339000000000000000000000000000000 : ℝ)*base70 + (80675079841156913009/4339000000000000000000000000000000 : ℝ)*base71 + (11880157193817/4339000000000000000000000000 : ℝ)*base73 + (21963260515550913009/4339000000000000000000000000000000 : ℝ)*base75 + (28048950895414913009/4339000000000000000000000000000000 : ℝ)*base77 + (63186151842586913009/4339000000000000000000000000000000 : ℝ)*base79 + (21422532568883/4339000000000000000000000000 : ℝ)*base82 + (2936293/1000000000000000000000 : ℝ)*base89 + (2936293/1000000000000000000000 : ℝ)*base91 + (2936293/1000000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (3341174515480503756386287947/542375000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (580943963/50000000000000 : ℝ)*(base19) + (51518783/4000000000000 : ℝ)*(base23) + (8790253/50000000000000 : ℝ)*(upper2) + (34400731/50000000000000 : ℝ)*(upper3) + (76359173/25000000000000 : ℝ)*(upper5) + (2555421908821937/50000000000000 : ℝ)*(major0) + (2555421908821937/50000000000000 : ℝ)*(major1) + (2555421908821937/50000000000000 : ℝ)*(major2) + (38087053031/100000000000000 : ℝ)*(sp1) + (5978063519/20000000000000 : ℝ)*(sp2) + (848122387046989/12500000000000 : ℝ)*(sp4) + (1696234961858739/25000000000000 : ℝ)*(sp5) + (6784947918088741/100000000000000 : ℝ)*(sp6) + (343670833356961/10000000000000 : ℝ)*(sp7) + (343670833356961/10000000000000 : ℝ)*(f.failure) + (848122387046989/12500000000000 : ℝ)*(f.sum) + (5936649141421/1084750000000000000000000000 : ℝ)*base66 + (22558318233254237351/2169500000000000000000000000000000 : ℝ)*base68 + (34896335667226237351/2169500000000000000000000000000000 : ℝ)*base70 + (23027923851237237351/2169500000000000000000000000000000 : ℝ)*base72 + (3224953611757/867800000000000000000000000 : ℝ)*base73 + (52533366112793737351/2169500000000000000000000000000000 : ℝ)*base76 + (444164745637237351/2169500000000000000000000000000000 : ℝ)*base78 + (6161814438664762649/2169500000000000000000000000000000 : ℝ)*base79 + (16029179921437/2169500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base88 + (4636831/500000000000000000000 : ℝ)*base89 + (4636831/500000000000000000000 : ℝ)*base91 + (4636831/500000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1103_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74356671/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2971/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2629/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11099/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7119/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1103_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1103_s5_0 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-218548177/1000000000 : ℝ)*x 0 + (2697979597/5000000000 : ℝ)*x 1 + (1315747141/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (218548177/1000000000 : ℝ)^1037 ≤ (13275801040671/100000000000000 : ℝ)^781 := by
    have hnat : (218548177 : ℕ)^1037*100000000000000^781 ≤ 13275801040671^781*1000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      218548177 1000000000 13275801040671 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2697979597/5000000000 : ℝ)^1037 ≤ (22040163650869/50000000000000 : ℝ)^781 := by
    have hnat : (2697979597 : ℕ)^1037*50000000000000^781 ≤ 22040163650869^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2697979597 5000000000 22040163650869 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1315747141/2500000000 : ℝ)^1037 ≤ (42643871650557/100000000000000 : ℝ)^781 := by
    have hnat : (1315747141 : ℕ)^1037*100000000000000^781 ≤ 42643871650557^781*2500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1315747141 2500000000 42643871650557 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-218548177/1000000000 : ℝ), (2697979597/5000000000 : ℝ), (1315747141/2500000000 : ℝ)] ![(13275801040671/100000000000000 : ℝ), (22040163650869/50000000000000 : ℝ), (42643871650557/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-218548177/1000000000 : ℝ)|^1037 ≤ (13275801040671/100000000000000 : ℝ)^781
        have hw : |(-218548177/1000000000 : ℝ)|=(218548177/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2697979597/5000000000 : ℝ)|^1037 ≤ (22040163650869/50000000000000 : ℝ)^781
        have hw : |(2697979597/5000000000 : ℝ)|=(2697979597/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1315747141/2500000000 : ℝ)|^1037 ≤ (42643871650557/100000000000000 : ℝ)^781
        have hw : |(1315747141/2500000000 : ℝ)|=(1315747141/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s5_1 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (2672722807/5000000000 : ℝ)*x 0 + (-1126484881/5000000000 : ℝ)*x 1 + (526298839/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2672722807/5000000000 : ℝ)^1037 ≤ (43533256182341/100000000000000 : ℝ)^781 := by
    have hnat : (2672722807 : ℕ)^1037*100000000000000^781 ≤ 43533256182341^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2672722807 5000000000 43533256182341 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1126484881/5000000000 : ℝ)^1037 ≤ (1382287402231/10000000000000 : ℝ)^781 := by
    have hnat : (1126484881 : ℕ)^1037*10000000000000^781 ≤ 1382287402231^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1126484881 5000000000 1382287402231 10000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (526298839/1000000000 : ℝ)^1037 ≤ (42643869778577/100000000000000 : ℝ)^781 := by
    have hnat : (526298839 : ℕ)^1037*100000000000000^781 ≤ 42643869778577^781*1000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      526298839 1000000000 42643869778577 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2672722807/5000000000 : ℝ), (-1126484881/5000000000 : ℝ), (526298839/1000000000 : ℝ)] ![(43533256182341/100000000000000 : ℝ), (1382287402231/10000000000000 : ℝ), (42643869778577/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2672722807/5000000000 : ℝ)|^1037 ≤ (43533256182341/100000000000000 : ℝ)^781
        have hw : |(2672722807/5000000000 : ℝ)|=(2672722807/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1126484881/5000000000 : ℝ)|^1037 ≤ (1382287402231/10000000000000 : ℝ)^781
        have hw : |(-1126484881/5000000000 : ℝ)|=(1126484881/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(526298839/1000000000 : ℝ)|^1037 ≤ (42643869778577/100000000000000 : ℝ)^781
        have hw : |(526298839/1000000000 : ℝ)|=(526298839/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s5_2 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (267272257/500000000 : ℝ)*x 0 + (263149421/500000000 : ℝ)*x 1 + (-140810647/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (267272257/500000000 : ℝ)^1037 ≤ (21766625528379/50000000000000 : ℝ)^781 := by
    have hnat : (267272257 : ℕ)^1037*50000000000000^781 ≤ 21766625528379^781*500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      267272257 500000000 21766625528379 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (263149421/500000000 : ℝ)^1037 ≤ (42643870101333/100000000000000 : ℝ)^781 := by
    have hnat : (263149421 : ℕ)^1037*100000000000000^781 ≤ 42643870101333^781*500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      263149421 500000000 42643870101333 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (140810647/625000000 : ℝ)^1037 ≤ (13822878828741/100000000000000 : ℝ)^781 := by
    have hnat : (140810647 : ℕ)^1037*100000000000000^781 ≤ 13822878828741^781*625000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      140810647 625000000 13822878828741 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(267272257/500000000 : ℝ), (263149421/500000000 : ℝ), (-140810647/625000000 : ℝ)] ![(21766625528379/50000000000000 : ℝ), (42643870101333/100000000000000 : ℝ), (13822878828741/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(267272257/500000000 : ℝ)|^1037 ≤ (21766625528379/50000000000000 : ℝ)^781
        have hw : |(267272257/500000000 : ℝ)|=(267272257/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(263149421/500000000 : ℝ)|^1037 ≤ (42643870101333/100000000000000 : ℝ)^781
        have hw : |(263149421/500000000 : ℝ)|=(263149421/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-140810647/625000000 : ℝ)|^1037 ≤ (13822878828741/100000000000000 : ℝ)^781
        have hw : |(-140810647/625000000 : ℝ)|=(140810647/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s5_3 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (4370084539/10000000000 : ℝ)*x 0 + (4240803633/10000000000 : ℝ)*x 1 + (225166211/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4370084539/10000000000 : ℝ)^1037 ≤ (33315615352943/100000000000000 : ℝ)^781 := by
    have hnat : (4370084539 : ℕ)^1037*100000000000000^781 ≤ 33315615352943^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4370084539 10000000000 33315615352943 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4240803633/10000000000 : ℝ)^1037 ≤ (32013363065441/100000000000000 : ℝ)^781 := by
    have hnat : (4240803633 : ℕ)^1037*100000000000000^781 ≤ 32013363065441^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4240803633 10000000000 32013363065441 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (225166211/500000000 : ℝ)^1037 ≤ (34671021567273/100000000000000 : ℝ)^781 := by
    have hnat : (225166211 : ℕ)^1037*100000000000000^781 ≤ 34671021567273^781*500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      225166211 500000000 34671021567273 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4370084539/10000000000 : ℝ), (4240803633/10000000000 : ℝ), (225166211/500000000 : ℝ)] ![(33315615352943/100000000000000 : ℝ), (32013363065441/100000000000000 : ℝ), (34671021567273/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4370084539/10000000000 : ℝ)|^1037 ≤ (33315615352943/100000000000000 : ℝ)^781
        have hw : |(4370084539/10000000000 : ℝ)|=(4370084539/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4240803633/10000000000 : ℝ)|^1037 ≤ (32013363065441/100000000000000 : ℝ)^781
        have hw : |(4240803633/10000000000 : ℝ)|=(4240803633/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(225166211/500000000 : ℝ)|^1037 ≤ (34671021567273/100000000000000 : ℝ)^781
        have hw : |(225166211/500000000 : ℝ)|=(225166211/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s5_4 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (-546371781/2500000000 : ℝ)*x 0 + (5263333369/10000000000 : ℝ)*x 1 + (5395613209/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (546371781/2500000000 : ℝ)^1037 ≤ (13275844224367/100000000000000 : ℝ)^781 := by
    have hnat : (546371781 : ℕ)^1037*100000000000000^781 ≤ 13275844224367^781*2500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      546371781 2500000000 13275844224367 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5263333369/10000000000 : ℝ)^1037 ≤ (8529516255337/20000000000000 : ℝ)^781 := by
    have hnat : (5263333369 : ℕ)^1037*20000000000000^781 ≤ 8529516255337^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5263333369 10000000000 8529516255337 20000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5395613209/10000000000 : ℝ)^1037 ≤ (5509571811461/12500000000000 : ℝ)^781 := by
    have hnat : (5395613209 : ℕ)^1037*12500000000000^781 ≤ 5509571811461^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5395613209 10000000000 5509571811461 12500000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-546371781/2500000000 : ℝ), (5263333369/10000000000 : ℝ), (5395613209/10000000000 : ℝ)] ![(13275844224367/100000000000000 : ℝ), (8529516255337/20000000000000 : ℝ), (5509571811461/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-546371781/2500000000 : ℝ)|^1037 ≤ (13275844224367/100000000000000 : ℝ)^781
        have hw : |(-546371781/2500000000 : ℝ)|=(546371781/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5263333369/10000000000 : ℝ)|^1037 ≤ (8529516255337/20000000000000 : ℝ)^781
        have hw : |(5263333369/10000000000 : ℝ)|=(5263333369/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5395613209/10000000000 : ℝ)|^1037 ≤ (5509571811461/12500000000000 : ℝ)^781
        have hw : |(5395613209/10000000000 : ℝ)|=(5395613209/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s5_5 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (1327964029/2500000000 : ℝ)*x 0 + (-2120345297/10000000000 : ℝ)*x 1 + (2697806571/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1327964029/2500000000 : ℝ)^1037 ≤ (43170411846719/100000000000000 : ℝ)^781 := by
    have hnat : (1327964029 : ℕ)^1037*100000000000000^781 ≤ 43170411846719^781*2500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1327964029 2500000000 43170411846719 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2120345297/10000000000 : ℝ)^1037 ≤ (510120574897/4000000000000 : ℝ)^781 := by
    have hnat : (2120345297 : ℕ)^1037*4000000000000^781 ≤ 510120574897^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2120345297 10000000000 510120574897 4000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2697806571/5000000000 : ℝ)^1037 ≤ (11019143441241/25000000000000 : ℝ)^781 := by
    have hnat : (2697806571 : ℕ)^1037*25000000000000^781 ≤ 11019143441241^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2697806571 5000000000 11019143441241 25000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1327964029/2500000000 : ℝ), (-2120345297/10000000000 : ℝ), (2697806571/5000000000 : ℝ)] ![(43170411846719/100000000000000 : ℝ), (510120574897/4000000000000 : ℝ), (11019143441241/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1327964029/2500000000 : ℝ)|^1037 ≤ (43170411846719/100000000000000 : ℝ)^781
        have hw : |(1327964029/2500000000 : ℝ)|=(1327964029/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2120345297/10000000000 : ℝ)|^1037 ≤ (510120574897/4000000000000 : ℝ)^781
        have hw : |(-2120345297/10000000000 : ℝ)|=(2120345297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2697806571/5000000000 : ℝ)|^1037 ≤ (11019143441241/25000000000000 : ℝ)^781
        have hw : |(2697806571/5000000000 : ℝ)|=(2697806571/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s5_6 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (1327963997/2500000000 : ℝ)*x 0 + (5395613349/10000000000 : ℝ)*x 1 + (-2120345189/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1327963997/2500000000 : ℝ)^1037 ≤ (43170410465453/100000000000000 : ℝ)^781 := by
    have hnat : (1327963997 : ℕ)^1037*100000000000000^781 ≤ 43170410465453^781*2500000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1327963997 2500000000 43170410465453 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5395613349/10000000000 : ℝ)^1037 ≤ (5509572001277/12500000000000 : ℝ)^781 := by
    have hnat : (5395613349 : ℕ)^1037*12500000000000^781 ≤ 5509572001277^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5395613349 10000000000 5509572001277 12500000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2120345189/10000000000 : ℝ)^1037 ≤ (1594126688741/12500000000000 : ℝ)^781 := by
    have hnat : (2120345189 : ℕ)^1037*12500000000000^781 ≤ 1594126688741^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2120345189 10000000000 1594126688741 12500000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1327963997/2500000000 : ℝ), (5395613349/10000000000 : ℝ), (-2120345189/10000000000 : ℝ)] ![(43170410465453/100000000000000 : ℝ), (5509572001277/12500000000000 : ℝ), (1594126688741/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1327963997/2500000000 : ℝ)|^1037 ≤ (43170410465453/100000000000000 : ℝ)^781
        have hw : |(1327963997/2500000000 : ℝ)|=(1327963997/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5395613349/10000000000 : ℝ)|^1037 ≤ (5509572001277/12500000000000 : ℝ)^781
        have hw : |(5395613349/10000000000 : ℝ)|=(5395613349/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2120345189/10000000000 : ℝ)|^1037 ≤ (1594126688741/12500000000000 : ℝ)^781
        have hw : |(-2120345189/10000000000 : ℝ)|=(2120345189/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1103_s5_7 (p : ℝ) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ)) (x : Fin 3 → ℝ) :
    (4370094899/10000000000 : ℝ)*x 0 + (2251321787/5000000000 : ℝ)*x 1 + (2120743657/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4370094899/10000000000 : ℝ)^1037 ≤ (16657860110793/50000000000000 : ℝ)^781 := by
    have hnat : (4370094899 : ℕ)^1037*50000000000000^781 ≤ 16657860110793^781*10000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4370094899 10000000000 16657860110793 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2251321787/5000000000 : ℝ)^1037 ≤ (34664063771399/100000000000000 : ℝ)^781 := by
    have hnat : (2251321787 : ℕ)^1037*100000000000000^781 ≤ 34664063771399^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2251321787 5000000000 34664063771399 100000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2120743657/5000000000 : ℝ)^1037 ≤ (16010107994159/50000000000000 : ℝ)^781 := by
    have hnat : (2120743657 : ℕ)^1037*50000000000000^781 ≤ 16010107994159^781*5000000000^1037 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2120743657 5000000000 16010107994159 50000000000000 1037 781 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (1037/256 : ℝ)) 1037 781 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4370094899/10000000000 : ℝ), (2251321787/5000000000 : ℝ), (2120743657/5000000000 : ℝ)] ![(16657860110793/50000000000000 : ℝ), (34664063771399/100000000000000 : ℝ), (16010107994159/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4370094899/10000000000 : ℝ)|^1037 ≤ (16657860110793/50000000000000 : ℝ)^781
        have hw : |(4370094899/10000000000 : ℝ)|=(4370094899/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2251321787/5000000000 : ℝ)|^1037 ≤ (34664063771399/100000000000000 : ℝ)^781
        have hw : |(2251321787/5000000000 : ℝ)|=(2251321787/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2120743657/5000000000 : ℝ)|^1037 ≤ (16010107994159/50000000000000 : ℝ)^781
        have hw : |(2120743657/5000000000 : ℝ)|=(2120743657/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1103_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74356671/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7119/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11099/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (11257/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14073/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (7119/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11099/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (7119/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11099/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (7119/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11099/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (7119/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11099/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (7119/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11099/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (7119/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11099/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hlower 2 1 (by decide)
  have fm0 := f.main 0
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm0
  have fx01 := abs_le.mp (f.maximal 0 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx01
  have fx02 := abs_le.mp (f.maximal 0 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx02
  have fm1 := f.main 1
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm1
  have fx10 := abs_le.mp (f.maximal 1 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx10
  have fx12 := abs_le.mp (f.maximal 1 2)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx12
  have fm2 := f.main 2
  simp only [pair0,pair1,pair2,Pi.add_apply] at fm2
  have fx20 := abs_le.mp (f.maximal 2 0)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx20
  have fx21 := abs_le.mp (f.maximal 2 1)
  simp only [pair0,pair1,pair2,Pi.add_apply] at fx21
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base65 : ((1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).2]
  have base66 : ((-1 : ℝ)*X 0 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 0).1]
  have base67 : ((1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).2]
  have base68 : ((-1 : ℝ)*X 0 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 1).1]
  have base69 : ((1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).2]
  have base70 : ((-1 : ℝ)*X 0 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 0 2).1]
  have base71 : ((1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).2]
  have base72 : ((-1 : ℝ)*X 1 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 0).1]
  have base73 : ((1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).2]
  have base74 : ((-1 : ℝ)*X 1 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 1).1]
  have base75 : ((1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).2]
  have base76 : ((-1 : ℝ)*X 1 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 1 2).1]
  have base77 : ((1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).2]
  have base78 : ((-1 : ℝ)*X 2 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 0).1]
  have base79 : ((1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).2]
  have base80 : ((-1 : ℝ)*X 2 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 1).1]
  have base81 : ((1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).2]
  have base82 : ((-1 : ℝ)*X 2 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.1 2 2).1]
  have base83 : ((1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).2]
  have base84 : ((-1 : ℝ)*N 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 0).1]
  have base85 : ((1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).2]
  have base86 : ((-1 : ℝ)*N 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 1).1]
  have base87 : ((1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).2]
  have base88 : ((-1 : ℝ)*N 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.1 2).1]
  have base89 : ((1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).2]
  have base90 : ((-1 : ℝ)*P 0) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 0).1]
  have base91 : ((1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).2]
  have base92 : ((-1 : ℝ)*P 1) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 1).1]
  have base93 : ((1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).2]
  have base94 : ((-1 : ℝ)*P 2) ≤ (3 : ℝ) := by
    linarith only [(bounds.2.2.1 2).1]
  have base95 : ((1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.2]
  have base96 : ((-1 : ℝ)*T) ≤ (3 : ℝ) := by
    linarith only [bounds.2.2.2.1]
  have hpowlo : (11099/100000 : ℝ) ^ (8295/2048 : ℝ) ≤ (13586884894360273/100000000000000000000 : ℝ) := by
    have hpowers : (11099/100000 : ℝ)^8295 ≤ (13586884894360273/100000000000000000000 : ℝ)^2048 := by
      have hnat : (11099 : ℕ)^8295*100000000000000000000^2048 ≤ 13586884894360273^2048*100000^8295 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11099 100000 13586884894360273 100000000000000000000 8295 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11099/100000 : ℝ)) (X := (13586884894360273/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (7119/50000 : ℝ) ^ (8295/2048 : ℝ) ≤ (18629036566795233/50000000000000000000 : ℝ) := by
    have hpowers : (7119/50000 : ℝ)^8295 ≤ (18629036566795233/50000000000000000000 : ℝ)^2048 := by
      have hnat : (7119 : ℕ)^8295*50000000000000000000^2048 ≤ 18629036566795233^2048*50000^8295 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        7119 50000 18629036566795233 50000000000000000000 8295 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (7119/50000 : ℝ)) (X := (18629036566795233/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (50013586884894360273/50000000000000000000 : ℝ) ≤ (1000067084010779/1000000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (50013586884894360273/50000000000000000000 : ℝ)^2048 ≤ (1000067084010779/1000000000000000 : ℝ)^8295 := by
      have hnat : (50013586884894360273 : ℕ)^2048*1000000000000000^8295 ≤ 1000067084010779^8295*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50013586884894360273 50000000000000000000 1000067084010779 1000000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000067084010779/1000000000000000 : ℝ)) (X := (50013586884894360273/50000000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (100050844958027950739/100000000000000000000 : ℝ) ≤ (5000627549990197/5000000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (100050844958027950739/100000000000000000000 : ℝ)^2048 ≤ (5000627549990197/5000000000000000 : ℝ)^8295 := by
      have hnat : (100050844958027950739 : ℕ)^2048*5000000000000000^8295 ≤ 5000627549990197^8295*100000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100050844958027950739 100000000000000000000 5000627549990197 5000000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000627549990197/5000000000000000 : ℝ)) (X := (100050844958027950739/100000000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (25018629036566795233/25000000000000000000 : ℝ) ≤ (5000919679926499/5000000000000000 : ℝ) ^ (8295/2048 : ℝ) := by
    have hpowers : (25018629036566795233/25000000000000000000 : ℝ)^2048 ≤ (5000919679926499/5000000000000000 : ℝ)^8295 := by
      have hnat : (25018629036566795233 : ℕ)^2048*5000000000000000^8295 ≤ 5000919679926499^8295*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25018629036566795233 25000000000000000000 5000919679926499 5000000000000000 2048 8295 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000919679926499/5000000000000000 : ℝ)) (X := (25018629036566795233/25000000000000000000 : ℝ)) (by norm_num) 8295 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(13586884894360273/100000000000000000000 : ℝ) ≤ ((15689568183223144609/15695000000000000000 : ℝ)+2*(146064968151/78475000000000 : ℝ)*(11099/100000 : ℝ))^(8295/2048 : ℝ) := by
    rw [show (15689568183223144609/15695000000000000000 : ℝ)+2*(146064968151/78475000000000 : ℝ)*(11099/100000 : ℝ)=(1000067084010779/1000000000000000 : ℝ) by norm_num, show 1+2*(13586884894360273/100000000000000000000 : ℝ)=(50013586884894360273/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(18629036566795233/50000000000000000000 : ℝ)+(13586884894360273/100000000000000000000 : ℝ) ≤ ((15689568183223144609/15695000000000000000 : ℝ)+(146064968151/78475000000000 : ℝ)*((7119/50000 : ℝ)+(11099/100000 : ℝ)))^(8295/2048 : ℝ) := by
    rw [show (15689568183223144609/15695000000000000000 : ℝ)+(146064968151/78475000000000 : ℝ)*((7119/50000 : ℝ)+(11099/100000 : ℝ))=(5000627549990197/5000000000000000 : ℝ) by norm_num, show 1+(18629036566795233/50000000000000000000 : ℝ)+(13586884894360273/100000000000000000000 : ℝ)=(100050844958027950739/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(18629036566795233/50000000000000000000 : ℝ) ≤ ((15689568183223144609/15695000000000000000 : ℝ)+2*(146064968151/78475000000000 : ℝ)*(7119/50000 : ℝ))^(8295/2048 : ℝ) := by
    rw [show (15689568183223144609/15695000000000000000 : ℝ)+2*(146064968151/78475000000000 : ℝ)*(7119/50000 : ℝ)=(5000919679926499/5000000000000000 : ℝ) by norm_num, show 1+2*(18629036566795233/50000000000000000000 : ℝ)=(25018629036566795233/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (15689568183223144609/15695000000000000000 : ℝ)*(X 1 0+X 2 0)+(146064968151/78475000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (11099/100000 : ℝ)) (hi := (7119/50000 : ℝ)) (c := (15689568183223144609/15695000000000000000 : ℝ)) (alpha := (146064968151/78475000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (15689568183223144609/15695000000000000000 : ℝ)*(X 0 1+X 2 1)+(146064968151/78475000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (11099/100000 : ℝ)) (hi := (7119/50000 : ℝ)) (c := (15689568183223144609/15695000000000000000 : ℝ)) (alpha := (146064968151/78475000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (15689568183223144609/15695000000000000000 : ℝ)*(X 0 2+X 1 2)+(146064968151/78475000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8295/2048 : ℝ)) (lo := (11099/100000 : ℝ)) (hi := (7119/50000 : ℝ)) (c := (15689568183223144609/15695000000000000000 : ℝ)) (alpha := (146064968151/78475000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-218548177/1000000000 : ℝ)*X 0 0+(2697979597/5000000000 : ℝ)*X 0 1+(1315747141/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2672722807/5000000000 : ℝ)*X 1 0+(-1126484881/5000000000 : ℝ)*X 1 1+(526298839/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((267272257/500000000 : ℝ)*X 2 0+(263149421/500000000 : ℝ)*X 2 1+(-140810647/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4370084539/10000000000 : ℝ)*X 0 0+(4240803633/10000000000 : ℝ)*X 0 1+(225166211/500000000 : ℝ)*X 0 2+(4370084539/10000000000 : ℝ)*X 1 0+(4240803633/10000000000 : ℝ)*X 1 1+(225166211/500000000 : ℝ)*X 1 2+(4370084539/10000000000 : ℝ)*X 2 0+(4240803633/10000000000 : ℝ)*X 2 1+(225166211/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-546371781/2500000000 : ℝ)*X 0 0+(5263333369/10000000000 : ℝ)*X 0 1+(5395613209/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1327964029/2500000000 : ℝ)*X 1 0+(-2120345297/10000000000 : ℝ)*X 1 1+(2697806571/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1327963997/2500000000 : ℝ)*X 2 0+(5395613349/10000000000 : ℝ)*X 2 1+(-2120345189/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4370094899/10000000000 : ℝ)*X 0 0+(2251321787/5000000000 : ℝ)*X 0 1+(2120743657/5000000000 : ℝ)*X 0 2+(4370094899/10000000000 : ℝ)*X 1 0+(2251321787/5000000000 : ℝ)*X 1 1+(2120743657/5000000000 : ℝ)*X 1 2+(4370094899/10000000000 : ℝ)*X 2 0+(2251321787/5000000000 : ℝ)*X 2 1+(2120743657/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1103_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (1483819640608531122336898023/392375000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (518076033/100000000000000 : ℝ)*(base19) + (55107229/50000000000000 : ℝ)*(base23) + (664153/5000000000000 : ℝ)*(upper3) + (57417293/25000000000000 : ℝ)*(lower4) + (2832436146598451/50000000000000 : ℝ)*(major0) + (2832436146598451/50000000000000 : ℝ)*(major1) + (2832436146598451/50000000000000 : ℝ)*(major2) + (3760240280901097/50000000000000 : ℝ)*(sp0) + (940060959979743/12500000000000 : ℝ)*(sp1) + (7520460930650427/100000000000000 : ℝ)*(sp2) + (119038866225027/3125000000000 : ℝ)*(sp3) + (7636111783/100000000000000 : ℝ)*(sp4) + (27157049093/100000000000000 : ℝ)*(sp6) + (31358061/250000000000 : ℝ)*(sp7) + (761851252485053/20000000000000 : ℝ)*(f.failure) + (7520488197913977/100000000000000 : ℝ)*(f.sum) + (17523035724391/1961875000000000000000000000 : ℝ)*base65 + (7058981884742350659/784750000000000000000000000000000 : ℝ)*base67 + (15392998894279350659/784750000000000000000000000000000 : ℝ)*base69 + (1677047230656600659/784750000000000000000000000000000 : ℝ)*base71 + (8173321444991/1961875000000000000000000000 : ℝ)*base73 + (2143039592091399341/784750000000000000000000000000000 : ℝ)*base76 + (10213152761988600659/784750000000000000000000000000000 : ℝ)*base77 + (4874349779139149341/784750000000000000000000000000000 : ℝ)*base80 + (154076056247503/15695000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (1661437/1000000000000000000000 : ℝ)*base90 + (1661437/1000000000000000000000 : ℝ)*base92 + (1661437/1000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (891906596344281569415060039/98093750000000000000000000000000 : ℝ) := by norm_num
    linear_combination (218979691/50000000000000 : ℝ)*(base19) + (362462621/50000000000000 : ℝ)*(base23) + (9445167/5000000000000 : ℝ)*(lower4) + (14846137/20000000000000 : ℝ)*(lower5) + (711803157183507/12500000000000 : ℝ)*(major0) + (711803157183507/12500000000000 : ℝ)*(major1) + (711803157183507/12500000000000 : ℝ)*(major2) + (11385756101/100000000000000 : ℝ)*(sp1) + (29336079879/100000000000000 : ℝ)*(sp2) + (272946641/12500000000000 : ℝ)*(sp3) + (7559721513055467/100000000000000 : ℝ)*(sp4) + (1511941937867997/20000000000000 : ℝ)*(sp5) + (3779845726025173/50000000000000 : ℝ)*(sp6) + (239320407201741/6250000000000 : ℝ)*(sp7) + (478641087350123/12500000000000 : ℝ)*(f.failure) + (7559721513055467/100000000000000 : ℝ)*(f.sum) + (21390892220909/3923750000000000000000000000 : ℝ)*base66 + (345063872680898737/196187500000000000000000000000000 : ℝ)*base68 + (116033183617398737/196187500000000000000000000000000 : ℝ)*base70 + (1433907267652211237/196187500000000000000000000000000 : ℝ)*base72 + (39550305615571/15695000000000000000000000000 : ℝ)*base74 + (1609390197137586237/196187500000000000000000000000000 : ℝ)*base76 + (598571565464913763/196187500000000000000000000000000 : ℝ)*base77 + (1016341691886038763/196187500000000000000000000000000 : ℝ)*base79 + (51717564080433/7847500000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base85 + (7720533/625000000000000000000 : ℝ)*base89 + (7720533/625000000000000000000 : ℝ)*base91 + (7720533/625000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1103_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74356671/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7119/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11099/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11257/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14073/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1103_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1103_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74356671/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8311/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (889/10000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11257/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14073/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1103_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1103_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1103_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (8295/2048 : ℝ) ≤ p) (hpb : p ≤ (1037/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74356671/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8311/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (889/10000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11257/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14073/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1103_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
