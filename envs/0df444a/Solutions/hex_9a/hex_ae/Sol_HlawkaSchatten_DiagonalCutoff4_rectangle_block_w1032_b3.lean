-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1032_b3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T13:41:05.739528+00:00
-- url     : https://prove2.me/submissions/81e6badd-2549-4851-841b-53ba7f23068d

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
theorem support_rectangle_w1032_box_0 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-13062309/62500000 : ℝ)*x 0 + (1344455959/2500000000 : ℝ)*x 1 + (1075564811/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (13062309/62500000 : ℝ)^8225 ≤ (12437428841827/100000000000000 : ℝ)^6177 := by
    have hnat : (13062309 : ℕ)^8225*100000000000000^6177 ≤ 12437428841827^6177*62500000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      13062309 62500000 12437428841827 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1344455959/2500000000 : ℝ)^8225 ≤ (8756256876863/20000000000000 : ℝ)^6177 := by
    have hnat : (1344455959 : ℕ)^8225*20000000000000^6177 ≤ 8756256876863^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1344455959 2500000000 8756256876863 20000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1075564811/2000000000 : ℝ)^8225 ≤ (8756257351667/20000000000000 : ℝ)^6177 := by
    have hnat : (1075564811 : ℕ)^8225*20000000000000^6177 ≤ 8756257351667^6177*2000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1075564811 2000000000 8756257351667 20000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-13062309/62500000 : ℝ), (1344455959/2500000000 : ℝ), (1075564811/2000000000 : ℝ)] ![(12437428841827/100000000000000 : ℝ), (8756256876863/20000000000000 : ℝ), (8756257351667/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-13062309/62500000 : ℝ)|^8225 ≤ (12437428841827/100000000000000 : ℝ)^6177
        have hw : |(-13062309/62500000 : ℝ)|=(13062309/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1344455959/2500000000 : ℝ)|^8225 ≤ (8756256876863/20000000000000 : ℝ)^6177
        have hw : |(1344455959/2500000000 : ℝ)|=(1344455959/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1075564811/2000000000 : ℝ)|^8225 ≤ (8756257351667/20000000000000 : ℝ)^6177
        have hw : |(1075564811/2000000000 : ℝ)|=(1075564811/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_1 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2647401451/5000000000 : ℝ)*x 0 + (-2202263821/10000000000 : ℝ)*x 1 + (1344455909/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2647401451/5000000000 : ℝ)^8225 ≤ (2680226621361/6250000000000 : ℝ)^6177 := by
    have hnat : (2647401451 : ℕ)^8225*6250000000000^6177 ≤ 2680226621361^6177*5000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2647401451 5000000000 2680226621361 6250000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2202263821/10000000000 : ℝ)^8225 ≤ (208360809679/1562500000000 : ℝ)^6177 := by
    have hnat : (2202263821 : ℕ)^8225*1562500000000^6177 ≤ 208360809679^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2202263821 10000000000 208360809679 1562500000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1344455909/2500000000 : ℝ)^8225 ≤ (2189064110813/5000000000000 : ℝ)^6177 := by
    have hnat : (1344455909 : ℕ)^8225*5000000000000^6177 ≤ 2189064110813^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1344455909 2500000000 2189064110813 5000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2647401451/5000000000 : ℝ), (-2202263821/10000000000 : ℝ), (1344455909/2500000000 : ℝ)] ![(2680226621361/6250000000000 : ℝ), (208360809679/1562500000000 : ℝ), (2189064110813/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2647401451/5000000000 : ℝ)|^8225 ≤ (2680226621361/6250000000000 : ℝ)^6177
        have hw : |(2647401451/5000000000 : ℝ)|=(2647401451/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2202263821/10000000000 : ℝ)|^8225 ≤ (208360809679/1562500000000 : ℝ)^6177
        have hw : |(-2202263821/10000000000 : ℝ)|=(2202263821/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1344455909/2500000000 : ℝ)|^8225 ≤ (2189064110813/5000000000000 : ℝ)^6177
        have hw : |(1344455909/2500000000 : ℝ)|=(1344455909/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_2 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2647401293/5000000000 : ℝ)*x 0 + (1075564829/2000000000 : ℝ)*x 1 + (-55056589/250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2647401293/5000000000 : ℝ)^8225 ≤ (21441811266937/50000000000000 : ℝ)^6177 := by
    have hnat : (2647401293 : ℕ)^8225*50000000000000^6177 ≤ 21441811266937^6177*5000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2647401293 5000000000 21441811266937 50000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1075564829/2000000000 : ℝ)^8225 ≤ (1094532193349/2500000000000 : ℝ)^6177 := by
    have hnat : (1075564829 : ℕ)^8225*2500000000000^6177 ≤ 1094532193349^6177*2000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1075564829 2000000000 1094532193349 2500000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (55056589/250000000 : ℝ)^8225 ≤ (1333508971507/10000000000000 : ℝ)^6177 := by
    have hnat : (55056589 : ℕ)^8225*10000000000000^6177 ≤ 1333508971507^6177*250000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      55056589 250000000 1333508971507 10000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2647401293/5000000000 : ℝ), (1075564829/2000000000 : ℝ), (-55056589/250000000 : ℝ)] ![(21441811266937/50000000000000 : ℝ), (1094532193349/2500000000000 : ℝ), (1333508971507/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2647401293/5000000000 : ℝ)|^8225 ≤ (21441811266937/50000000000000 : ℝ)^6177
        have hw : |(2647401293/5000000000 : ℝ)|=(2647401293/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1075564829/2000000000 : ℝ)|^8225 ≤ (1094532193349/2500000000000 : ℝ)^6177
        have hw : |(1075564829/2000000000 : ℝ)|=(1075564829/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-55056589/250000000 : ℝ)|^8225 ≤ (1333508971507/10000000000000 : ℝ)^6177
        have hw : |(-55056589/250000000 : ℝ)|=(55056589/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_3 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1122298131/2500000000 : ℝ)*x 0 + (2164100247/5000000000 : ℝ)*x 1 + (4328200659/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1122298131/2500000000 : ℝ)^8225 ≤ (8605651118841/25000000000000 : ℝ)^6177 := by
    have hnat : (1122298131 : ℕ)^8225*25000000000000^6177 ≤ 8605651118841^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1122298131 2500000000 8605651118841 25000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2164100247/5000000000 : ℝ)^8225 ≤ (6557739384517/20000000000000 : ℝ)^6177 := by
    have hnat : (2164100247 : ℕ)^8225*20000000000000^6177 ≤ 6557739384517^6177*5000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2164100247 5000000000 6557739384517 20000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4328200659/10000000000 : ℝ)^8225 ≤ (32788698586991/100000000000000 : ℝ)^6177 := by
    have hnat : (4328200659 : ℕ)^8225*100000000000000^6177 ≤ 32788698586991^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4328200659 10000000000 32788698586991 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1122298131/2500000000 : ℝ), (2164100247/5000000000 : ℝ), (4328200659/10000000000 : ℝ)] ![(8605651118841/25000000000000 : ℝ), (6557739384517/20000000000000 : ℝ), (32788698586991/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1122298131/2500000000 : ℝ)|^8225 ≤ (8605651118841/25000000000000 : ℝ)^6177
        have hw : |(1122298131/2500000000 : ℝ)|=(1122298131/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2164100247/5000000000 : ℝ)|^8225 ≤ (6557739384517/20000000000000 : ℝ)^6177
        have hw : |(2164100247/5000000000 : ℝ)|=(2164100247/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4328200659/10000000000 : ℝ)|^8225 ≤ (32788698586991/100000000000000 : ℝ)^6177
        have hw : |(4328200659/10000000000 : ℝ)|=(4328200659/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_4 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2352664649/10000000000 : ℝ)*x 0 + (329972767/625000000 : ℝ)*x 1 + (2639782429/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2352664649/10000000000 : ℝ)^8225 ≤ (14561266873807/100000000000000 : ℝ)^6177 := by
    have hnat : (2352664649 : ℕ)^8225*100000000000000^6177 ≤ 14561266873807^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2352664649 10000000000 14561266873807 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (329972767/625000000 : ℝ)^8225 ≤ (42719363398847/100000000000000 : ℝ)^6177 := by
    have hnat : (329972767 : ℕ)^8225*100000000000000^6177 ≤ 42719363398847^6177*625000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      329972767 625000000 42719363398847 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2639782429/5000000000 : ℝ)^8225 ≤ (2669960607033/6250000000000 : ℝ)^6177 := by
    have hnat : (2639782429 : ℕ)^8225*6250000000000^6177 ≤ 2669960607033^6177*5000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2639782429 5000000000 2669960607033 6250000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2352664649/10000000000 : ℝ), (329972767/625000000 : ℝ), (2639782429/5000000000 : ℝ)] ![(14561266873807/100000000000000 : ℝ), (42719363398847/100000000000000 : ℝ), (2669960607033/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2352664649/10000000000 : ℝ)|^8225 ≤ (14561266873807/100000000000000 : ℝ)^6177
        have hw : |(-2352664649/10000000000 : ℝ)|=(2352664649/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(329972767/625000000 : ℝ)|^8225 ≤ (42719363398847/100000000000000 : ℝ)^6177
        have hw : |(329972767/625000000 : ℝ)|=(329972767/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2639782429/5000000000 : ℝ)|^8225 ≤ (2669960607033/6250000000000 : ℝ)^6177
        have hw : |(2639782429/5000000000 : ℝ)|=(2639782429/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_5 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5364397313/10000000000 : ℝ)*x 0 + (-560142719/2500000000 : ℝ)*x 1 + (329972759/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5364397313/10000000000 : ℝ)^8225 ≤ (5454474684851/12500000000000 : ℝ)^6177 := by
    have hnat : (5364397313 : ℕ)^8225*12500000000000^6177 ≤ 5454474684851^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5364397313 10000000000 5454474684851 12500000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (560142719/2500000000 : ℝ)^8225 ≤ (3411210122641/25000000000000 : ℝ)^6177 := by
    have hnat : (560142719 : ℕ)^8225*25000000000000^6177 ≤ 3411210122641^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      560142719 2500000000 3411210122641 25000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (329972759/625000000 : ℝ)^8225 ≤ (170877448079/400000000000 : ℝ)^6177 := by
    have hnat : (329972759 : ℕ)^8225*400000000000^6177 ≤ 170877448079^6177*625000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      329972759 625000000 170877448079 400000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5364397313/10000000000 : ℝ), (-560142719/2500000000 : ℝ), (329972759/625000000 : ℝ)] ![(5454474684851/12500000000000 : ℝ), (3411210122641/25000000000000 : ℝ), (170877448079/400000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5364397313/10000000000 : ℝ)|^8225 ≤ (5454474684851/12500000000000 : ℝ)^6177
        have hw : |(5364397313/10000000000 : ℝ)|=(5364397313/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-560142719/2500000000 : ℝ)|^8225 ≤ (3411210122641/25000000000000 : ℝ)^6177
        have hw : |(-560142719/2500000000 : ℝ)|=(560142719/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(329972759/625000000 : ℝ)|^8225 ≤ (170877448079/400000000000 : ℝ)^6177
        have hw : |(329972759/625000000 : ℝ)|=(329972759/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_6 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5364396801/10000000000 : ℝ)*x 0 + (1055912981/2000000000 : ℝ)*x 1 + (-560142637/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5364396801/10000000000 : ℝ)^8225 ≤ (21817895966593/50000000000000 : ℝ)^6177 := by
    have hnat : (5364396801 : ℕ)^8225*50000000000000^6177 ≤ 21817895966593^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5364396801 10000000000 21817895966593 50000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1055912981/2000000000 : ℝ)^8225 ≤ (8543874043783/20000000000000 : ℝ)^6177 := by
    have hnat : (1055912981 : ℕ)^8225*20000000000000^6177 ≤ 8543874043783^6177*2000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1055912981 2000000000 8543874043783 20000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (560142637/2500000000 : ℝ)^8225 ≤ (13644837830807/100000000000000 : ℝ)^6177 := by
    have hnat : (560142637 : ℕ)^8225*100000000000000^6177 ≤ 13644837830807^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      560142637 2500000000 13644837830807 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5364396801/10000000000 : ℝ), (1055912981/2000000000 : ℝ), (-560142637/2500000000 : ℝ)] ![(21817895966593/50000000000000 : ℝ), (8543874043783/20000000000000 : ℝ), (13644837830807/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5364396801/10000000000 : ℝ)|^8225 ≤ (21817895966593/50000000000000 : ℝ)^6177
        have hw : |(5364396801/10000000000 : ℝ)|=(5364396801/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1055912981/2000000000 : ℝ)|^8225 ≤ (8543874043783/20000000000000 : ℝ)^6177
        have hw : |(1055912981/2000000000 : ℝ)|=(1055912981/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-560142637/2500000000 : ℝ)|^8225 ≤ (13644837830807/100000000000000 : ℝ)^6177
        have hw : |(-560142637/2500000000 : ℝ)|=(560142637/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_7 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4271305367/10000000000 : ℝ)*x 0 + (277320127/625000000 : ℝ)*x 1 + (277320173/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4271305367/10000000000 : ℝ)^8225 ≤ (805400821221/2500000000000 : ℝ)^6177 := by
    have hnat : (4271305367 : ℕ)^8225*2500000000000^6177 ≤ 805400821221^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4271305367 10000000000 805400821221 2500000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (277320127/625000000 : ℝ)^8225 ≤ (33891979824919/100000000000000 : ℝ)^6177 := by
    have hnat : (277320127 : ℕ)^8225*100000000000000^6177 ≤ 33891979824919^6177*625000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      277320127 625000000 33891979824919 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (277320173/625000000 : ℝ)^8225 ≤ (33891987310607/100000000000000 : ℝ)^6177 := by
    have hnat : (277320173 : ℕ)^8225*100000000000000^6177 ≤ 33891987310607^6177*625000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      277320173 625000000 33891987310607 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4271305367/10000000000 : ℝ), (277320127/625000000 : ℝ), (277320173/625000000 : ℝ)] ![(805400821221/2500000000000 : ℝ), (33891979824919/100000000000000 : ℝ), (33891987310607/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4271305367/10000000000 : ℝ)|^8225 ≤ (805400821221/2500000000000 : ℝ)^6177
        have hw : |(4271305367/10000000000 : ℝ)|=(4271305367/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(277320127/625000000 : ℝ)|^8225 ≤ (33891979824919/100000000000000 : ℝ)^6177
        have hw : |(277320127/625000000 : ℝ)|=(277320127/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(277320173/625000000 : ℝ)|^8225 ≤ (33891987310607/100000000000000 : ℝ)^6177
        have hw : |(277320173/625000000 : ℝ)|=(277320173/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_8 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-287233583/1250000000 : ℝ)*x 0 + (5212957437/10000000000 : ℝ)*x 1 + (1077483979/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (287233583/1250000000 : ℝ)^8225 ≤ (282228554349/2000000000000 : ℝ)^6177 := by
    have hnat : (287233583 : ℕ)^8225*2000000000000^6177 ≤ 282228554349^6177*1250000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      287233583 1250000000 282228554349 2000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5212957437/10000000000 : ℝ)^8225 ≤ (8400646644477/20000000000000 : ℝ)^6177 := by
    have hnat : (5212957437 : ℕ)^8225*20000000000000^6177 ≤ 8400646644477^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5212957437 10000000000 8400646644477 20000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1077483979/2000000000 : ℝ)^8225 ≤ (43885339045277/100000000000000 : ℝ)^6177 := by
    have hnat : (1077483979 : ℕ)^8225*100000000000000^6177 ≤ 43885339045277^6177*2000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1077483979 2000000000 43885339045277 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-287233583/1250000000 : ℝ), (5212957437/10000000000 : ℝ), (1077483979/2000000000 : ℝ)] ![(282228554349/2000000000000 : ℝ), (8400646644477/20000000000000 : ℝ), (43885339045277/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-287233583/1250000000 : ℝ)|^8225 ≤ (282228554349/2000000000000 : ℝ)^6177
        have hw : |(-287233583/1250000000 : ℝ)|=(287233583/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5212957437/10000000000 : ℝ)|^8225 ≤ (8400646644477/20000000000000 : ℝ)^6177
        have hw : |(5212957437/10000000000 : ℝ)|=(5212957437/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1077483979/2000000000 : ℝ)|^8225 ≤ (43885339045277/100000000000000 : ℝ)^6177
        have hw : |(1077483979/2000000000 : ℝ)|=(1077483979/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_9 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (132200053/250000000 : ℝ)*x 0 + (-2198451723/10000000000 : ℝ)*x 1 + (5387419699/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (132200053/250000000 : ℝ)^8225 ≤ (42810298530949/100000000000000 : ℝ)^6177 := by
    have hnat : (132200053 : ℕ)^8225*100000000000000^6177 ≤ 42810298530949^6177*250000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      132200053 250000000 42810298530949 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2198451723/10000000000 : ℝ)^8225 ≤ (665218226193/5000000000000 : ℝ)^6177 := by
    have hnat : (2198451723 : ℕ)^8225*5000000000000^6177 ≤ 665218226193^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2198451723 10000000000 665218226193 5000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5387419699/10000000000 : ℝ)^8225 ≤ (43885336919327/100000000000000 : ℝ)^6177 := by
    have hnat : (5387419699 : ℕ)^8225*100000000000000^6177 ≤ 43885336919327^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5387419699 10000000000 43885336919327 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(132200053/250000000 : ℝ), (-2198451723/10000000000 : ℝ), (5387419699/10000000000 : ℝ)] ![(42810298530949/100000000000000 : ℝ), (665218226193/5000000000000 : ℝ), (43885336919327/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(132200053/250000000 : ℝ)|^8225 ≤ (42810298530949/100000000000000 : ℝ)^6177
        have hw : |(132200053/250000000 : ℝ)|=(132200053/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2198451723/10000000000 : ℝ)|^8225 ≤ (665218226193/5000000000000 : ℝ)^6177
        have hw : |(-2198451723/10000000000 : ℝ)|=(2198451723/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5387419699/10000000000 : ℝ)|^8225 ≤ (43885336919327/100000000000000 : ℝ)^6177
        have hw : |(5387419699/10000000000 : ℝ)|=(5387419699/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_10 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5288002469/10000000000 : ℝ)*x 0 + (1346854963/2500000000 : ℝ)*x 1 + (-549612763/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5288002469/10000000000 : ℝ)^8225 ≤ (2675643893321/6250000000000 : ℝ)^6177 := by
    have hnat : (5288002469 : ℕ)^8225*6250000000000^6177 ≤ 2675643893321^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5288002469 10000000000 2675643893321 6250000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1346854963/2500000000 : ℝ)^8225 ≤ (43885338578869/100000000000000 : ℝ)^6177 := by
    have hnat : (1346854963 : ℕ)^8225*100000000000000^6177 ≤ 43885338578869^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1346854963 2500000000 43885338578869 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (549612763/2500000000 : ℝ)^8225 ≤ (332608977921/2500000000000 : ℝ)^6177 := by
    have hnat : (549612763 : ℕ)^8225*2500000000000^6177 ≤ 332608977921^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      549612763 2500000000 332608977921 2500000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5288002469/10000000000 : ℝ), (1346854963/2500000000 : ℝ), (-549612763/2500000000 : ℝ)] ![(2675643893321/6250000000000 : ℝ), (43885338578869/100000000000000 : ℝ), (332608977921/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5288002469/10000000000 : ℝ)|^8225 ≤ (2675643893321/6250000000000 : ℝ)^6177
        have hw : |(5288002469/10000000000 : ℝ)|=(5288002469/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1346854963/2500000000 : ℝ)|^8225 ≤ (43885338578869/100000000000000 : ℝ)^6177
        have hw : |(1346854963/2500000000 : ℝ)|=(1346854963/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-549612763/2500000000 : ℝ)|^8225 ≤ (332608977921/2500000000000 : ℝ)^6177
        have hw : |(-549612763/2500000000 : ℝ)|=(549612763/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_11 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4510197493/10000000000 : ℝ)*x 0 + (269847349/625000000 : ℝ)*x 1 + (1079389389/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4510197493/10000000000 : ℝ)^8225 ≤ (34637235368933/100000000000000 : ℝ)^6177 := by
    have hnat : (4510197493 : ℕ)^8225*100000000000000^6177 ≤ 34637235368933^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4510197493 10000000000 34637235368933 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (269847349/625000000 : ℝ)^8225 ≤ (16340691222761/50000000000000 : ℝ)^6177 := by
    have hnat : (269847349 : ℕ)^8225*50000000000000^6177 ≤ 16340691222761^6177*625000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      269847349 625000000 16340691222761 50000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1079389389/2500000000 : ℝ)^8225 ≤ (8170345540827/25000000000000 : ℝ)^6177 := by
    have hnat : (1079389389 : ℕ)^8225*25000000000000^6177 ≤ 8170345540827^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1079389389 2500000000 8170345540827 25000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4510197493/10000000000 : ℝ), (269847349/625000000 : ℝ), (1079389389/2500000000 : ℝ)] ![(34637235368933/100000000000000 : ℝ), (16340691222761/50000000000000 : ℝ), (8170345540827/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4510197493/10000000000 : ℝ)|^8225 ≤ (34637235368933/100000000000000 : ℝ)^6177
        have hw : |(4510197493/10000000000 : ℝ)|=(4510197493/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(269847349/625000000 : ℝ)|^8225 ≤ (16340691222761/50000000000000 : ℝ)^6177
        have hw : |(269847349/625000000 : ℝ)|=(269847349/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1079389389/2500000000 : ℝ)|^8225 ≤ (8170345540827/25000000000000 : ℝ)^6177
        have hw : |(1079389389/2500000000 : ℝ)|=(1079389389/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_12 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-1072578579/5000000000 : ℝ)*x 0 + (5443068279/10000000000 : ℝ)*x 1 + (5271582273/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1072578579/5000000000 : ℝ)^8225 ≤ (3219161012233/25000000000000 : ℝ)^6177 := by
    have hnat : (1072578579 : ℕ)^8225*25000000000000^6177 ≤ 3219161012233^6177*5000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1072578579 5000000000 3219161012233 25000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5443068279/10000000000 : ℝ)^8225 ≤ (22244985310859/50000000000000 : ℝ)^6177 := by
    have hnat : (5443068279 : ℕ)^8225*50000000000000^6177 ≤ 22244985310859^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5443068279 10000000000 22244985310859 50000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5271582273/10000000000 : ℝ)^8225 ≤ (42633385313997/100000000000000 : ℝ)^6177 := by
    have hnat : (5271582273 : ℕ)^8225*100000000000000^6177 ≤ 42633385313997^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5271582273 10000000000 42633385313997 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1072578579/5000000000 : ℝ), (5443068279/10000000000 : ℝ), (5271582273/10000000000 : ℝ)] ![(3219161012233/25000000000000 : ℝ), (22244985310859/50000000000000 : ℝ), (42633385313997/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1072578579/5000000000 : ℝ)|^8225 ≤ (3219161012233/25000000000000 : ℝ)^6177
        have hw : |(-1072578579/5000000000 : ℝ)|=(1072578579/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5443068279/10000000000 : ℝ)|^8225 ≤ (22244985310859/50000000000000 : ℝ)^6177
        have hw : |(5443068279/10000000000 : ℝ)|=(5443068279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5271582273/10000000000 : ℝ)|^8225 ≤ (42633385313997/100000000000000 : ℝ)^6177
        have hw : |(5271582273/10000000000 : ℝ)|=(5271582273/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_13 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5370048191/10000000000 : ℝ)*x 0 + (-560905821/2500000000 : ℝ)*x 1 + (1317895617/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5370048191/10000000000 : ℝ)^8225 ≤ (43697014477543/100000000000000 : ℝ)^6177 := by
    have hnat : (5370048191 : ℕ)^8225*100000000000000^6177 ≤ 43697014477543^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5370048191 10000000000 43697014477543 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (560905821/2500000000 : ℝ)^8225 ≤ (1708699762493/12500000000000 : ℝ)^6177 := by
    have hnat : (560905821 : ℕ)^8225*12500000000000^6177 ≤ 1708699762493^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      560905821 2500000000 1708699762493 12500000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1317895617/2500000000 : ℝ)^8225 ≤ (5329173426739/12500000000000 : ℝ)^6177 := by
    have hnat : (1317895617 : ℕ)^8225*12500000000000^6177 ≤ 5329173426739^6177*2500000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1317895617 2500000000 5329173426739 12500000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5370048191/10000000000 : ℝ), (-560905821/2500000000 : ℝ), (1317895617/2500000000 : ℝ)] ![(43697014477543/100000000000000 : ℝ), (1708699762493/12500000000000 : ℝ), (5329173426739/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5370048191/10000000000 : ℝ)|^8225 ≤ (43697014477543/100000000000000 : ℝ)^6177
        have hw : |(5370048191/10000000000 : ℝ)|=(5370048191/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-560905821/2500000000 : ℝ)|^8225 ≤ (1708699762493/12500000000000 : ℝ)^6177
        have hw : |(-560905821/2500000000 : ℝ)|=(560905821/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1317895617/2500000000 : ℝ)|^8225 ≤ (5329173426739/12500000000000 : ℝ)^6177
        have hw : |(1317895617/2500000000 : ℝ)|=(1317895617/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_14 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5370048359/10000000000 : ℝ)*x 0 + (5271582411/10000000000 : ℝ)*x 1 + (-448724627/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5370048359/10000000000 : ℝ)^8225 ≤ (8739403259567/20000000000000 : ℝ)^6177 := by
    have hnat : (5370048359 : ℕ)^8225*20000000000000^6177 ≤ 8739403259567^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5370048359 10000000000 8739403259567 20000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5271582411/10000000000 : ℝ)^8225 ≤ (42633386800091/100000000000000 : ℝ)^6177 := by
    have hnat : (5271582411 : ℕ)^8225*100000000000000^6177 ≤ 42633386800091^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5271582411 10000000000 42633386800091 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (448724627/2000000000 : ℝ)^8225 ≤ (2733919378231/20000000000000 : ℝ)^6177 := by
    have hnat : (448724627 : ℕ)^8225*20000000000000^6177 ≤ 2733919378231^6177*2000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      448724627 2000000000 2733919378231 20000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5370048359/10000000000 : ℝ), (5271582411/10000000000 : ℝ), (-448724627/2000000000 : ℝ)] ![(8739403259567/20000000000000 : ℝ), (42633386800091/100000000000000 : ℝ), (2733919378231/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5370048359/10000000000 : ℝ)|^8225 ≤ (8739403259567/20000000000000 : ℝ)^6177
        have hw : |(5370048359/10000000000 : ℝ)|=(5370048359/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5271582411/10000000000 : ℝ)|^8225 ≤ (42633386800091/100000000000000 : ℝ)^6177
        have hw : |(5271582411/10000000000 : ℝ)|=(5271582411/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-448724627/2000000000 : ℝ)|^8225 ≤ (2733919378231/20000000000000 : ℝ)^6177
        have hw : |(-448724627/2000000000 : ℝ)|=(448724627/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1032_box_15 (p : ℝ) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4253375247/10000000000 : ℝ)*x 0 + (177838633/400000000 : ℝ)*x 1 + (555745741/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4253375247/10000000000 : ℝ)^8225 ≤ (32036083480441/100000000000000 : ℝ)^6177 := by
    have hnat : (4253375247 : ℕ)^8225*100000000000000^6177 ≤ 32036083480441^6177*10000000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4253375247 10000000000 32036083480441 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (177838633/400000000 : ℝ)^8225 ≤ (33981957724363/100000000000000 : ℝ)^6177 := by
    have hnat : (177838633 : ℕ)^8225*100000000000000^6177 ≤ 33981957724363^6177*400000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      177838633 400000000 33981957724363 100000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (555745741/1250000000 : ℝ)^8225 ≤ (8495489693161/25000000000000 : ℝ)^6177 := by
    have hnat : (555745741 : ℕ)^8225*25000000000000^6177 ≤ 8495489693161^6177*1250000000^8225 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      555745741 1250000000 8495489693161 25000000000000 8225 6177 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8225/2048 : ℝ)) 8225 6177 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4253375247/10000000000 : ℝ), (177838633/400000000 : ℝ), (555745741/1250000000 : ℝ)] ![(32036083480441/100000000000000 : ℝ), (33981957724363/100000000000000 : ℝ), (8495489693161/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4253375247/10000000000 : ℝ)|^8225 ≤ (32036083480441/100000000000000 : ℝ)^6177
        have hw : |(4253375247/10000000000 : ℝ)|=(4253375247/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(177838633/400000000 : ℝ)|^8225 ≤ (33981957724363/100000000000000 : ℝ)^6177
        have hw : |(177838633/400000000 : ℝ)|=(177838633/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(555745741/1250000000 : ℝ)|^8225 ≤ (8495489693161/25000000000000 : ℝ)^6177
        have hw : |(555745741/1250000000 : ℝ)|=(555745741/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1032_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147332069/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13981/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2801/25000 : ℝ)*pair X i i ≤ pair X i h) :
    -(62223/100000 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(3701/6250 : ℝ) ∧ (9933/12500 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (41437/50000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (13981/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2801/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (13981/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2801/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (13981/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2801/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (13981/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2801/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (13981/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2801/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (13981/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2801/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2801/25000 : ℝ) ^ (257/64 : ℝ) ≤ (7613929647572913/50000000000000000000 : ℝ) := by
    have hpowers : (2801/25000 : ℝ)^257 ≤ (7613929647572913/50000000000000000000 : ℝ)^64 := by
      have hnat : (2801 : ℕ)^257*50000000000000000000^64 ≤ 7613929647572913^64*25000^257 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2801 25000 7613929647572913 50000000000000000000 257 64 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2801/25000 : ℝ)) (X := (7613929647572913/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 257 64 (by norm_num) hpowers
    exact h
  have hpowhi : (13981/100000 : ℝ) ^ (257/64 : ℝ) ≤ (18525587180635683/50000000000000000000 : ℝ) := by
    have hpowers : (13981/100000 : ℝ)^257 ≤ (18525587180635683/50000000000000000000 : ℝ)^64 := by
      have hnat : (13981 : ℕ)^257*50000000000000000000^64 ≤ 18525587180635683^64*100000^257 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13981 100000 18525587180635683 50000000000000000000 257 64 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (13981/100000 : ℝ)) (X := (18525587180635683/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 257 64 (by norm_num) hpowers
    exact h
  have hcorner00 : (25007613929647572913/25000000000000000000 : ℝ) ≤ (2000151668725951/2000000000000000 : ℝ) ^ (257/64 : ℝ) := by
    have hpowers : (25007613929647572913/25000000000000000000 : ℝ)^64 ≤ (2000151668725951/2000000000000000 : ℝ)^257 := by
      have hnat : (25007613929647572913 : ℕ)^64*2000000000000000^257 ≤ 2000151668725951^257*25000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25007613929647572913 25000000000000000000 2000151668725951 2000000000000000 64 257 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000151668725951/2000000000000000 : ℝ)) (X := (25007613929647572913/25000000000000000000 : ℝ)) (by norm_num) 257 64 (by norm_num) hpowers
    exact h
  have hcorner10 : (12506534879207052149/12500000000000000000 : ℝ) ≤ (10001301634848331/10000000000000000 : ℝ) ^ (257/64 : ℝ) := by
    have hpowers : (12506534879207052149/12500000000000000000 : ℝ)^64 ≤ (10001301634848331/10000000000000000 : ℝ)^257 := by
      have hnat : (12506534879207052149 : ℕ)^64*10000000000000000^257 ≤ 10001301634848331^257*12500000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12506534879207052149 12500000000000000000 10001301634848331 10000000000000000 64 257 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001301634848331/10000000000000000 : ℝ)) (X := (12506534879207052149/12500000000000000000 : ℝ)) (by norm_num) 257 64 (by norm_num) hpowers
    exact h
  have hcorner11 : (25018525587180635683/25000000000000000000 : ℝ) ≤ (10001844926066907/10000000000000000 : ℝ) ^ (257/64 : ℝ) := by
    have hpowers : (25018525587180635683/25000000000000000000 : ℝ)^64 ≤ (10001844926066907/10000000000000000 : ℝ)^257 := by
      have hnat : (25018525587180635683 : ℕ)^64*10000000000000000^257 ≤ 10001844926066907^257*25000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25018525587180635683 25000000000000000000 10001844926066907 10000000000000000 64 257 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001844926066907/10000000000000000 : ℝ)) (X := (25018525587180635683/25000000000000000000 : ℝ)) (by norm_num) 257 64 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(7613929647572913/50000000000000000000 : ℝ) ≤ ((27759931850633978627/27770000000000000000 : ℝ)+2*(33955701161/17356250000000 : ℝ)*(2801/25000 : ℝ))^(257/64 : ℝ) := by
    rw [show (27759931850633978627/27770000000000000000 : ℝ)+2*(33955701161/17356250000000 : ℝ)*(2801/25000 : ℝ)=(2000151668725951/2000000000000000 : ℝ) by norm_num, show 1+2*(7613929647572913/50000000000000000000 : ℝ)=(25007613929647572913/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(18525587180635683/50000000000000000000 : ℝ)+(7613929647572913/50000000000000000000 : ℝ) ≤ ((27759931850633978627/27770000000000000000 : ℝ)+(33955701161/17356250000000 : ℝ)*((13981/100000 : ℝ)+(2801/25000 : ℝ)))^(257/64 : ℝ) := by
    rw [show (27759931850633978627/27770000000000000000 : ℝ)+(33955701161/17356250000000 : ℝ)*((13981/100000 : ℝ)+(2801/25000 : ℝ))=(10001301634848331/10000000000000000 : ℝ) by norm_num, show 1+(18525587180635683/50000000000000000000 : ℝ)+(7613929647572913/50000000000000000000 : ℝ)=(12506534879207052149/12500000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(18525587180635683/50000000000000000000 : ℝ) ≤ ((27759931850633978627/27770000000000000000 : ℝ)+2*(33955701161/17356250000000 : ℝ)*(13981/100000 : ℝ))^(257/64 : ℝ) := by
    rw [show (27759931850633978627/27770000000000000000 : ℝ)+2*(33955701161/17356250000000 : ℝ)*(13981/100000 : ℝ)=(10001844926066907/10000000000000000 : ℝ) by norm_num, show 1+2*(18525587180635683/50000000000000000000 : ℝ)=(25018525587180635683/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (27759931850633978627/27770000000000000000 : ℝ)*(X 1 0+X 2 0)+(33955701161/17356250000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (257/64 : ℝ)) (lo := (2801/25000 : ℝ)) (hi := (13981/100000 : ℝ)) (c := (27759931850633978627/27770000000000000000 : ℝ)) (alpha := (33955701161/17356250000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (27759931850633978627/27770000000000000000 : ℝ)*(X 0 1+X 2 1)+(33955701161/17356250000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (257/64 : ℝ)) (lo := (2801/25000 : ℝ)) (hi := (13981/100000 : ℝ)) (c := (27759931850633978627/27770000000000000000 : ℝ)) (alpha := (33955701161/17356250000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (27759931850633978627/27770000000000000000 : ℝ)*(X 0 2+X 1 2)+(33955701161/17356250000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (257/64 : ℝ)) (lo := (2801/25000 : ℝ)) (hi := (13981/100000 : ℝ)) (c := (27759931850633978627/27770000000000000000 : ℝ)) (alpha := (33955701161/17356250000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-13062309/62500000 : ℝ)*X 0 0+(1344455959/2500000000 : ℝ)*X 0 1+(1075564811/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2647401451/5000000000 : ℝ)*X 1 0+(-2202263821/10000000000 : ℝ)*X 1 1+(1344455909/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2647401293/5000000000 : ℝ)*X 2 0+(1075564829/2000000000 : ℝ)*X 2 1+(-55056589/250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((1122298131/2500000000 : ℝ)*X 0 0+(2164100247/5000000000 : ℝ)*X 0 1+(4328200659/10000000000 : ℝ)*X 0 2+(1122298131/2500000000 : ℝ)*X 1 0+(2164100247/5000000000 : ℝ)*X 1 1+(4328200659/10000000000 : ℝ)*X 1 2+(1122298131/2500000000 : ℝ)*X 2 0+(2164100247/5000000000 : ℝ)*X 2 1+(4328200659/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2352664649/10000000000 : ℝ)*X 0 0+(329972767/625000000 : ℝ)*X 0 1+(2639782429/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5364397313/10000000000 : ℝ)*X 1 0+(-560142719/2500000000 : ℝ)*X 1 1+(329972759/625000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5364396801/10000000000 : ℝ)*X 2 0+(1055912981/2000000000 : ℝ)*X 2 1+(-560142637/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4271305367/10000000000 : ℝ)*X 0 0+(277320127/625000000 : ℝ)*X 0 1+(277320173/625000000 : ℝ)*X 0 2+(4271305367/10000000000 : ℝ)*X 1 0+(277320127/625000000 : ℝ)*X 1 1+(277320173/625000000 : ℝ)*X 1 2+(4271305367/10000000000 : ℝ)*X 2 0+(277320127/625000000 : ℝ)*X 2 1+(277320173/625000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-287233583/1250000000 : ℝ)*X 0 0+(5212957437/10000000000 : ℝ)*X 0 1+(1077483979/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((132200053/250000000 : ℝ)*X 1 0+(-2198451723/10000000000 : ℝ)*X 1 1+(5387419699/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((5288002469/10000000000 : ℝ)*X 2 0+(1346854963/2500000000 : ℝ)*X 2 1+(-549612763/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((4510197493/10000000000 : ℝ)*X 0 0+(269847349/625000000 : ℝ)*X 0 1+(1079389389/2500000000 : ℝ)*X 0 2+(4510197493/10000000000 : ℝ)*X 1 0+(269847349/625000000 : ℝ)*X 1 1+(1079389389/2500000000 : ℝ)*X 1 2+(4510197493/10000000000 : ℝ)*X 2 0+(269847349/625000000 : ℝ)*X 2 1+(1079389389/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-1072578579/5000000000 : ℝ)*X 0 0+(5443068279/10000000000 : ℝ)*X 0 1+(5271582273/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((5370048191/10000000000 : ℝ)*X 1 0+(-560905821/2500000000 : ℝ)*X 1 1+(1317895617/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((5370048359/10000000000 : ℝ)*X 2 0+(5271582411/10000000000 : ℝ)*X 2 1+(-448724627/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((4253375247/10000000000 : ℝ)*X 0 0+(177838633/400000000 : ℝ)*X 0 1+(555745741/1250000000 : ℝ)*X 0 2+(4253375247/10000000000 : ℝ)*X 1 0+(177838633/400000000 : ℝ)*X 1 1+(555745741/1250000000 : ℝ)*X 1 2+(4253375247/10000000000 : ℝ)*X 2 0+(177838633/400000000 : ℝ)*X 2 1+(555745741/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1032_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-62223/100000 : ℝ) ≤ (-215983741547493752857766765214069/347125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (5174109/4000000000000 : ℝ)*(upper1) + (183839389/100000000000000 : ℝ)*(lower4) + (445201903/100000000000000 : ℝ)*(upper5) + (1913812916598949/50000000000000 : ℝ)*(major0) + (1913812916598949/50000000000000 : ℝ)*(major1) + (1913812916598949/50000000000000 : ℝ)*(major2) + (23725839529/100000000000000 : ℝ)*(sp1) + (12783053179/100000000000000 : ℝ)*(sp2) + (24198854413/100000000000000 : ℝ)*(sp3) + (5078033420013163/100000000000000 : ℝ)*(sp4) + (5078009806888251/100000000000000 : ℝ)*(sp5) + (5078020749674601/100000000000000 : ℝ)*(sp6) + (649483545317791/25000000000000 : ℝ)*(sp7) + (112714617/100000000000000 : ℝ)*(sp12) + (2597958380125577/100000000000000 : ℝ)*(f.failure) + (253901676636389/5000000000000 : ℝ)*(f.sum) + (19713321707147/13885000000000000000000000000 : ℝ)*base66 + (978747008627436977/1388500000000000000000000000000000 : ℝ)*base68 + (4966228675020063023/1388500000000000000000000000000000 : ℝ)*base69 + (9434979981150563023/1388500000000000000000000000000000 : ℝ)*base71 + (54145549621977/13885000000000000000000000000 : ℝ)*base74 + (3527229911689563023/1388500000000000000000000000000000 : ℝ)*base75 + (12977196807651563023/1388500000000000000000000000000000 : ℝ)*base77 + (6050064399354063023/1388500000000000000000000000000000 : ℝ)*base79 + (30080798645313/13885000000000000000000000000 : ℝ)*base81 + (60771187/10000000000000000000000 : ℝ)*base90 + (60771187/10000000000000000000000 : ℝ)*base92 + (60771187/10000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (3701/6250 : ℝ) ≤ (102780393670267134752755682971413/173562500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (3238131/25000000000000 : ℝ)*(upper1) + (53576027/100000000000000 : ℝ)*(upper2) + (9191591/20000000000000 : ℝ)*(upper4) + (26002947/25000000000000 : ℝ)*(upper5) + (486245678093891/12500000000000 : ℝ)*(major0) + (486245678093891/12500000000000 : ℝ)*(major1) + (486245678093891/12500000000000 : ℝ)*(major2) + (5119918575992483/100000000000000 : ℝ)*(sp0) + (2559867705198999/50000000000000 : ℝ)*(sp1) + (2559958383760469/50000000000000 : ℝ)*(sp2) + (132013534159733/5000000000000 : ℝ)*(sp3) + (2018090213/50000000000000 : ℝ)*(sp6) + (23174162921/12500000000000 : ℝ)*(sp9) + (1113854441/50000000000000 : ℝ)*(sp12) + (132013534159733/5000000000000 : ℝ)*(f.failure) + (1023984160740273/20000000000000 : ℝ)*(f.sum) + (33833512857147/3471250000000000000000000000 : ℝ)*base65 + (3378697918580382343/347125000000000000000000000000000 : ℝ)*base68 + (2623689722098507343/347125000000000000000000000000000 : ℝ)*base70 + (5607383187621632343/347125000000000000000000000000000 : ℝ)*base72 + (27011026096399/6942500000000000000000000000 : ℝ)*base73 + (5721884348872632343/347125000000000000000000000000000 : ℝ)*base76 + (140939407374882343/347125000000000000000000000000000 : ℝ)*base78 + (2209587400792632343/347125000000000000000000000000000 : ℝ)*base80 + (10830777482527/3471250000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base88 + (622423/500000000000000000000 : ℝ)*base90 + (622423/500000000000000000000 : ℝ)*base92 + (622423/500000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (9933/12500 : ℝ) ≤ (11033986140724976922203394549/13885000000000000000000000000 : ℝ) := by norm_num
    linear_combination (168365063/100000000000000 : ℝ)*(upper0) + (7532923/10000000000000 : ℝ)*(lower3) + (436609819/100000000000000 : ℝ)*(upper4) + (1089565104029669/25000000000000 : ℝ)*(major0) + (1089565104029669/25000000000000 : ℝ)*(major1) + (1089565104029669/25000000000000 : ℝ)*(major2) + (38013062011/50000000000000 : ℝ)*(sp1) + (423918925367/100000000000000 : ℝ)*(sp2) + (171911107557/100000000000000 : ℝ)*(sp3) + (5098110337/50000000000000 : ℝ)*(sp4) + (5731900962346811/100000000000000 : ℝ)*(sp8) + (5731835132443463/100000000000000 : ℝ)*(sp9) + (5731487239642117/100000000000000 : ℝ)*(sp10) + (147897438945457/5000000000000 : ℝ)*(sp11) + (2958120690016697/100000000000000 : ℝ)*(f.failure) + (1146382231713497/20000000000000 : ℝ)*(f.sum) + (3975797250727/6942500000000000000000000000 : ℝ)*base66 + (2416269083740965537/694250000000000000000000000000000 : ℝ)*base68 + (7531660947165715537/694250000000000000000000000000000 : ℝ)*base70 + (17667529383284463/694250000000000000000000000000000 : ℝ)*base71 + (36822677070319/13885000000000000000000000000 : ℝ)*base74 + (4209176567236715537/694250000000000000000000000000000 : ℝ)*base76 + (3986463919736534463/694250000000000000000000000000000 : ℝ)*base77 + (19554764689902034463/694250000000000000000000000000000 : ℝ)*base79 + (38758970756239/13885000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (13556093/10000000000000000000000 : ℝ)*base89 + (13556093/10000000000000000000000 : ℝ)*base91 + (13556093/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (-41437/50000 : ℝ) ≤ (-575338848086129697715029025082379/694250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (22393001/100000000000000 : ℝ)*(lower1) + (85413743/100000000000000 : ℝ)*(lower2) + (101989371/100000000000000 : ℝ)*(upper5) + (4392592989876541/100000000000000 : ℝ)*(major0) + (4392592989876541/100000000000000 : ℝ)*(major1) + (4392592989876541/100000000000000 : ℝ)*(major2) + (832099471/20000000000000 : ℝ)*(sp0) + (11106273903/50000000000000 : ℝ)*(sp6) + (43271179351/50000000000000 : ℝ)*(sp7) + (4067518671/100000000000000 : ℝ)*(sp8) + (291568910465213/5000000000000 : ℝ)*(sp12) + (5831386437320287/100000000000000 : ℝ)*(sp13) + (5831364224772481/100000000000000 : ℝ)*(sp14) + (149066849975103/5000000000000 : ℝ)*(sp15) + (1490711770930381/50000000000000 : ℝ)*(f.failure) + (5831386437320287/100000000000000 : ℝ)*(f.sum) + (35728682979033/6942500000000000000000000000 : ℝ)*base65 + (11041342982122710793/2777000000000000000000000000000000 : ℝ)*base68 + (792272247042289207/2777000000000000000000000000000000 : ℝ)*base69 + (45428552866642710793/2777000000000000000000000000000000 : ℝ)*base72 + (1703190079941/867812500000000000000000000 : ℝ)*base73 + (19364058138639710793/2777000000000000000000000000000000 : ℝ)*base76 + (15482569168278710793/2777000000000000000000000000000000 : ℝ)*base78 + (29878988003120710793/2777000000000000000000000000000000 : ℝ)*base80 + (27877064040811/13885000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base84 + (37688289/5000000000000000000000 : ℝ)*base89 + (37688289/5000000000000000000000 : ℝ)*base91 + (37688289/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1032_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147332069/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13981/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2801/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(3701/6250 : ℝ) else (9933/12500 : ℝ) ≤ X j i ∧ X j i ≤ (41437/50000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1032_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1032_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147332069/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13981/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2801/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(3701/6250 : ℝ) else (9933/12500 : ℝ) ≤ X j i ∧ X j i ≤ (41437/50000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1032_box p A d hA hpa hpb X hX hsign hratio hlower
  exact h0
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (257/64 : ℝ) ≤ p) (hpb : p ≤ (8225/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147332069/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13981/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2801/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(3701/6250 : ℝ) else (9933/12500 : ℝ) ≤ X j i ∧ X j i ≤ (41437/50000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1032_b3 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
