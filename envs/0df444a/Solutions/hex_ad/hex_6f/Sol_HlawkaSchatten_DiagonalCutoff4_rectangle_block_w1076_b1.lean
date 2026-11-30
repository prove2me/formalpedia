-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1076_b1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:13:54.824515+00:00
-- url     : https://prove2.me/submissions/8c9984b0-d254-4e8c-a95c-bfa3df73f248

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
theorem support_rectangle_w1076_s3_0 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-274281059/1250000000 : ℝ)*x 0 + (1087274301/2000000000 : ℝ)*x 1 + (2612728859/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (274281059/1250000000 : ℝ)^8269 ≤ (13317789188627/100000000000000 : ℝ)^6221 := by
    have hnat : (274281059 : ℕ)^8269*100000000000000^6221 ≤ 13317789188627^6221*1250000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      274281059 1250000000 13317789188627 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1087274301/2000000000 : ℝ)^8269 ≤ (11120156762649/25000000000000 : ℝ)^6221 := by
    have hnat : (1087274301 : ℕ)^8269*25000000000000^6221 ≤ 11120156762649^6221*2000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1087274301 2000000000 11120156762649 25000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2612728859/5000000000 : ℝ)^8269 ≤ (2637598984093/6250000000000 : ℝ)^6221 := by
    have hnat : (2612728859 : ℕ)^8269*6250000000000^6221 ≤ 2637598984093^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2612728859 5000000000 2637598984093 6250000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-274281059/1250000000 : ℝ), (1087274301/2000000000 : ℝ), (2612728859/5000000000 : ℝ)] ![(13317789188627/100000000000000 : ℝ), (11120156762649/25000000000000 : ℝ), (2637598984093/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-274281059/1250000000 : ℝ)|^8269 ≤ (13317789188627/100000000000000 : ℝ)^6221
        have hw : |(-274281059/1250000000 : ℝ)|=(274281059/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1087274301/2000000000 : ℝ)|^8269 ≤ (11120156762649/25000000000000 : ℝ)^6221
        have hw : |(1087274301/2000000000 : ℝ)|=(1087274301/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2612728859/5000000000 : ℝ)|^8269 ≤ (2637598984093/6250000000000 : ℝ)^6221
        have hw : |(2612728859/5000000000 : ℝ)|=(2612728859/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s3_1 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (20919661/39062500 : ℝ)*x 0 + (-2302226161/10000000000 : ℝ)*x 1 + (5225457761/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (20919661/39062500 : ℝ)^8269 ≤ (43602536323057/100000000000000 : ℝ)^6221 := by
    have hnat : (20919661 : ℕ)^8269*100000000000000^6221 ≤ 43602536323057^6221*39062500^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      20919661 39062500 43602536323057 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2302226161/10000000000 : ℝ)^8269 ≤ (7097939724839/50000000000000 : ℝ)^6221 := by
    have hnat : (2302226161 : ℕ)^8269*50000000000000^6221 ≤ 7097939724839^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2302226161 10000000000 7097939724839 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5225457761/10000000000 : ℝ)^8269 ≤ (2637599012943/6250000000000 : ℝ)^6221 := by
    have hnat : (5225457761 : ℕ)^8269*6250000000000^6221 ≤ 2637599012943^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5225457761 10000000000 2637599012943 6250000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(20919661/39062500 : ℝ), (-2302226161/10000000000 : ℝ), (5225457761/10000000000 : ℝ)] ![(43602536323057/100000000000000 : ℝ), (7097939724839/50000000000000 : ℝ), (2637599012943/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(20919661/39062500 : ℝ)|^8269 ≤ (43602536323057/100000000000000 : ℝ)^6221
        have hw : |(20919661/39062500 : ℝ)|=(20919661/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2302226161/10000000000 : ℝ)|^8269 ≤ (7097939724839/50000000000000 : ℝ)^6221
        have hw : |(-2302226161/10000000000 : ℝ)|=(2302226161/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5225457761/10000000000 : ℝ)|^8269 ≤ (2637599012943/6250000000000 : ℝ)^6221
        have hw : |(5225457761/10000000000 : ℝ)|=(5225457761/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s3_2 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (214217327/400000000 : ℝ)*x 0 + (5225458159/10000000000 : ℝ)*x 1 + (-460445139/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (214217327/400000000 : ℝ)^8269 ≤ (43602535879353/100000000000000 : ℝ)^6221 := by
    have hnat : (214217327 : ℕ)^8269*100000000000000^6221 ≤ 43602535879353^6221*400000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      214217327 400000000 43602535879353 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5225458159/10000000000 : ℝ)^8269 ≤ (4220158847957/10000000000000 : ℝ)^6221 := by
    have hnat : (5225458159 : ℕ)^8269*10000000000000^6221 ≤ 4220158847957^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5225458159 10000000000 4220158847957 10000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (460445139/2000000000 : ℝ)^8269 ≤ (14195875630297/100000000000000 : ℝ)^6221 := by
    have hnat : (460445139 : ℕ)^8269*100000000000000^6221 ≤ 14195875630297^6221*2000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      460445139 2000000000 14195875630297 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(214217327/400000000 : ℝ), (5225458159/10000000000 : ℝ), (-460445139/2000000000 : ℝ)] ![(43602535879353/100000000000000 : ℝ), (4220158847957/10000000000000 : ℝ), (14195875630297/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(214217327/400000000 : ℝ)|^8269 ≤ (43602535879353/100000000000000 : ℝ)^6221
        have hw : |(214217327/400000000 : ℝ)|=(214217327/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5225458159/10000000000 : ℝ)|^8269 ≤ (4220158847957/10000000000000 : ℝ)^6221
        have hw : |(5225458159/10000000000 : ℝ)|=(5225458159/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-460445139/2000000000 : ℝ)|^8269 ≤ (14195875630297/100000000000000 : ℝ)^6221
        have hw : |(-460445139/2000000000 : ℝ)|=(460445139/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s3_3 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1092833047/2500000000 : ℝ)*x 0 + (2084595749/5000000000 : ℝ)*x 1 + (4583372633/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1092833047/2500000000 : ℝ)^8269 ≤ (6657806508393/20000000000000 : ℝ)^6221 := by
    have hnat : (1092833047 : ℕ)^8269*20000000000000^6221 ≤ 6657806508393^6221*2500000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1092833047 2500000000 6657806508393 20000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2084595749/5000000000 : ℝ)^8269 ≤ (15629319035303/50000000000000 : ℝ)^6221 := by
    have hnat : (2084595749 : ℕ)^8269*50000000000000^6221 ≤ 15629319035303^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2084595749 5000000000 15629319035303 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4583372633/10000000000 : ℝ)^8269 ≤ (35452329370539/100000000000000 : ℝ)^6221 := by
    have hnat : (4583372633 : ℕ)^8269*100000000000000^6221 ≤ 35452329370539^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4583372633 10000000000 35452329370539 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1092833047/2500000000 : ℝ), (2084595749/5000000000 : ℝ), (4583372633/10000000000 : ℝ)] ![(6657806508393/20000000000000 : ℝ), (15629319035303/50000000000000 : ℝ), (35452329370539/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1092833047/2500000000 : ℝ)|^8269 ≤ (6657806508393/20000000000000 : ℝ)^6221
        have hw : |(1092833047/2500000000 : ℝ)|=(1092833047/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2084595749/5000000000 : ℝ)|^8269 ≤ (15629319035303/50000000000000 : ℝ)^6221
        have hw : |(2084595749/5000000000 : ℝ)|=(2084595749/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4583372633/10000000000 : ℝ)|^8269 ≤ (35452329370539/100000000000000 : ℝ)^6221
        have hw : |(4583372633/10000000000 : ℝ)|=(4583372633/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s3_4 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-548567577/2500000000 : ℝ)*x 0 + (2613158041/5000000000 : ℝ)*x 1 + (5435508007/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (548567577/2500000000 : ℝ)^8269 ≤ (6658982675453/50000000000000 : ℝ)^6221 := by
    have hnat : (548567577 : ℕ)^8269*50000000000000^6221 ≤ 6658982675453^6221*2500000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      548567577 2500000000 6658982675453 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2613158041/5000000000 : ℝ)^8269 ≤ (21105399214667/50000000000000 : ℝ)^6221 := by
    have hnat : (2613158041 : ℕ)^8269*50000000000000^6221 ≤ 21105399214667^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2613158041 5000000000 21105399214667 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5435508007/10000000000 : ℝ)^8269 ≤ (22235618104177/50000000000000 : ℝ)^6221 := by
    have hnat : (5435508007 : ℕ)^8269*50000000000000^6221 ≤ 22235618104177^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5435508007 10000000000 22235618104177 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-548567577/2500000000 : ℝ), (2613158041/5000000000 : ℝ), (5435508007/10000000000 : ℝ)] ![(6658982675453/50000000000000 : ℝ), (21105399214667/50000000000000 : ℝ), (22235618104177/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-548567577/2500000000 : ℝ)|^8269 ≤ (6658982675453/50000000000000 : ℝ)^6221
        have hw : |(-548567577/2500000000 : ℝ)|=(548567577/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2613158041/5000000000 : ℝ)|^8269 ≤ (21105399214667/50000000000000 : ℝ)^6221
        have hw : |(2613158041/5000000000 : ℝ)|=(2613158041/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5435508007/10000000000 : ℝ)|^8269 ≤ (22235618104177/50000000000000 : ℝ)^6221
        have hw : |(5435508007/10000000000 : ℝ)|=(5435508007/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s3_5 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (331391457/625000000 : ℝ)*x 0 + (-523043937/2500000000 : ℝ)*x 1 + (33971927/62500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (331391457/625000000 : ℝ)^8269 ≤ (43028070875029/100000000000000 : ℝ)^6221 := by
    have hnat : (331391457 : ℕ)^8269*100000000000000^6221 ≤ 43028070875029^6221*625000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      331391457 625000000 43028070875029 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (523043937/2500000000 : ℝ)^8269 ≤ (781293093543/6250000000000 : ℝ)^6221 := by
    have hnat : (523043937 : ℕ)^8269*6250000000000^6221 ≤ 781293093543^6221*2500000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      523043937 2500000000 781293093543 6250000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (33971927/62500000 : ℝ)^8269 ≤ (44471239612249/100000000000000 : ℝ)^6221 := by
    have hnat : (33971927 : ℕ)^8269*100000000000000^6221 ≤ 44471239612249^6221*62500000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      33971927 62500000 44471239612249 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(331391457/625000000 : ℝ), (-523043937/2500000000 : ℝ), (33971927/62500000 : ℝ)] ![(43028070875029/100000000000000 : ℝ), (781293093543/6250000000000 : ℝ), (44471239612249/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(331391457/625000000 : ℝ)|^8269 ≤ (43028070875029/100000000000000 : ℝ)^6221
        have hw : |(331391457/625000000 : ℝ)|=(331391457/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-523043937/2500000000 : ℝ)|^8269 ≤ (781293093543/6250000000000 : ℝ)^6221
        have hw : |(-523043937/2500000000 : ℝ)|=(523043937/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(33971927/62500000 : ℝ)|^8269 ≤ (44471239612249/100000000000000 : ℝ)^6221
        have hw : |(33971927/62500000 : ℝ)|=(33971927/62500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s3_6 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (331391469/625000000 : ℝ)*x 0 + (5435508043/10000000000 : ℝ)*x 1 + (-2092175867/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (331391469/625000000 : ℝ)^8269 ≤ (860561458921/2000000000000 : ℝ)^6221 := by
    have hnat : (331391469 : ℕ)^8269*2000000000000^6221 ≤ 860561458921^6221*625000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      331391469 625000000 860561458921 2000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5435508043/10000000000 : ℝ)^8269 ≤ (2779452287491/6250000000000 : ℝ)^6221 := by
    have hnat : (5435508043 : ℕ)^8269*6250000000000^6221 ≤ 2779452287491^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5435508043 10000000000 2779452287491 6250000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2092175867/10000000000 : ℝ)^8269 ≤ (12500690441783/100000000000000 : ℝ)^6221 := by
    have hnat : (2092175867 : ℕ)^8269*100000000000000^6221 ≤ 12500690441783^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2092175867 10000000000 12500690441783 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(331391469/625000000 : ℝ), (5435508043/10000000000 : ℝ), (-2092175867/10000000000 : ℝ)] ![(860561458921/2000000000000 : ℝ), (2779452287491/6250000000000 : ℝ), (12500690441783/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(331391469/625000000 : ℝ)|^8269 ≤ (860561458921/2000000000000 : ℝ)^6221
        have hw : |(331391469/625000000 : ℝ)|=(331391469/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5435508043/10000000000 : ℝ)|^8269 ≤ (2779452287491/6250000000000 : ℝ)^6221
        have hw : |(5435508043/10000000000 : ℝ)|=(5435508043/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2092175867/10000000000 : ℝ)|^8269 ≤ (12500690441783/100000000000000 : ℝ)^6221
        have hw : |(-2092175867/10000000000 : ℝ)|=(2092175867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s3_7 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2185687273/5000000000 : ℝ)*x 0 + (4581688131/10000000000 : ℝ)*x 1 + (1042721527/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2185687273/5000000000 : ℝ)^8269 ≤ (33289461303969/100000000000000 : ℝ)^6221 := by
    have hnat : (2185687273 : ℕ)^8269*100000000000000^6221 ≤ 33289461303969^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2185687273 5000000000 33289461303969 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4581688131/10000000000 : ℝ)^8269 ≤ (1107344105431/3125000000000 : ℝ)^6221 := by
    have hnat : (4581688131 : ℕ)^8269*3125000000000^6221 ≤ 1107344105431^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4581688131 10000000000 1107344105431 3125000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1042721527/2500000000 : ℝ)^8269 ≤ (6255105459863/20000000000000 : ℝ)^6221 := by
    have hnat : (1042721527 : ℕ)^8269*20000000000000^6221 ≤ 6255105459863^6221*2500000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1042721527 2500000000 6255105459863 20000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2185687273/5000000000 : ℝ), (4581688131/10000000000 : ℝ), (1042721527/2500000000 : ℝ)] ![(33289461303969/100000000000000 : ℝ), (1107344105431/3125000000000 : ℝ), (6255105459863/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2185687273/5000000000 : ℝ)|^8269 ≤ (33289461303969/100000000000000 : ℝ)^6221
        have hw : |(2185687273/5000000000 : ℝ)|=(2185687273/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4581688131/10000000000 : ℝ)|^8269 ≤ (1107344105431/3125000000000 : ℝ)^6221
        have hw : |(4581688131/10000000000 : ℝ)|=(4581688131/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1042721527/2500000000 : ℝ)|^8269 ≤ (6255105459863/20000000000000 : ℝ)^6221
        have hw : |(1042721527/2500000000 : ℝ)|=(1042721527/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1076_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4177/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8761/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (10429/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14891/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (4177/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (8761/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (4177/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (8761/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (4177/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (8761/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (4177/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (8761/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (4177/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (8761/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (4177/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (8761/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (8761/100000 : ℝ) ^ (2067/512 : ℝ) ≤ (2691185001112569/50000000000000000000 : ℝ) := by
    have hpowers : (8761/100000 : ℝ)^2067 ≤ (2691185001112569/50000000000000000000 : ℝ)^512 := by
      have hnat : (8761 : ℕ)^2067*50000000000000000000^512 ≤ 2691185001112569^512*100000^2067 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8761 100000 2691185001112569 50000000000000000000 2067 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8761/100000 : ℝ)) (X := (2691185001112569/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hpowhi : (4177/25000 : ℝ) ^ (2067/512 : ℝ) ≤ (9115302632260119/12500000000000000000 : ℝ) := by
    have hpowers : (4177/25000 : ℝ)^2067 ≤ (9115302632260119/12500000000000000000 : ℝ)^512 := by
      have hnat : (4177 : ℕ)^2067*12500000000000000000^512 ≤ 9115302632260119^512*25000^2067 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4177 25000 9115302632260119 12500000000000000000 2067 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (4177/25000 : ℝ)) (X := (9115302632260119/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (25002691185001112569/25000000000000000000 : ℝ) ≤ (2000053326789799/2000000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (25002691185001112569/25000000000000000000 : ℝ)^512 ≤ (2000053326789799/2000000000000000 : ℝ)^2067 := by
      have hnat : (25002691185001112569 : ℕ)^512*2000000000000000^2067 ≤ 2000053326789799^2067*25000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25002691185001112569 25000000000000000000 2000053326789799 2000000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000053326789799/2000000000000000 : ℝ)) (X := (25002691185001112569/25000000000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (10007830479106030609/10000000000000000000 : ℝ) ≤ (2500484763541361/2500000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (10007830479106030609/10000000000000000000 : ℝ)^512 ≤ (2500484763541361/2500000000000000 : ℝ)^2067 := by
      have hnat : (10007830479106030609 : ℕ)^512*2500000000000000^2067 ≤ 2500484763541361^2067*10000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10007830479106030609 10000000000000000000 2500484763541361 2500000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2500484763541361/2500000000000000 : ℝ)) (X := (10007830479106030609/10000000000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (6259115302632260119/6250000000000000000 : ℝ) ≤ (10003611474381893/10000000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (6259115302632260119/6250000000000000000 : ℝ)^512 ≤ (10003611474381893/10000000000000000 : ℝ)^2067 := by
      have hnat : (6259115302632260119 : ℕ)^512*10000000000000000^2067 ≤ 10003611474381893^2067*6250000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6259115302632260119 6250000000000000000 10003611474381893 10000000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10003611474381893/10000000000000000 : ℝ)) (X := (6259115302632260119/6250000000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(2691185001112569/50000000000000000000 : ℝ) ≤ ((26480938264320014629/26490000000000000000 : ℝ)+2*(557473405483/264900000000000 : ℝ)*(8761/100000 : ℝ))^(2067/512 : ℝ) := by
    rw [show (26480938264320014629/26490000000000000000 : ℝ)+2*(557473405483/264900000000000 : ℝ)*(8761/100000 : ℝ)=(2000053326789799/2000000000000000 : ℝ) by norm_num, show 1+2*(2691185001112569/50000000000000000000 : ℝ)=(25002691185001112569/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(9115302632260119/12500000000000000000 : ℝ)+(2691185001112569/50000000000000000000 : ℝ) ≤ ((26480938264320014629/26490000000000000000 : ℝ)+(557473405483/264900000000000 : ℝ)*((4177/25000 : ℝ)+(8761/100000 : ℝ)))^(2067/512 : ℝ) := by
    rw [show (26480938264320014629/26490000000000000000 : ℝ)+(557473405483/264900000000000 : ℝ)*((4177/25000 : ℝ)+(8761/100000 : ℝ))=(2500484763541361/2500000000000000 : ℝ) by norm_num, show 1+(9115302632260119/12500000000000000000 : ℝ)+(2691185001112569/50000000000000000000 : ℝ)=(10007830479106030609/10000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(9115302632260119/12500000000000000000 : ℝ) ≤ ((26480938264320014629/26490000000000000000 : ℝ)+2*(557473405483/264900000000000 : ℝ)*(4177/25000 : ℝ))^(2067/512 : ℝ) := by
    rw [show (26480938264320014629/26490000000000000000 : ℝ)+2*(557473405483/264900000000000 : ℝ)*(4177/25000 : ℝ)=(10003611474381893/10000000000000000 : ℝ) by norm_num, show 1+2*(9115302632260119/12500000000000000000 : ℝ)=(6259115302632260119/6250000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (26480938264320014629/26490000000000000000 : ℝ)*(X 1 0+X 2 0)+(557473405483/264900000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (8761/100000 : ℝ)) (hi := (4177/25000 : ℝ)) (c := (26480938264320014629/26490000000000000000 : ℝ)) (alpha := (557473405483/264900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (26480938264320014629/26490000000000000000 : ℝ)*(X 0 1+X 2 1)+(557473405483/264900000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (8761/100000 : ℝ)) (hi := (4177/25000 : ℝ)) (c := (26480938264320014629/26490000000000000000 : ℝ)) (alpha := (557473405483/264900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (26480938264320014629/26490000000000000000 : ℝ)*(X 0 2+X 1 2)+(557473405483/264900000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (8761/100000 : ℝ)) (hi := (4177/25000 : ℝ)) (c := (26480938264320014629/26490000000000000000 : ℝ)) (alpha := (557473405483/264900000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-274281059/1250000000 : ℝ)*X 0 0+(1087274301/2000000000 : ℝ)*X 0 1+(2612728859/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s3_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((20919661/39062500 : ℝ)*X 1 0+(-2302226161/10000000000 : ℝ)*X 1 1+(5225457761/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s3_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((214217327/400000000 : ℝ)*X 2 0+(5225458159/10000000000 : ℝ)*X 2 1+(-460445139/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s3_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((1092833047/2500000000 : ℝ)*X 0 0+(2084595749/5000000000 : ℝ)*X 0 1+(4583372633/10000000000 : ℝ)*X 0 2+(1092833047/2500000000 : ℝ)*X 1 0+(2084595749/5000000000 : ℝ)*X 1 1+(4583372633/10000000000 : ℝ)*X 1 2+(1092833047/2500000000 : ℝ)*X 2 0+(2084595749/5000000000 : ℝ)*X 2 1+(4583372633/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s3_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-548567577/2500000000 : ℝ)*X 0 0+(2613158041/5000000000 : ℝ)*X 0 1+(5435508007/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s3_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((331391457/625000000 : ℝ)*X 1 0+(-523043937/2500000000 : ℝ)*X 1 1+(33971927/62500000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s3_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((331391469/625000000 : ℝ)*X 2 0+(5435508043/10000000000 : ℝ)*X 2 1+(-2092175867/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s3_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2185687273/5000000000 : ℝ)*X 0 0+(4581688131/10000000000 : ℝ)*X 0 1+(1042721527/2500000000 : ℝ)*X 0 2+(2185687273/5000000000 : ℝ)*X 1 0+(4581688131/10000000000 : ℝ)*X 1 1+(1042721527/2500000000 : ℝ)*X 1 2+(2185687273/5000000000 : ℝ)*X 2 0+(4581688131/10000000000 : ℝ)*X 2 1+(1042721527/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s3_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (323906223413263607909241517/55187500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (411581203/25000000000000 : ℝ)*(base19) + (1222639189/100000000000000 : ℝ)*(base23) + (103731261/50000000000000 : ℝ)*(lower2) + (39932033/100000000000000 : ℝ)*(upper3) + (193602049/100000000000000 : ℝ)*(upper5) + (447235429260509/12500000000000 : ℝ)*(major0) + (447235429260509/12500000000000 : ℝ)*(major1) + (447235429260509/12500000000000 : ℝ)*(major2) + (296331375295817/6250000000000 : ℝ)*(sp0) + (2370668424845713/50000000000000 : ℝ)*(sp1) + (4741337273377049/100000000000000 : ℝ)*(sp2) + (150900980723147/6250000000000 : ℝ)*(sp3) + (18245641583/50000000000000 : ℝ)*(sp4) + (12484941699/100000000000000 : ℝ)*(sp7) + (603607044128013/25000000000000 : ℝ)*(f.failure) + (2370669248008119/50000000000000 : ℝ)*(f.sum) + (10546420333433/6622500000000000000000000000 : ℝ)*base65 + (2547942332215061161/331125000000000000000000000000000 : ℝ)*base67 + (2496146657399936161/331125000000000000000000000000000 : ℝ)*base69 + (3463980105359936161/331125000000000000000000000000000 : ℝ)*base71 + (49889280698579/13245000000000000000000000000 : ℝ)*base74 + (1059959079665936161/331125000000000000000000000000000 : ℝ)*base75 + (37699082011061161/331125000000000000000000000000000 : ℝ)*base77 + (1505956917648686161/331125000000000000000000000000000 : ℝ)*base79 + (10759919015791/13245000000000000000000000000 : ℝ)*base81 + (24646943/2500000000000000000000 : ℝ)*base89 + (24646943/2500000000000000000000 : ℝ)*base91 + (24646943/2500000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (4076851830333139081473/2207500000000000000000000000 : ℝ) := by norm_num
    linear_combination (8358989/2500000000000 : ℝ)*(base19) + (618940097/100000000000000 : ℝ)*(base23) + (35321073/50000000000000 : ℝ)*(upper3) + (10445079/20000000000000 : ℝ)*(lower4) + (1803641101411851/50000000000000 : ℝ)*(major0) + (1803641101411851/50000000000000 : ℝ)*(major1) + (1803641101411851/50000000000000 : ℝ)*(major2) + (27564709/250000000000 : ℝ)*(sp1) + (12320843571/100000000000000 : ℝ)*(sp2) + (1663255451/100000000000000 : ℝ)*(sp3) + (597537160405427/12500000000000 : ℝ)*(sp4) + (956057184600051/20000000000000 : ℝ)*(sp5) + (1195071085864937/25000000000000 : ℝ)*(sp6) + (608566349396979/25000000000000 : ℝ)*(sp7) + (2434267060843367/100000000000000 : ℝ)*(f.failure) + (597537160405427/12500000000000 : ℝ)*(f.sum) + (2633578560841/2207500000000000000000000000 : ℝ)*base65 + (1937848316773243907/441500000000000000000000000000000 : ℝ)*base68 + (2736909726178743907/441500000000000000000000000000000 : ℝ)*base70 + (2846709974339756093/441500000000000000000000000000000 : ℝ)*base71 + (2160966327597/1103750000000000000000000000 : ℝ)*base74 + (2877840626830743907/441500000000000000000000000000000 : ℝ)*base76 + (2498144507124256093/441500000000000000000000000000000 : ℝ)*base77 + (541623258925256093/441500000000000000000000000000000 : ℝ)*base79 + (127099597179/137968750000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (926237/10000000000000000000000 : ℝ)*base89 + (926237/10000000000000000000000 : ℝ)*base91 + (926237/10000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1076_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4177/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8761/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10429/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14891/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1076_s3 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1076_s4_0 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2197832417/10000000000 : ℝ)*x 0 + (2702630057/5000000000 : ℝ)*x 1 + (2627113563/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2197832417/10000000000 : ℝ)^8269 ≤ (13346710445411/100000000000000 : ℝ)^6221 := by
    have hnat : (2197832417 : ℕ)^8269*100000000000000^6221 ≤ 13346710445411^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2197832417 10000000000 13346710445411 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2702630057/5000000000 : ℝ)^8269 ≤ (44142590103811/100000000000000 : ℝ)^6221 := by
    have hnat : (2702630057 : ℕ)^8269*100000000000000^6221 ≤ 44142590103811^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2702630057 5000000000 44142590103811 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2627113563/5000000000 : ℝ)^8269 ≤ (10627674857929/25000000000000 : ℝ)^6221 := by
    have hnat : (2627113563 : ℕ)^8269*25000000000000^6221 ≤ 10627674857929^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2627113563 5000000000 10627674857929 25000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2197832417/10000000000 : ℝ), (2702630057/5000000000 : ℝ), (2627113563/5000000000 : ℝ)] ![(13346710445411/100000000000000 : ℝ), (44142590103811/100000000000000 : ℝ), (10627674857929/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2197832417/10000000000 : ℝ)|^8269 ≤ (13346710445411/100000000000000 : ℝ)^6221
        have hw : |(-2197832417/10000000000 : ℝ)|=(2197832417/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2702630057/5000000000 : ℝ)|^8269 ≤ (44142590103811/100000000000000 : ℝ)^6221
        have hw : |(2702630057/5000000000 : ℝ)|=(2702630057/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2627113563/5000000000 : ℝ)|^8269 ≤ (10627674857929/25000000000000 : ℝ)^6221
        have hw : |(2627113563/5000000000 : ℝ)|=(2627113563/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s4_1 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5347717011/10000000000 : ℝ)*x 0 + (-1137321417/5000000000 : ℝ)*x 1 + (5254227013/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5347717011/10000000000 : ℝ)^8269 ≤ (2175952545041/5000000000000 : ℝ)^6221 := by
    have hnat : (5347717011 : ℕ)^8269*5000000000000^6221 ≤ 2175952545041^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5347717011 10000000000 2175952545041 5000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1137321417/5000000000 : ℝ)^8269 ≤ (558810034801/4000000000000 : ℝ)^6221 := by
    have hnat : (1137321417 : ℕ)^8269*4000000000000^6221 ≤ 558810034801^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1137321417 5000000000 558810034801 4000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5254227013/10000000000 : ℝ)^8269 ≤ (265691863853/625000000000 : ℝ)^6221 := by
    have hnat : (5254227013 : ℕ)^8269*625000000000^6221 ≤ 265691863853^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5254227013 10000000000 265691863853 625000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5347717011/10000000000 : ℝ), (-1137321417/5000000000 : ℝ), (5254227013/10000000000 : ℝ)] ![(2175952545041/5000000000000 : ℝ), (558810034801/4000000000000 : ℝ), (265691863853/625000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5347717011/10000000000 : ℝ)|^8269 ≤ (2175952545041/5000000000000 : ℝ)^6221
        have hw : |(5347717011/10000000000 : ℝ)|=(5347717011/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1137321417/5000000000 : ℝ)|^8269 ≤ (558810034801/4000000000000 : ℝ)^6221
        have hw : |(-1137321417/5000000000 : ℝ)|=(1137321417/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5254227013/10000000000 : ℝ)|^8269 ≤ (265691863853/625000000000 : ℝ)^6221
        have hw : |(5254227013/10000000000 : ℝ)|=(5254227013/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s4_2 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (106954343/200000000 : ℝ)*x 0 + (5254227031/10000000000 : ℝ)*x 1 + (-18197141/80000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (106954343/200000000 : ℝ)^8269 ≤ (10879763101093/25000000000000 : ℝ)^6221 := by
    have hnat : (106954343 : ℕ)^8269*25000000000000^6221 ≤ 10879763101093^6221*200000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      106954343 200000000 10879763101093 25000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5254227031/10000000000 : ℝ)^8269 ≤ (21255349205029/50000000000000 : ℝ)^6221 := by
    have hnat : (5254227031 : ℕ)^8269*50000000000000^6221 ≤ 21255349205029^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5254227031 10000000000 21255349205029 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (18197141/80000000 : ℝ)^8269 ≤ (873140572739/6250000000000 : ℝ)^6221 := by
    have hnat : (18197141 : ℕ)^8269*6250000000000^6221 ≤ 873140572739^6221*80000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      18197141 80000000 873140572739 6250000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(106954343/200000000 : ℝ), (5254227031/10000000000 : ℝ), (-18197141/80000000 : ℝ)] ![(10879763101093/25000000000000 : ℝ), (21255349205029/50000000000000 : ℝ), (873140572739/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(106954343/200000000 : ℝ)|^8269 ≤ (10879763101093/25000000000000 : ℝ)^6221
        have hw : |(106954343/200000000 : ℝ)|=(106954343/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5254227031/10000000000 : ℝ)|^8269 ≤ (21255349205029/50000000000000 : ℝ)^6221
        have hw : |(5254227031/10000000000 : ℝ)|=(5254227031/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-18197141/80000000 : ℝ)|^8269 ≤ (873140572739/6250000000000 : ℝ)^6221
        have hw : |(-18197141/80000000 : ℝ)|=(18197141/80000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s4_3 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2186731609/5000000000 : ℝ)*x 0 + (4227707333/10000000000 : ℝ)*x 1 + (4524298639/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2186731609/5000000000 : ℝ)^8269 ≤ (33310605244829/100000000000000 : ℝ)^6221 := by
    have hnat : (2186731609 : ℕ)^8269*100000000000000^6221 ≤ 33310605244829^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2186731609 5000000000 33310605244829 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4227707333/10000000000 : ℝ)^8269 ≤ (31843136649537/100000000000000 : ℝ)^6221 := by
    have hnat : (4227707333 : ℕ)^8269*100000000000000^6221 ≤ 31843136649537^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4227707333 10000000000 31843136649537 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4524298639/10000000000 : ℝ)^8269 ≤ (8711564521859/25000000000000 : ℝ)^6221 := by
    have hnat : (4524298639 : ℕ)^8269*25000000000000^6221 ≤ 8711564521859^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4524298639 10000000000 8711564521859 25000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2186731609/5000000000 : ℝ), (4227707333/10000000000 : ℝ), (4524298639/10000000000 : ℝ)] ![(33310605244829/100000000000000 : ℝ), (31843136649537/100000000000000 : ℝ), (8711564521859/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2186731609/5000000000 : ℝ)|^8269 ≤ (33310605244829/100000000000000 : ℝ)^6221
        have hw : |(2186731609/5000000000 : ℝ)|=(2186731609/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4227707333/10000000000 : ℝ)|^8269 ≤ (31843136649537/100000000000000 : ℝ)^6221
        have hw : |(4227707333/10000000000 : ℝ)|=(4227707333/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4524298639/10000000000 : ℝ)|^8269 ≤ (8711564521859/25000000000000 : ℝ)^6221
        have hw : |(4524298639/10000000000 : ℝ)|=(4524298639/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s4_4 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-274730083/1250000000 : ℝ)*x 0 + (5254667911/10000000000 : ℝ)*x 1 + (5404817279/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (274730083/1250000000 : ℝ)^8269 ≤ (13346777013903/100000000000000 : ℝ)^6221 := by
    have hnat : (274730083 : ℕ)^8269*100000000000000^6221 ≤ 13346777013903^6221*1250000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      274730083 1250000000 13346777013903 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5254667911/10000000000 : ℝ)^8269 ≤ (21257719915931/50000000000000 : ℝ)^6221 := by
    have hnat : (5254667911 : ℕ)^8269*50000000000000^6221 ≤ 21257719915931^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5254667911 10000000000 21257719915931 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5404817279/10000000000 : ℝ)^8269 ≤ (137930572339/312500000000 : ℝ)^6221 := by
    have hnat : (5404817279 : ℕ)^8269*312500000000^6221 ≤ 137930572339^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5404817279 10000000000 137930572339 312500000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-274730083/1250000000 : ℝ), (5254667911/10000000000 : ℝ), (5404817279/10000000000 : ℝ)] ![(13346777013903/100000000000000 : ℝ), (21257719915931/50000000000000 : ℝ), (137930572339/312500000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-274730083/1250000000 : ℝ)|^8269 ≤ (13346777013903/100000000000000 : ℝ)^6221
        have hw : |(-274730083/1250000000 : ℝ)|=(274730083/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5254667911/10000000000 : ℝ)|^8269 ≤ (21257719915931/50000000000000 : ℝ)^6221
        have hw : |(5254667911/10000000000 : ℝ)|=(5254667911/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5404817279/10000000000 : ℝ)|^8269 ≤ (137930572339/312500000000 : ℝ)^6221
        have hw : |(5404817279/10000000000 : ℝ)|=(5404817279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s4_5 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (165926469/312500000 : ℝ)*x 0 + (-1062025979/5000000000 : ℝ)*x 1 + (1080963467/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (165926469/312500000 : ℝ)^8269 ≤ (8621546776169/20000000000000 : ℝ)^6221 := by
    have hnat : (165926469 : ℕ)^8269*20000000000000^6221 ≤ 8621546776169^6221*312500000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      165926469 312500000 8621546776169 20000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1062025979/5000000000 : ℝ)^8269 ≤ (1275448235397/10000000000000 : ℝ)^6221 := by
    have hnat : (1062025979 : ℕ)^8269*10000000000000^6221 ≤ 1275448235397^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1062025979 5000000000 1275448235397 10000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1080963467/2000000000 : ℝ)^8269 ≤ (44137783756349/100000000000000 : ℝ)^6221 := by
    have hnat : (1080963467 : ℕ)^8269*100000000000000^6221 ≤ 44137783756349^6221*2000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1080963467 2000000000 44137783756349 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(165926469/312500000 : ℝ), (-1062025979/5000000000 : ℝ), (1080963467/2000000000 : ℝ)] ![(8621546776169/20000000000000 : ℝ), (1275448235397/10000000000000 : ℝ), (44137783756349/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(165926469/312500000 : ℝ)|^8269 ≤ (8621546776169/20000000000000 : ℝ)^6221
        have hw : |(165926469/312500000 : ℝ)|=(165926469/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1062025979/5000000000 : ℝ)|^8269 ≤ (1275448235397/10000000000000 : ℝ)^6221
        have hw : |(-1062025979/5000000000 : ℝ)|=(1062025979/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1080963467/2000000000 : ℝ)|^8269 ≤ (44137783756349/100000000000000 : ℝ)^6221
        have hw : |(1080963467/2000000000 : ℝ)|=(1080963467/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s4_6 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5309646869/10000000000 : ℝ)*x 0 + (2702408617/5000000000 : ℝ)*x 1 + (-1062026141/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5309646869/10000000000 : ℝ)^8269 ≤ (5388466547603/12500000000000 : ℝ)^6221 := by
    have hnat : (5309646869 : ℕ)^8269*12500000000000^6221 ≤ 5388466547603^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5309646869 10000000000 5388466547603 12500000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2702408617/5000000000 : ℝ)^8269 ≤ (22068891330007/50000000000000 : ℝ)^6221 := by
    have hnat : (2702408617 : ℕ)^8269*50000000000000^6221 ≤ 22068891330007^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2702408617 5000000000 22068891330007 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1062026141/5000000000 : ℝ)^8269 ≤ (12754484940011/100000000000000 : ℝ)^6221 := by
    have hnat : (1062026141 : ℕ)^8269*100000000000000^6221 ≤ 12754484940011^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1062026141 5000000000 12754484940011 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5309646869/10000000000 : ℝ), (2702408617/5000000000 : ℝ), (-1062026141/5000000000 : ℝ)] ![(5388466547603/12500000000000 : ℝ), (22068891330007/50000000000000 : ℝ), (12754484940011/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5309646869/10000000000 : ℝ)|^8269 ≤ (5388466547603/12500000000000 : ℝ)^6221
        have hw : |(5309646869/10000000000 : ℝ)|=(5309646869/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2702408617/5000000000 : ℝ)|^8269 ≤ (22068891330007/50000000000000 : ℝ)^6221
        have hw : |(2702408617/5000000000 : ℝ)|=(2702408617/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1062026141/5000000000 : ℝ)|^8269 ≤ (12754484940011/100000000000000 : ℝ)^6221
        have hw : |(-1062026141/5000000000 : ℝ)|=(1062026141/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s4_7 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (874695763/2000000000 : ℝ)*x 0 + (2261716393/5000000000 : ℝ)*x 1 + (4228576901/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (874695763/2000000000 : ℝ)^8269 ≤ (33310763148113/100000000000000 : ℝ)^6221 := by
    have hnat : (874695763 : ℕ)^8269*100000000000000^6221 ≤ 33310763148113^6221*2000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      874695763 2000000000 33310763148113 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2261716393/5000000000 : ℝ)^8269 ≤ (34837394119841/100000000000000 : ℝ)^6221 := by
    have hnat : (2261716393 : ℕ)^8269*100000000000000^6221 ≤ 34837394119841^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2261716393 5000000000 34837394119841 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4228576901/10000000000 : ℝ)^8269 ≤ (31851842715793/100000000000000 : ℝ)^6221 := by
    have hnat : (4228576901 : ℕ)^8269*100000000000000^6221 ≤ 31851842715793^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4228576901 10000000000 31851842715793 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(874695763/2000000000 : ℝ), (2261716393/5000000000 : ℝ), (4228576901/10000000000 : ℝ)] ![(33310763148113/100000000000000 : ℝ), (34837394119841/100000000000000 : ℝ), (31851842715793/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(874695763/2000000000 : ℝ)|^8269 ≤ (33310763148113/100000000000000 : ℝ)^6221
        have hw : |(874695763/2000000000 : ℝ)|=(874695763/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2261716393/5000000000 : ℝ)|^8269 ≤ (34837394119841/100000000000000 : ℝ)^6221
        have hw : |(2261716393/5000000000 : ℝ)|=(2261716393/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4228576901/10000000000 : ℝ)|^8269 ≤ (31851842715793/100000000000000 : ℝ)^6221
        have hw : |(4228576901/10000000000 : ℝ)|=(4228576901/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1076_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14891/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10429/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (11043/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (14241/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (14891/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (10429/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (14891/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (10429/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (14891/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (10429/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (14891/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (10429/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (14891/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (10429/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (14891/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (10429/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (10429/100000 : ℝ) ^ (2067/512 : ℝ) ≤ (10877729849317667/100000000000000000000 : ℝ) := by
    have hpowers : (10429/100000 : ℝ)^2067 ≤ (10877729849317667/100000000000000000000 : ℝ)^512 := by
      have hnat : (10429 : ℕ)^2067*100000000000000000000^512 ≤ 10877729849317667^512*100000^2067 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10429 100000 10877729849317667 100000000000000000000 2067 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (10429/100000 : ℝ)) (X := (10877729849317667/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hpowhi : (14891/100000 : ℝ) ^ (2067/512 : ℝ) ≤ (22907261856999971/50000000000000000000 : ℝ) := by
    have hpowers : (14891/100000 : ℝ)^2067 ≤ (22907261856999971/50000000000000000000 : ℝ)^512 := by
      have hnat : (14891 : ℕ)^2067*50000000000000000000^512 ≤ 22907261856999971^512*100000^2067 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14891 100000 22907261856999971 50000000000000000000 2067 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14891/100000 : ℝ)) (X := (22907261856999971/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (50010877729849317667/50000000000000000000 : ℝ) ≤ (1000053884295893/1000000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (50010877729849317667/50000000000000000000 : ℝ)^512 ≤ (1000053884295893/1000000000000000 : ℝ)^2067 := by
      have hnat : (50010877729849317667 : ℕ)^512*1000000000000000^2067 ≤ 1000053884295893^2067*50000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50010877729849317667 50000000000000000000 1000053884295893 1000000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1000053884295893/1000000000000000 : ℝ)) (X := (50010877729849317667/50000000000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (100056692253563317609/100000000000000000000 : ℝ) ≤ (5000701989503223/5000000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (100056692253563317609/100000000000000000000 : ℝ)^512 ≤ (5000701989503223/5000000000000000 : ℝ)^2067 := by
      have hnat : (100056692253563317609 : ℕ)^512*5000000000000000^2067 ≤ 5000701989503223^2067*100000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100056692253563317609 100000000000000000000 5000701989503223 5000000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000701989503223/5000000000000000 : ℝ)) (X := (100056692253563317609/100000000000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (25022907261856999971/25000000000000000000 : ℝ) ≤ (5001134557526981/5000000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (25022907261856999971/25000000000000000000 : ℝ)^512 ≤ (5001134557526981/5000000000000000 : ℝ)^2067 := by
      have hnat : (25022907261856999971 : ℕ)^512*5000000000000000^2067 ≤ 5001134557526981^2067*25000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25022907261856999971 25000000000000000000 5001134557526981 5000000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5001134557526981/5000000000000000 : ℝ)) (X := (25022907261856999971/25000000000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(10877729849317667/100000000000000000000 : ℝ) ≤ ((11151089827400914233/11155000000000000000 : ℝ)+2*(216284011879/111550000000000 : ℝ)*(10429/100000 : ℝ))^(2067/512 : ℝ) := by
    rw [show (11151089827400914233/11155000000000000000 : ℝ)+2*(216284011879/111550000000000 : ℝ)*(10429/100000 : ℝ)=(1000053884295893/1000000000000000 : ℝ) by norm_num, show 1+2*(10877729849317667/100000000000000000000 : ℝ)=(50010877729849317667/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(22907261856999971/50000000000000000000 : ℝ)+(10877729849317667/100000000000000000000 : ℝ) ≤ ((11151089827400914233/11155000000000000000 : ℝ)+(216284011879/111550000000000 : ℝ)*((14891/100000 : ℝ)+(10429/100000 : ℝ)))^(2067/512 : ℝ) := by
    rw [show (11151089827400914233/11155000000000000000 : ℝ)+(216284011879/111550000000000 : ℝ)*((14891/100000 : ℝ)+(10429/100000 : ℝ))=(5000701989503223/5000000000000000 : ℝ) by norm_num, show 1+(22907261856999971/50000000000000000000 : ℝ)+(10877729849317667/100000000000000000000 : ℝ)=(100056692253563317609/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(22907261856999971/50000000000000000000 : ℝ) ≤ ((11151089827400914233/11155000000000000000 : ℝ)+2*(216284011879/111550000000000 : ℝ)*(14891/100000 : ℝ))^(2067/512 : ℝ) := by
    rw [show (11151089827400914233/11155000000000000000 : ℝ)+2*(216284011879/111550000000000 : ℝ)*(14891/100000 : ℝ)=(5001134557526981/5000000000000000 : ℝ) by norm_num, show 1+2*(22907261856999971/50000000000000000000 : ℝ)=(25022907261856999971/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (11151089827400914233/11155000000000000000 : ℝ)*(X 1 0+X 2 0)+(216284011879/111550000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (10429/100000 : ℝ)) (hi := (14891/100000 : ℝ)) (c := (11151089827400914233/11155000000000000000 : ℝ)) (alpha := (216284011879/111550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (11151089827400914233/11155000000000000000 : ℝ)*(X 0 1+X 2 1)+(216284011879/111550000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (10429/100000 : ℝ)) (hi := (14891/100000 : ℝ)) (c := (11151089827400914233/11155000000000000000 : ℝ)) (alpha := (216284011879/111550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (11151089827400914233/11155000000000000000 : ℝ)*(X 0 2+X 1 2)+(216284011879/111550000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (10429/100000 : ℝ)) (hi := (14891/100000 : ℝ)) (c := (11151089827400914233/11155000000000000000 : ℝ)) (alpha := (216284011879/111550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2197832417/10000000000 : ℝ)*X 0 0+(2702630057/5000000000 : ℝ)*X 0 1+(2627113563/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s4_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5347717011/10000000000 : ℝ)*X 1 0+(-1137321417/5000000000 : ℝ)*X 1 1+(5254227013/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s4_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((106954343/200000000 : ℝ)*X 2 0+(5254227031/10000000000 : ℝ)*X 2 1+(-18197141/80000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s4_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2186731609/5000000000 : ℝ)*X 0 0+(4227707333/10000000000 : ℝ)*X 0 1+(4524298639/10000000000 : ℝ)*X 0 2+(2186731609/5000000000 : ℝ)*X 1 0+(4227707333/10000000000 : ℝ)*X 1 1+(4524298639/10000000000 : ℝ)*X 1 2+(2186731609/5000000000 : ℝ)*X 2 0+(4227707333/10000000000 : ℝ)*X 2 1+(4524298639/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s4_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-274730083/1250000000 : ℝ)*X 0 0+(5254667911/10000000000 : ℝ)*X 0 1+(5404817279/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s4_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((165926469/312500000 : ℝ)*X 1 0+(-1062025979/5000000000 : ℝ)*X 1 1+(1080963467/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s4_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5309646869/10000000000 : ℝ)*X 2 0+(2702408617/5000000000 : ℝ)*X 2 1+(-1062026141/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s4_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((874695763/2000000000 : ℝ)*X 0 0+(2261716393/5000000000 : ℝ)*X 0 1+(4228576901/10000000000 : ℝ)*X 0 2+(874695763/2000000000 : ℝ)*X 1 0+(2261716393/5000000000 : ℝ)*X 1 1+(4228576901/10000000000 : ℝ)*X 1 2+(874695763/2000000000 : ℝ)*X 2 0+(2261716393/5000000000 : ℝ)*X 2 1+(4228576901/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s4_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (58333792366254028501047/5577500000000000000000000000 : ℝ) := by norm_num
    linear_combination (1799308231/100000000000000 : ℝ)*(base19) + (164413669/12500000000000 : ℝ)*(base23) + (350862723/100000000000000 : ℝ)*(lower2) + (11802183/5000000000000 : ℝ)*(upper3) + (56396349/100000000000000 : ℝ)*(upper5) + (4996408831122543/100000000000000 : ℝ)*(major0) + (4996408831122543/100000000000000 : ℝ)*(major1) + (4996408831122543/100000000000000 : ℝ)*(major2) + (3310551709711701/50000000000000 : ℝ)*(sp0) + (6621137681457417/100000000000000 : ℝ)*(sp1) + (827642270682037/12500000000000 : ℝ)*(sp2) + (1685828424176737/50000000000000 : ℝ)*(sp3) + (18030671123/50000000000000 : ℝ)*(sp4) + (10492250137/50000000000000 : ℝ)*(sp7) + (842919458213437/25000000000000 : ℝ)*(f.failure) + (413821217547853/6250000000000 : ℝ)*(f.sum) + (2002444734837/5577500000000000000000000000 : ℝ)*base65 + (3953345247484445481/1115500000000000000000000000000000 : ℝ)*base68 + (6241347192627445481/1115500000000000000000000000000000 : ℝ)*base70 + (8364595752736054519/1115500000000000000000000000000000 : ℝ)*base71 + (41435884181127/5577500000000000000000000000 : ℝ)*base73 + (4434507479780054519/1115500000000000000000000000000000 : ℝ)*base75 + (6729966306665445481/1115500000000000000000000000000000 : ℝ)*base78 + (1023255827064554519/1115500000000000000000000000000000 : ℝ)*base79 + (7807645636897/5577500000000000000000000000 : ℝ)*base81 + (17870993/2500000000000000000000 : ℝ)*base90 + (17870993/2500000000000000000000 : ℝ)*base92 + (17870993/2500000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (337100625734720729607872061/278875000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (283848981/25000000000000 : ℝ)*(base19) + (202741791/20000000000000 : ℝ)*(base23) + (16374493/20000000000000 : ℝ)*(lower4) + (31221021/50000000000000 : ℝ)*(upper5) + (2512879748183239/50000000000000 : ℝ)*(major0) + (2512879748183239/50000000000000 : ℝ)*(major1) + (2512879748183239/50000000000000 : ℝ)*(major2) + (918899603/100000000000000 : ℝ)*(sp0) + (19020780227/50000000000000 : ℝ)*(sp1) + (11940383373/50000000000000 : ℝ)*(sp2) + (10656054044109/160000000000 : ℝ)*(sp4) + (6659995519511351/100000000000000 : ℝ)*(sp5) + (1665002450498007/25000000000000 : ℝ)*(sp6) + (1695742127986151/50000000000000 : ℝ)*(sp7) + (1695742127986151/50000000000000 : ℝ)*(f.failure) + (6660034696467729/100000000000000 : ℝ)*(f.sum) + (98479845769921/11155000000000000000000000000 : ℝ)*base66 + (2968461516400490687/557750000000000000000000000000000 : ℝ)*base67 + (1185226581863990687/557750000000000000000000000000000 : ℝ)*base69 + (1063339183807759313/557750000000000000000000000000000 : ℝ)*base72 + (24611438676383/5577500000000000000000000000 : ℝ)*base74 + (4359115534249509313/557750000000000000000000000000000 : ℝ)*base76 + (431510741890259313/557750000000000000000000000000000 : ℝ)*base78 + (6727380855122259313/557750000000000000000000000000000 : ℝ)*base80 + (6387963115607/1394375000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (57775261/5000000000000000000000 : ℝ)*base89 + (57775261/5000000000000000000000 : ℝ)*base91 + (57775261/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1076_s4 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14891/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10429/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11043/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14241/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1076_s4 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1076_s5_0 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2198634499/10000000000 : ℝ)*x 0 + (5396710173/10000000000 : ℝ)*x 1 + (5262250891/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2198634499/10000000000 : ℝ)^8269 ≤ (13353185110521/100000000000000 : ℝ)^6221 := by
    have hnat : (2198634499 : ℕ)^8269*100000000000000^6221 ≤ 13353185110521^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2198634499 10000000000 13353185110521 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5396710173/10000000000 : ℝ)^8269 ≤ (8809960755001/20000000000000 : ℝ)^6221 := by
    have hnat : (5396710173 : ℕ)^8269*20000000000000^6221 ≤ 8809960755001^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5396710173 10000000000 8809960755001 20000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5262250891/10000000000 : ℝ)^8269 ≤ (8519402220199/20000000000000 : ℝ)^6221 := by
    have hnat : (5262250891 : ℕ)^8269*20000000000000^6221 ≤ 8519402220199^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5262250891 10000000000 8519402220199 20000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2198634499/10000000000 : ℝ), (5396710173/10000000000 : ℝ), (5262250891/10000000000 : ℝ)] ![(13353185110521/100000000000000 : ℝ), (8809960755001/20000000000000 : ℝ), (8519402220199/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2198634499/10000000000 : ℝ)|^8269 ≤ (13353185110521/100000000000000 : ℝ)^6221
        have hw : |(-2198634499/10000000000 : ℝ)|=(2198634499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5396710173/10000000000 : ℝ)|^8269 ≤ (8809960755001/20000000000000 : ℝ)^6221
        have hw : |(5396710173/10000000000 : ℝ)|=(5396710173/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5262250891/10000000000 : ℝ)|^8269 ≤ (8519402220199/20000000000000 : ℝ)^6221
        have hw : |(5262250891/10000000000 : ℝ)|=(5262250891/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s5_1 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5345585407/10000000000 : ℝ)*x 0 + (-283361147/1250000000 : ℝ)*x 1 + (1052450281/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5345585407/10000000000 : ℝ)^8269 ≤ (2718499688423/6250000000000 : ℝ)^6221 := by
    have hnat : (5345585407 : ℕ)^8269*6250000000000^6221 ≤ 2718499688423^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5345585407 10000000000 2718499688423 6250000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (283361147/1250000000 : ℝ)^8269 ≤ (1390698834961/10000000000000 : ℝ)^6221 := by
    have hnat : (283361147 : ℕ)^8269*10000000000000^6221 ≤ 1390698834961^6221*1250000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      283361147 1250000000 1390698834961 10000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1052450281/2000000000 : ℝ)^8269 ≤ (42597016631483/100000000000000 : ℝ)^6221 := by
    have hnat : (1052450281 : ℕ)^8269*100000000000000^6221 ≤ 42597016631483^6221*2000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1052450281 2000000000 42597016631483 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5345585407/10000000000 : ℝ), (-283361147/1250000000 : ℝ), (1052450281/2000000000 : ℝ)] ![(2718499688423/6250000000000 : ℝ), (1390698834961/10000000000000 : ℝ), (42597016631483/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5345585407/10000000000 : ℝ)|^8269 ≤ (2718499688423/6250000000000 : ℝ)^6221
        have hw : |(5345585407/10000000000 : ℝ)|=(5345585407/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-283361147/1250000000 : ℝ)|^8269 ≤ (1390698834961/10000000000000 : ℝ)^6221
        have hw : |(-283361147/1250000000 : ℝ)|=(283361147/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1052450281/2000000000 : ℝ)|^8269 ≤ (42597016631483/100000000000000 : ℝ)^6221
        have hw : |(1052450281/2000000000 : ℝ)|=(1052450281/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s5_2 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2672792609/5000000000 : ℝ)*x 0 + (2631125443/5000000000 : ℝ)*x 1 + (-2266890111/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2672792609/5000000000 : ℝ)^8269 ≤ (43495992970637/100000000000000 : ℝ)^6221 := by
    have hnat : (2672792609 : ℕ)^8269*100000000000000^6221 ≤ 43495992970637^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2672792609 5000000000 43495992970637 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2631125443/5000000000 : ℝ)^8269 ≤ (10649252761799/25000000000000 : ℝ)^6221 := by
    have hnat : (2631125443 : ℕ)^8269*25000000000000^6221 ≤ 10649252761799^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2631125443 5000000000 10649252761799 25000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2266890111/10000000000 : ℝ)^8269 ≤ (13906995974037/100000000000000 : ℝ)^6221 := by
    have hnat : (2266890111 : ℕ)^8269*100000000000000^6221 ≤ 13906995974037^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2266890111 10000000000 13906995974037 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2672792609/5000000000 : ℝ), (2631125443/5000000000 : ℝ), (-2266890111/10000000000 : ℝ)] ![(43495992970637/100000000000000 : ℝ), (10649252761799/25000000000000 : ℝ), (13906995974037/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2672792609/5000000000 : ℝ)|^8269 ≤ (43495992970637/100000000000000 : ℝ)^6221
        have hw : |(2672792609/5000000000 : ℝ)|=(2672792609/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2631125443/5000000000 : ℝ)|^8269 ≤ (10649252761799/25000000000000 : ℝ)^6221
        have hw : |(2631125443/5000000000 : ℝ)|=(2631125443/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2266890111/10000000000 : ℝ)|^8269 ≤ (13906995974037/100000000000000 : ℝ)^6221
        have hw : |(-2266890111/10000000000 : ℝ)|=(2266890111/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s5_3 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4373928513/10000000000 : ℝ)*x 0 + (2121959581/5000000000 : ℝ)*x 1 + (2253982409/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4373928513/10000000000 : ℝ)^8269 ≤ (8328828987237/25000000000000 : ℝ)^6221 := by
    have hnat : (4373928513 : ℕ)^8269*25000000000000^6221 ≤ 8328828987237^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4373928513 10000000000 8328828987237 25000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2121959581/5000000000 : ℝ)^8269 ≤ (8001386360351/25000000000000 : ℝ)^6221 := by
    have hnat : (2121959581 : ℕ)^8269*25000000000000^6221 ≤ 8001386360351^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2121959581 5000000000 8001386360351 25000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2253982409/5000000000 : ℝ)^8269 ≤ (1387165543951/4000000000000 : ℝ)^6221 := by
    have hnat : (2253982409 : ℕ)^8269*4000000000000^6221 ≤ 1387165543951^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2253982409 5000000000 1387165543951 4000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4373928513/10000000000 : ℝ), (2121959581/5000000000 : ℝ), (2253982409/5000000000 : ℝ)] ![(8328828987237/25000000000000 : ℝ), (8001386360351/25000000000000 : ℝ), (1387165543951/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4373928513/10000000000 : ℝ)|^8269 ≤ (8328828987237/25000000000000 : ℝ)^6221
        have hw : |(4373928513/10000000000 : ℝ)|=(4373928513/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2121959581/5000000000 : ℝ)|^8269 ≤ (8001386360351/25000000000000 : ℝ)^6221
        have hw : |(2121959581/5000000000 : ℝ)|=(2121959581/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2253982409/5000000000 : ℝ)|^8269 ≤ (1387165543951/4000000000000 : ℝ)^6221
        have hw : |(2253982409/5000000000 : ℝ)|=(2253982409/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s5_4 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-1099320011/5000000000 : ℝ)*x 0 + (263130021/500000000 : ℝ)*x 1 + (2698179709/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1099320011/5000000000 : ℝ)^8269 ≤ (13353229696657/100000000000000 : ℝ)^6221 := by
    have hnat : (1099320011 : ℕ)^8269*100000000000000^6221 ≤ 13353229696657^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1099320011 5000000000 13353229696657 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (263130021/500000000 : ℝ)^8269 ≤ (42600771971067/100000000000000 : ℝ)^6221 := by
    have hnat : (263130021 : ℕ)^8269*100000000000000^6221 ≤ 42600771971067^6221*500000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      263130021 500000000 42600771971067 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2698179709/5000000000 : ℝ)^8269 ≤ (22022999158657/50000000000000 : ℝ)^6221 := by
    have hnat : (2698179709 : ℕ)^8269*50000000000000^6221 ≤ 22022999158657^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2698179709 5000000000 22022999158657 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1099320011/5000000000 : ℝ), (263130021/500000000 : ℝ), (2698179709/5000000000 : ℝ)] ![(13353229696657/100000000000000 : ℝ), (42600771971067/100000000000000 : ℝ), (22022999158657/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1099320011/5000000000 : ℝ)|^8269 ≤ (13353229696657/100000000000000 : ℝ)^6221
        have hw : |(-1099320011/5000000000 : ℝ)|=(1099320011/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(263130021/500000000 : ℝ)|^8269 ≤ (42600771971067/100000000000000 : ℝ)^6221
        have hw : |(263130021/500000000 : ℝ)|=(263130021/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2698179709/5000000000 : ℝ)|^8269 ≤ (22022999158657/50000000000000 : ℝ)^6221
        have hw : |(2698179709/5000000000 : ℝ)|=(2698179709/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s5_5 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2655845863/5000000000 : ℝ)*x 0 + (-2132780923/10000000000 : ℝ)*x 1 + (674544929/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2655845863/5000000000 : ℝ)^8269 ≤ (43129800880089/100000000000000 : ℝ)^6221 := by
    have hnat : (2655845863 : ℕ)^8269*100000000000000^6221 ≤ 43129800880089^6221*5000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2655845863 5000000000 43129800880089 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2132780923/10000000000 : ℝ)^8269 ≤ (12824200632469/100000000000000 : ℝ)^6221 := by
    have hnat : (2132780923 : ℕ)^8269*100000000000000^6221 ≤ 12824200632469^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2132780923 10000000000 12824200632469 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (674544929/1250000000 : ℝ)^8269 ≤ (44045998469203/100000000000000 : ℝ)^6221 := by
    have hnat : (674544929 : ℕ)^8269*100000000000000^6221 ≤ 44045998469203^6221*1250000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      674544929 1250000000 44045998469203 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2655845863/5000000000 : ℝ), (-2132780923/10000000000 : ℝ), (674544929/1250000000 : ℝ)] ![(43129800880089/100000000000000 : ℝ), (12824200632469/100000000000000 : ℝ), (44045998469203/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2655845863/5000000000 : ℝ)|^8269 ≤ (43129800880089/100000000000000 : ℝ)^6221
        have hw : |(2655845863/5000000000 : ℝ)|=(2655845863/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2132780923/10000000000 : ℝ)|^8269 ≤ (12824200632469/100000000000000 : ℝ)^6221
        have hw : |(-2132780923/10000000000 : ℝ)|=(2132780923/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(674544929/1250000000 : ℝ)|^8269 ≤ (44045998469203/100000000000000 : ℝ)^6221
        have hw : |(674544929/1250000000 : ℝ)|=(674544929/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s5_6 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1327922933/2500000000 : ℝ)*x 0 + (5396359417/10000000000 : ℝ)*x 1 + (-266597617/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1327922933/2500000000 : ℝ)^8269 ≤ (43129800944847/100000000000000 : ℝ)^6221 := by
    have hnat : (1327922933 : ℕ)^8269*100000000000000^6221 ≤ 43129800944847^6221*2500000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1327922933 2500000000 43129800944847 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5396359417/10000000000 : ℝ)^8269 ≤ (8809199661293/20000000000000 : ℝ)^6221 := by
    have hnat : (5396359417 : ℕ)^8269*20000000000000^6221 ≤ 8809199661293^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5396359417 10000000000 8809199661293 20000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (266597617/1250000000 : ℝ)^8269 ≤ (1282420073637/10000000000000 : ℝ)^6221 := by
    have hnat : (266597617 : ℕ)^8269*10000000000000^6221 ≤ 1282420073637^6221*1250000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      266597617 1250000000 1282420073637 10000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1327922933/2500000000 : ℝ), (5396359417/10000000000 : ℝ), (-266597617/1250000000 : ℝ)] ![(43129800944847/100000000000000 : ℝ), (8809199661293/20000000000000 : ℝ), (1282420073637/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1327922933/2500000000 : ℝ)|^8269 ≤ (43129800944847/100000000000000 : ℝ)^6221
        have hw : |(1327922933/2500000000 : ℝ)|=(1327922933/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5396359417/10000000000 : ℝ)|^8269 ≤ (8809199661293/20000000000000 : ℝ)^6221
        have hw : |(5396359417/10000000000 : ℝ)|=(5396359417/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-266597617/1250000000 : ℝ)|^8269 ≤ (1282420073637/10000000000000 : ℝ)^6221
        have hw : |(-266597617/1250000000 : ℝ)|=(266597617/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1076_s5_7 (p : ℝ) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4373939489/10000000000 : ℝ)*x 0 + (4507278081/10000000000 : ℝ)*x 1 + (4244608559/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4373939489/10000000000 : ℝ)^8269 ≤ (16657713536661/50000000000000 : ℝ)^6221 := by
    have hnat : (4373939489 : ℕ)^8269*50000000000000^6221 ≤ 16657713536661^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4373939489 10000000000 16657713536661 50000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4507278081/10000000000 : ℝ)^8269 ≤ (34672116610009/100000000000000 : ℝ)^6221 := by
    have hnat : (4507278081 : ℕ)^8269*100000000000000^6221 ≤ 34672116610009^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4507278081 10000000000 34672116610009 100000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4244608559/10000000000 : ℝ)^8269 ≤ (6402491259729/20000000000000 : ℝ)^6221 := by
    have hnat : (4244608559 : ℕ)^8269*20000000000000^6221 ≤ 6402491259729^6221*10000000000^8269 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4244608559 10000000000 6402491259729 20000000000000 8269 6221 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8269/2048 : ℝ)) 8269 6221 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4373939489/10000000000 : ℝ), (4507278081/10000000000 : ℝ), (4244608559/10000000000 : ℝ)] ![(16657713536661/50000000000000 : ℝ), (34672116610009/100000000000000 : ℝ), (6402491259729/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4373939489/10000000000 : ℝ)|^8269 ≤ (16657713536661/50000000000000 : ℝ)^6221
        have hw : |(4373939489/10000000000 : ℝ)|=(4373939489/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4507278081/10000000000 : ℝ)|^8269 ≤ (34672116610009/100000000000000 : ℝ)^6221
        have hw : |(4507278081/10000000000 : ℝ)|=(4507278081/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4244608559/10000000000 : ℝ)|^8269 ≤ (6402491259729/20000000000000 : ℝ)^6221
        have hw : |(4244608559/10000000000 : ℝ)|=(4244608559/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1076_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14241/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11043/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (5607/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (7031/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (14241/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (11043/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (14241/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (11043/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (14241/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (11043/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (14241/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (11043/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (14241/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (11043/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (14241/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (11043/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (11043/100000 : ℝ) ^ (2067/512 : ℝ) ≤ (13703700172059951/100000000000000000000 : ℝ) := by
    have hpowers : (11043/100000 : ℝ)^2067 ≤ (13703700172059951/100000000000000000000 : ℝ)^512 := by
      have hnat : (11043 : ℕ)^2067*100000000000000000000^512 ≤ 13703700172059951^512*100000^2067 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        11043 100000 13703700172059951 100000000000000000000 2067 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (11043/100000 : ℝ)) (X := (13703700172059951/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hpowhi : (14241/100000 : ℝ) ^ (2067/512 : ℝ) ≤ (298909964236607/781250000000000000 : ℝ) := by
    have hpowers : (14241/100000 : ℝ)^2067 ≤ (298909964236607/781250000000000000 : ℝ)^512 := by
      have hnat : (14241 : ℕ)^2067*781250000000000000^512 ≤ 298909964236607^512*100000^2067 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        14241 100000 298909964236607 781250000000000000 2067 512 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (14241/100000 : ℝ)) (X := (298909964236607/781250000000000000 : ℝ)) (by norm_num) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner00 : (50013703700172059951/50000000000000000000 : ℝ) ≤ (10000678816765881/10000000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (50013703700172059951/50000000000000000000 : ℝ)^512 ≤ (10000678816765881/10000000000000000 : ℝ)^2067 := by
      have hnat : (50013703700172059951 : ℕ)^512*10000000000000000^2067 ≤ 10000678816765881^2067*50000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50013703700172059951 50000000000000000000 10000678816765881 10000000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000678816765881/10000000000000000 : ℝ)) (X := (50013703700172059951/50000000000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner10 : (100051964175594345647/100000000000000000000 : ℝ) ≤ (2000257382284157/2000000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (100051964175594345647/100000000000000000000 : ℝ)^512 ≤ (2000257382284157/2000000000000000 : ℝ)^2067 := by
      have hnat : (100051964175594345647 : ℕ)^512*2000000000000000^2067 ≤ 2000257382284157^2067*100000000000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100051964175594345647 100000000000000000000 2000257382284157 2000000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000257382284157/2000000000000000 : ℝ)) (X := (100051964175594345647/100000000000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have hcorner11 : (390923909964236607/390625000000000000 : ℝ) ≤ (10001895006075689/10000000000000000 : ℝ) ^ (2067/512 : ℝ) := by
    have hpowers : (390923909964236607/390625000000000000 : ℝ)^512 ≤ (10001895006075689/10000000000000000 : ℝ)^2067 := by
      have hnat : (390923909964236607 : ℕ)^512*10000000000000000^2067 ≤ 10001895006075689^2067*390625000000000000^512 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        390923909964236607 390625000000000000 10001895006075689 10000000000000000 512 2067 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001895006075689/10000000000000000 : ℝ)) (X := (390923909964236607/390625000000000000 : ℝ)) (by norm_num) 2067 512 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(13703700172059951/100000000000000000000 : ℝ) ≤ ((5328123412911512949/5330000000000000000 : ℝ)+2*(76011831863/39975000000000 : ℝ)*(11043/100000 : ℝ))^(2067/512 : ℝ) := by
    rw [show (5328123412911512949/5330000000000000000 : ℝ)+2*(76011831863/39975000000000 : ℝ)*(11043/100000 : ℝ)=(10000678816765881/10000000000000000 : ℝ) by norm_num, show 1+2*(13703700172059951/100000000000000000000 : ℝ)=(50013703700172059951/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(298909964236607/781250000000000000 : ℝ)+(13703700172059951/100000000000000000000 : ℝ) ≤ ((5328123412911512949/5330000000000000000 : ℝ)+(76011831863/39975000000000 : ℝ)*((14241/100000 : ℝ)+(11043/100000 : ℝ)))^(2067/512 : ℝ) := by
    rw [show (5328123412911512949/5330000000000000000 : ℝ)+(76011831863/39975000000000 : ℝ)*((14241/100000 : ℝ)+(11043/100000 : ℝ))=(2000257382284157/2000000000000000 : ℝ) by norm_num, show 1+(298909964236607/781250000000000000 : ℝ)+(13703700172059951/100000000000000000000 : ℝ)=(100051964175594345647/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(298909964236607/781250000000000000 : ℝ) ≤ ((5328123412911512949/5330000000000000000 : ℝ)+2*(76011831863/39975000000000 : ℝ)*(14241/100000 : ℝ))^(2067/512 : ℝ) := by
    rw [show (5328123412911512949/5330000000000000000 : ℝ)+2*(76011831863/39975000000000 : ℝ)*(14241/100000 : ℝ)=(10001895006075689/10000000000000000 : ℝ) by norm_num, show 1+2*(298909964236607/781250000000000000 : ℝ)=(390923909964236607/390625000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (5328123412911512949/5330000000000000000 : ℝ)*(X 1 0+X 2 0)+(76011831863/39975000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (11043/100000 : ℝ)) (hi := (14241/100000 : ℝ)) (c := (5328123412911512949/5330000000000000000 : ℝ)) (alpha := (76011831863/39975000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (5328123412911512949/5330000000000000000 : ℝ)*(X 0 1+X 2 1)+(76011831863/39975000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (11043/100000 : ℝ)) (hi := (14241/100000 : ℝ)) (c := (5328123412911512949/5330000000000000000 : ℝ)) (alpha := (76011831863/39975000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (5328123412911512949/5330000000000000000 : ℝ)*(X 0 2+X 1 2)+(76011831863/39975000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (2067/512 : ℝ)) (lo := (11043/100000 : ℝ)) (hi := (14241/100000 : ℝ)) (c := (5328123412911512949/5330000000000000000 : ℝ)) (alpha := (76011831863/39975000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2198634499/10000000000 : ℝ)*X 0 0+(5396710173/10000000000 : ℝ)*X 0 1+(5262250891/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5345585407/10000000000 : ℝ)*X 1 0+(-283361147/1250000000 : ℝ)*X 1 1+(1052450281/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s5_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2672792609/5000000000 : ℝ)*X 2 0+(2631125443/5000000000 : ℝ)*X 2 1+(-2266890111/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4373928513/10000000000 : ℝ)*X 0 0+(2121959581/5000000000 : ℝ)*X 0 1+(2253982409/5000000000 : ℝ)*X 0 2+(4373928513/10000000000 : ℝ)*X 1 0+(2121959581/5000000000 : ℝ)*X 1 1+(2253982409/5000000000 : ℝ)*X 1 2+(4373928513/10000000000 : ℝ)*X 2 0+(2121959581/5000000000 : ℝ)*X 2 1+(2253982409/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s5_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1099320011/5000000000 : ℝ)*X 0 0+(263130021/500000000 : ℝ)*X 0 1+(2698179709/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s5_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2655845863/5000000000 : ℝ)*X 1 0+(-2132780923/10000000000 : ℝ)*X 1 1+(674544929/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s5_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1327922933/2500000000 : ℝ)*X 2 0+(5396359417/10000000000 : ℝ)*X 2 1+(-266597617/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s5_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4373939489/10000000000 : ℝ)*X 0 0+(4507278081/10000000000 : ℝ)*X 0 1+(4244608559/10000000000 : ℝ)*X 0 2+(4373939489/10000000000 : ℝ)*X 1 0+(4507278081/10000000000 : ℝ)*X 1 1+(4244608559/10000000000 : ℝ)*X 1 2+(4373939489/10000000000 : ℝ)*X 2 0+(4507278081/10000000000 : ℝ)*X 2 1+(4244608559/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1076_s5_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (815212205154325445972016597/66625000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (4784463/312500000000 : ℝ)*(base19) + (1135963227/100000000000000 : ℝ)*(base23) + (619951129/100000000000000 : ℝ)*(upper3) + (857321/2500000000000 : ℝ)*(lower4) + (1403074379159417/25000000000000 : ℝ)*(major0) + (1403074379159417/25000000000000 : ℝ)*(major1) + (1403074379159417/25000000000000 : ℝ)*(major2) + (3718633136753177/50000000000000 : ℝ)*(sp0) + (1859325276929551/25000000000000 : ℝ)*(sp1) + (7437270548995737/100000000000000 : ℝ)*(sp2) + (1893626534680613/50000000000000 : ℝ)*(sp3) + (3636524001/10000000000000 : ℝ)*(sp4) + (154768937/500000000000 : ℝ)*(sp6) + (38917306721/100000000000000 : ℝ)*(sp7) + (1893645993333973/50000000000000 : ℝ)*(f.failure) + (1859325659686591/25000000000000 : ℝ)*(f.sum) + (34753695187859/7995000000000000000000000000 : ℝ)*base66 + (145503210845477801/399750000000000000000000000000000 : ℝ)*base68 + (2661693226983977801/399750000000000000000000000000000 : ℝ)*base70 + (2746817604575477801/399750000000000000000000000000000 : ℝ)*base72 + (35948783534519/7995000000000000000000000000 : ℝ)*base74 + (6066964012127477801/399750000000000000000000000000000 : ℝ)*base76 + (1446568143915977801/399750000000000000000000000000000 : ℝ)*base78 + (12220221928010477801/399750000000000000000000000000000 : ℝ)*base80 + (9566780598641/1998750000000000000000000000 : ℝ)*base82 + (15991497/5000000000000000000000 : ℝ)*base90 + (15991497/5000000000000000000000 : ℝ)*base92 + (15991497/5000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (21413690221080123388843393/5125000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (192819489/25000000000000 : ℝ)*(base19) + (828786091/100000000000000 : ℝ)*(base23) + (8639281/10000000000000 : ℝ)*(upper3) + (24495659/100000000000000 : ℝ)*(lower4) + (44775911/50000000000000 : ℝ)*(upper5) + (1410399651441053/25000000000000 : ℝ)*(major0) + (1410399651441053/25000000000000 : ℝ)*(major1) + (1410399651441053/25000000000000 : ℝ)*(major2) + (4162948791/20000000000000 : ℝ)*(sp1) + (21276666271/100000000000000 : ℝ)*(sp2) + (7476132117433581/100000000000000 : ℝ)*(sp4) + (7476110531411669/100000000000000 : ℝ)*(sp5) + (3738055005990609/50000000000000 : ℝ)*(sp6) + (1903532477409401/50000000000000 : ℝ)*(sp7) + (1903532477409401/50000000000000 : ℝ)*(f.failure) + (7476132117433581/100000000000000 : ℝ)*(f.sum) + (175709423977/153750000000000000000000000 : ℝ)*base65 + (321236234507706607/30750000000000000000000000000000 : ℝ)*base67 + (141633035707793393/30750000000000000000000000000000 : ℝ)*base70 + (200625231173543393/30750000000000000000000000000000 : ℝ)*base72 + (3726507336523/615000000000000000000000000 : ℝ)*base73 + (246487224348456607/30750000000000000000000000000000 : ℝ)*base75 + (59210538370206607/30750000000000000000000000000000 : ℝ)*base77 + (272503880753706607/30750000000000000000000000000000 : ℝ)*base79 + (1358412781787/615000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (3131011/5000000000000000000000 : ℝ)*base89 + (3131011/5000000000000000000000 : ℝ)*base91 + (3131011/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1076_s5 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14241/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11043/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5607/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7031/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1076_s5 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1076_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4177/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8761/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5607/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7031/50000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1076_s3 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1076_s4 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1076_s5 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4177/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8761/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5607/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7031/50000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1076_b1 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
