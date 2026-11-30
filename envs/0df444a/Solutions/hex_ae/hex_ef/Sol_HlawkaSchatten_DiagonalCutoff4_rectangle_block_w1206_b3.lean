-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1206_b3
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:05:28.855346+00:00
-- url     : https://prove2.me/submissions/49a9c6ff-ba04-4d7e-8893-b7cc3e2400dc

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
theorem support_rectangle_w1206_s9_0 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5344477123/10000000000 : ℝ)*x 0 + (164586303/312500000 : ℝ)*x 1 + (-2200067549/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5344477123/10000000000 : ℝ)^8399 ≤ (2729248846631/6250000000000 : ℝ)^6351 := by
    have hnat : (5344477123 : ℕ)^8399*6250000000000^6351 ≤ 2729248846631^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5344477123 10000000000 2729248846631 6250000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (164586303/312500000 : ℝ)^8399 ≤ (10707551438109/25000000000000 : ℝ)^6351 := by
    have hnat : (164586303 : ℕ)^8399*25000000000000^6351 ≤ 10707551438109^6351*312500000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      164586303 312500000 10707551438109 25000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2200067549/10000000000 : ℝ)^8399 ≤ (13501812689157/100000000000000 : ℝ)^6351 := by
    have hnat : (2200067549 : ℕ)^8399*100000000000000^6351 ≤ 13501812689157^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2200067549 10000000000 13501812689157 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5344477123/10000000000 : ℝ), (164586303/312500000 : ℝ), (-2200067549/10000000000 : ℝ)] ![(2729248846631/6250000000000 : ℝ), (10707551438109/25000000000000 : ℝ), (13501812689157/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5344477123/10000000000 : ℝ)|^8399 ≤ (2729248846631/6250000000000 : ℝ)^6351
        have hw : |(5344477123/10000000000 : ℝ)|=(5344477123/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(164586303/312500000 : ℝ)|^8399 ≤ (10707551438109/25000000000000 : ℝ)^6351
        have hw : |(164586303/312500000 : ℝ)|=(164586303/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2200067549/10000000000 : ℝ)|^8399 ≤ (13501812689157/100000000000000 : ℝ)^6351
        have hw : |(-2200067549/10000000000 : ℝ)|=(2200067549/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_s9_1 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (217786859/500000000 : ℝ)*x 0 + (846311843/2000000000 : ℝ)*x 1 + (4483484581/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (217786859/500000000 : ℝ)^8399 ≤ (33317336791247/100000000000000 : ℝ)^6351 := by
    have hnat : (217786859 : ℕ)^8399*100000000000000^6351 ≤ 33317336791247^6351*500000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      217786859 500000000 33317336791247 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (846311843/2000000000 : ℝ)^8399 ≤ (16033503397179/50000000000000 : ℝ)^6351 := by
    have hnat : (846311843 : ℕ)^8399*50000000000000^6351 ≤ 16033503397179^6351*2000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      846311843 2000000000 16033503397179 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4483484581/10000000000 : ℝ)^8399 ≤ (34615656402219/100000000000000 : ℝ)^6351 := by
    have hnat : (4483484581 : ℕ)^8399*100000000000000^6351 ≤ 34615656402219^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4483484581 10000000000 34615656402219 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(217786859/500000000 : ℝ), (846311843/2000000000 : ℝ), (4483484581/10000000000 : ℝ)] ![(33317336791247/100000000000000 : ℝ), (16033503397179/50000000000000 : ℝ), (34615656402219/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(217786859/500000000 : ℝ)|^8399 ≤ (33317336791247/100000000000000 : ℝ)^6351
        have hw : |(217786859/500000000 : ℝ)|=(217786859/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(846311843/2000000000 : ℝ)|^8399 ≤ (16033503397179/50000000000000 : ℝ)^6351
        have hw : |(846311843/2000000000 : ℝ)|=(846311843/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4483484581/10000000000 : ℝ)|^8399 ≤ (34615656402219/100000000000000 : ℝ)^6351
        have hw : |(4483484581/10000000000 : ℝ)|=(4483484581/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_s9_2 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2136657577/10000000000 : ℝ)*x 0 + (2633537989/5000000000 : ℝ)*x 1 + (2695751113/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2136657577/10000000000 : ℝ)^8399 ≤ (12989585259257/100000000000000 : ℝ)^6351 := by
    have hnat : (2136657577 : ℕ)^8399*100000000000000^6351 ≤ 12989585259257^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2136657577 10000000000 12989585259257 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2633537989/5000000000 : ℝ)^8399 ≤ (21416792872121/50000000000000 : ℝ)^6351 := by
    have hnat : (2633537989 : ℕ)^8399*50000000000000^6351 ≤ 21416792872121^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2633537989 5000000000 21416792872121 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2695751113/5000000000 : ℝ)^8399 ≤ (44176828977857/100000000000000 : ℝ)^6351 := by
    have hnat : (2695751113 : ℕ)^8399*100000000000000^6351 ≤ 44176828977857^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2695751113 5000000000 44176828977857 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2136657577/10000000000 : ℝ), (2633537989/5000000000 : ℝ), (2695751113/5000000000 : ℝ)] ![(12989585259257/100000000000000 : ℝ), (21416792872121/50000000000000 : ℝ), (44176828977857/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2136657577/10000000000 : ℝ)|^8399 ≤ (12989585259257/100000000000000 : ℝ)^6351
        have hw : |(-2136657577/10000000000 : ℝ)|=(2136657577/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2633537989/5000000000 : ℝ)|^8399 ≤ (21416792872121/50000000000000 : ℝ)^6351
        have hw : |(2633537989/5000000000 : ℝ)|=(2633537989/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2695751113/5000000000 : ℝ)|^8399 ≤ (44176828977857/100000000000000 : ℝ)^6351
        have hw : |(2695751113/5000000000 : ℝ)|=(2695751113/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_s9_3 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2656323711/5000000000 : ℝ)*x 0 + (-129707921/625000000 : ℝ)*x 1 + (215660087/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2656323711/5000000000 : ℝ)^8399 ≤ (10831094402957/25000000000000 : ℝ)^6351 := by
    have hnat : (2656323711 : ℕ)^8399*25000000000000^6351 ≤ 10831094402957^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2656323711 5000000000 10831094402957 25000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (129707921/625000000 : ℝ)^8399 ≤ (3124698484113/25000000000000 : ℝ)^6351 := by
    have hnat : (129707921 : ℕ)^8399*25000000000000^6351 ≤ 3124698484113^6351*625000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      129707921 625000000 3124698484113 25000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (215660087/400000000 : ℝ)^8399 ≤ (44176828425219/100000000000000 : ℝ)^6351 := by
    have hnat : (215660087 : ℕ)^8399*100000000000000^6351 ≤ 44176828425219^6351*400000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      215660087 400000000 44176828425219 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2656323711/5000000000 : ℝ), (-129707921/625000000 : ℝ), (215660087/400000000 : ℝ)] ![(10831094402957/25000000000000 : ℝ), (3124698484113/25000000000000 : ℝ), (44176828425219/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2656323711/5000000000 : ℝ)|^8399 ≤ (10831094402957/25000000000000 : ℝ)^6351
        have hw : |(2656323711/5000000000 : ℝ)|=(2656323711/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-129707921/625000000 : ℝ)|^8399 ≤ (3124698484113/25000000000000 : ℝ)^6351
        have hw : |(-129707921/625000000 : ℝ)|=(129707921/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(215660087/400000000 : ℝ)|^8399 ≤ (44176828425219/100000000000000 : ℝ)^6351
        have hw : |(215660087/400000000 : ℝ)|=(215660087/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_s9_4 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2656323887/5000000000 : ℝ)*x 0 + (5391502249/10000000000 : ℝ)*x 1 + (-2075326161/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2656323887/5000000000 : ℝ)^8399 ≤ (43324381408031/100000000000000 : ℝ)^6351 := by
    have hnat : (2656323887 : ℕ)^8399*100000000000000^6351 ≤ 43324381408031^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2656323887 5000000000 43324381408031 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5391502249/10000000000 : ℝ)^8399 ≤ (22088414613543/50000000000000 : ℝ)^6351 := by
    have hnat : (5391502249 : ℕ)^8399*50000000000000^6351 ≤ 22088414613543^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5391502249 10000000000 22088414613543 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2075326161/10000000000 : ℝ)^8399 ≤ (6249394678387/50000000000000 : ℝ)^6351 := by
    have hnat : (2075326161 : ℕ)^8399*50000000000000^6351 ≤ 6249394678387^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2075326161 10000000000 6249394678387 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2656323887/5000000000 : ℝ), (5391502249/10000000000 : ℝ), (-2075326161/10000000000 : ℝ)] ![(43324381408031/100000000000000 : ℝ), (22088414613543/50000000000000 : ℝ), (6249394678387/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2656323887/5000000000 : ℝ)|^8399 ≤ (43324381408031/100000000000000 : ℝ)^6351
        have hw : |(2656323887/5000000000 : ℝ)|=(2656323887/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5391502249/10000000000 : ℝ)|^8399 ≤ (22088414613543/50000000000000 : ℝ)^6351
        have hw : |(5391502249/10000000000 : ℝ)|=(5391502249/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2075326161/10000000000 : ℝ)|^8399 ≤ (6249394678387/50000000000000 : ℝ)^6351
        have hw : |(-2075326161/10000000000 : ℝ)|=(2075326161/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_s9_5 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4355746403/10000000000 : ℝ)*x 0 + (2241425233/5000000000 : ℝ)*x 1 + (4232195927/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4355746403/10000000000 : ℝ)^8399 ≤ (1665871504399/5000000000000 : ℝ)^6351 := by
    have hnat : (4355746403 : ℕ)^8399*5000000000000^6351 ≤ 1665871504399^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4355746403 10000000000 1665871504399 5000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2241425233/5000000000 : ℝ)^8399 ≤ (3460918198799/10000000000000 : ℝ)^6351 := by
    have hnat : (2241425233 : ℕ)^8399*10000000000000^6351 ≤ 3460918198799^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2241425233 5000000000 3460918198799 10000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4232195927/10000000000 : ℝ)^8399 ≤ (4009173489531/12500000000000 : ℝ)^6351 := by
    have hnat : (4232195927 : ℕ)^8399*12500000000000^6351 ≤ 4009173489531^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4232195927 10000000000 4009173489531 12500000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4355746403/10000000000 : ℝ), (2241425233/5000000000 : ℝ), (4232195927/10000000000 : ℝ)] ![(1665871504399/5000000000000 : ℝ), (3460918198799/10000000000000 : ℝ), (4009173489531/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4355746403/10000000000 : ℝ)|^8399 ≤ (1665871504399/5000000000000 : ℝ)^6351
        have hw : |(4355746403/10000000000 : ℝ)|=(4355746403/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2241425233/5000000000 : ℝ)|^8399 ≤ (3460918198799/10000000000000 : ℝ)^6351
        have hw : |(2241425233/5000000000 : ℝ)|=(2241425233/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4232195927/10000000000 : ℝ)|^8399 ≤ (4009173489531/12500000000000 : ℝ)^6351
        have hw : |(4232195927/10000000000 : ℝ)|=(4232195927/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_s9_6 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-35064023/5000000000 : ℝ)*x 0 + (5691137401/10000000000 : ℝ)*x 1 + (3067440921/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (35064023/5000000000 : ℝ)^8399 ≤ (141663775173/100000000000000 : ℝ)^6351 := by
    have hnat : (35064023 : ℕ)^8399*100000000000000^6351 ≤ 141663775173^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      35064023 5000000000 141663775173 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5691137401/10000000000 : ℝ)^8399 ≤ (593155274959/1250000000000 : ℝ)^6351 := by
    have hnat : (5691137401 : ℕ)^8399*1250000000000^6351 ≤ 593155274959^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5691137401 10000000000 593155274959 1250000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3067440921/5000000000 : ℝ)^8399 ≤ (5240591422119/10000000000000 : ℝ)^6351 := by
    have hnat : (3067440921 : ℕ)^8399*10000000000000^6351 ≤ 5240591422119^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3067440921 5000000000 5240591422119 10000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-35064023/5000000000 : ℝ), (5691137401/10000000000 : ℝ), (3067440921/5000000000 : ℝ)] ![(141663775173/100000000000000 : ℝ), (593155274959/1250000000000 : ℝ), (5240591422119/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-35064023/5000000000 : ℝ)|^8399 ≤ (141663775173/100000000000000 : ℝ)^6351
        have hw : |(-35064023/5000000000 : ℝ)|=(35064023/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5691137401/10000000000 : ℝ)|^8399 ≤ (593155274959/1250000000000 : ℝ)^6351
        have hw : |(5691137401/10000000000 : ℝ)|=(5691137401/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3067440921/5000000000 : ℝ)|^8399 ≤ (5240591422119/10000000000000 : ℝ)^6351
        have hw : |(3067440921/5000000000 : ℝ)|=(3067440921/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1206_s9 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37680987/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2817/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2287/20000 : ℝ)*pair X i i ≤ pair X i h) :
    (2287/20000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (3521/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2817/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2287/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2817/20000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2287/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2817/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2287/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2817/20000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2287/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2817/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2287/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2817/20000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2287/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2287/20000 : ℝ) ^ (4199/1024 : ℝ) ≤ (13747270490981701/100000000000000000000 : ℝ) := by
    have hpowers : (2287/20000 : ℝ)^4199 ≤ (13747270490981701/100000000000000000000 : ℝ)^1024 := by
      have hnat : (2287 : ℕ)^4199*100000000000000000000^1024 ≤ 13747270490981701^1024*20000^4199 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2287 20000 13747270490981701 100000000000000000000 4199 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2287/20000 : ℝ)) (X := (13747270490981701/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (2817/20000 : ℝ) ^ (4199/1024 : ℝ) ≤ (32315011524186993/100000000000000000000 : ℝ) := by
    have hpowers : (2817/20000 : ℝ)^4199 ≤ (32315011524186993/100000000000000000000 : ℝ)^1024 := by
      have hnat : (2817 : ℕ)^4199*100000000000000000000^1024 ≤ 32315011524186993^1024*20000^4199 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2817 20000 32315011524186993 100000000000000000000 4199 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2817/20000 : ℝ)) (X := (32315011524186993/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50013747270490981701/50000000000000000000 : ℝ) ≤ (10000670433052013/10000000000000000 : ℝ) ^ (4199/1024 : ℝ) := by
    have hpowers : (50013747270490981701/50000000000000000000 : ℝ)^1024 ≤ (10000670433052013/10000000000000000 : ℝ)^4199 := by
      have hnat : (50013747270490981701 : ℕ)^1024*10000000000000000^4199 ≤ 10000670433052013^4199*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50013747270490981701 50000000000000000000 10000670433052013 10000000000000000 1024 4199 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000670433052013/10000000000000000 : ℝ)) (X := (50013747270490981701/50000000000000000000 : ℝ)) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (50023031141007584347/50000000000000000000 : ℝ) ≤ (10001123114191991/10000000000000000 : ℝ) ^ (4199/1024 : ℝ) := by
    have hpowers : (50023031141007584347/50000000000000000000 : ℝ)^1024 ≤ (10001123114191991/10000000000000000 : ℝ)^4199 := by
      have hnat : (50023031141007584347 : ℕ)^1024*10000000000000000^4199 ≤ 10001123114191991^4199*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50023031141007584347 50000000000000000000 10001123114191991 10000000000000000 1024 4199 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001123114191991/10000000000000000 : ℝ)) (X := (50023031141007584347/50000000000000000000 : ℝ)) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (50032315011524186993/50000000000000000000 : ℝ) ≤ (10001575795331969/10000000000000000 : ℝ) ^ (4199/1024 : ℝ) := by
    have hpowers : (50032315011524186993/50000000000000000000 : ℝ)^1024 ≤ (10001575795331969/10000000000000000 : ℝ)^4199 := by
      have hnat : (50032315011524186993 : ℕ)^1024*10000000000000000^4199 ≤ 10001575795331969^4199*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50032315011524186993 50000000000000000000 10001575795331969 10000000000000000 1024 4199 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001575795331969/10000000000000000 : ℝ)) (X := (50032315011524186993/50000000000000000000 : ℝ)) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(13747270490981701/100000000000000000000 : ℝ) ≤ ((2649142382991653759/2650000000000000000 : ℝ)+2*(226340569989/132500000000000 : ℝ)*(2287/20000 : ℝ))^(4199/1024 : ℝ) := by
    rw [show (2649142382991653759/2650000000000000000 : ℝ)+2*(226340569989/132500000000000 : ℝ)*(2287/20000 : ℝ)=(10000670433052013/10000000000000000 : ℝ) by norm_num, show 1+2*(13747270490981701/100000000000000000000 : ℝ)=(50013747270490981701/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(32315011524186993/100000000000000000000 : ℝ)+(13747270490981701/100000000000000000000 : ℝ) ≤ ((2649142382991653759/2650000000000000000 : ℝ)+(226340569989/132500000000000 : ℝ)*((2817/20000 : ℝ)+(2287/20000 : ℝ)))^(4199/1024 : ℝ) := by
    rw [show (2649142382991653759/2650000000000000000 : ℝ)+(226340569989/132500000000000 : ℝ)*((2817/20000 : ℝ)+(2287/20000 : ℝ))=(10001123114191991/10000000000000000 : ℝ) by norm_num, show 1+(32315011524186993/100000000000000000000 : ℝ)+(13747270490981701/100000000000000000000 : ℝ)=(50023031141007584347/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(32315011524186993/100000000000000000000 : ℝ) ≤ ((2649142382991653759/2650000000000000000 : ℝ)+2*(226340569989/132500000000000 : ℝ)*(2817/20000 : ℝ))^(4199/1024 : ℝ) := by
    rw [show (2649142382991653759/2650000000000000000 : ℝ)+2*(226340569989/132500000000000 : ℝ)*(2817/20000 : ℝ)=(10001575795331969/10000000000000000 : ℝ) by norm_num, show 1+2*(32315011524186993/100000000000000000000 : ℝ)=(50032315011524186993/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (2649142382991653759/2650000000000000000 : ℝ)*(X 1 0+X 2 0)+(226340569989/132500000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4199/1024 : ℝ)) (lo := (2287/20000 : ℝ)) (hi := (2817/20000 : ℝ)) (c := (2649142382991653759/2650000000000000000 : ℝ)) (alpha := (226340569989/132500000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (2649142382991653759/2650000000000000000 : ℝ)*(X 0 1+X 2 1)+(226340569989/132500000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4199/1024 : ℝ)) (lo := (2287/20000 : ℝ)) (hi := (2817/20000 : ℝ)) (c := (2649142382991653759/2650000000000000000 : ℝ)) (alpha := (226340569989/132500000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (2649142382991653759/2650000000000000000 : ℝ)*(X 0 2+X 1 2)+(226340569989/132500000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4199/1024 : ℝ)) (lo := (2287/20000 : ℝ)) (hi := (2817/20000 : ℝ)) (c := (2649142382991653759/2650000000000000000 : ℝ)) (alpha := (226340569989/132500000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((5344477123/10000000000 : ℝ)*X 2 0+(164586303/312500000 : ℝ)*X 2 1+(-2200067549/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_s9_0 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((217786859/500000000 : ℝ)*X 0 0+(846311843/2000000000 : ℝ)*X 0 1+(4483484581/10000000000 : ℝ)*X 0 2+(217786859/500000000 : ℝ)*X 1 0+(846311843/2000000000 : ℝ)*X 1 1+(4483484581/10000000000 : ℝ)*X 1 2+(217786859/500000000 : ℝ)*X 2 0+(846311843/2000000000 : ℝ)*X 2 1+(4483484581/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_s9_1 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((-2136657577/10000000000 : ℝ)*X 0 0+(2633537989/5000000000 : ℝ)*X 0 1+(2695751113/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_s9_2 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2656323711/5000000000 : ℝ)*X 1 0+(-129707921/625000000 : ℝ)*X 1 1+(215660087/400000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_s9_3 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((2656323887/5000000000 : ℝ)*X 2 0+(5391502249/10000000000 : ℝ)*X 2 1+(-2075326161/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_s9_4 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((4355746403/10000000000 : ℝ)*X 0 0+(2241425233/5000000000 : ℝ)*X 0 1+(4232195927/10000000000 : ℝ)*X 0 2+(4355746403/10000000000 : ℝ)*X 1 0+(2241425233/5000000000 : ℝ)*X 1 1+(4232195927/10000000000 : ℝ)*X 1 2+(4355746403/10000000000 : ℝ)*X 2 0+(2241425233/5000000000 : ℝ)*X 2 1+(4232195927/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_s9_5 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((-35064023/5000000000 : ℝ)*X 0 0+(5691137401/10000000000 : ℝ)*X 0 1+(3067440921/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_s9_6 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (0 : ℝ) := by norm_num
    linear_combination (1 : ℝ)*(lower0) + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (29004576491150686351621941/13250000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (312850079/50000000000000 : ℝ)*(lower2) + (153418293/50000000000000 : ℝ)*(lower3) + (294031477/100000000000000 : ℝ)*(lower4) + (106689303/100000000000000 : ℝ)*(lower5) + (1202647809962567/20000000000000 : ℝ)*(major0) + (1202647809962567/20000000000000 : ℝ)*(major1) + (1202647809962567/20000000000000 : ℝ)*(major2) + (15322196499/100000000000000 : ℝ)*(sp0) + (3375635749/50000000000000 : ℝ)*(sp1) + (401845168198153/5000000000000 : ℝ)*(sp2) + (4018453470087863/50000000000000 : ℝ)*(sp3) + (8036891617979227/100000000000000 : ℝ)*(sp4) + (997391083802737/25000000000000 : ℝ)*(sp5) + (715242533/20000000000000 : ℝ)*(sp6) + (797914217296489/20000000000000 : ℝ)*(f.failure) + (4018453470087863/50000000000000 : ℝ)*(f.sum) + (2347808801287/1325000000000000000000000000 : ℝ)*base66 + (1386708317551099353/53000000000000000000000000000000 : ℝ)*base67 + (935134037178099353/53000000000000000000000000000000 : ℝ)*base69 + (1083694921717900647/53000000000000000000000000000000 : ℝ)*base72 + (2528986688387/1325000000000000000000000000 : ℝ)*base74 + (203707348498099353/53000000000000000000000000000000 : ℝ)*base75 + (360284529023099353/53000000000000000000000000000000 : ℝ)*base77 + (71909361005099353/53000000000000000000000000000000 : ℝ)*base79 + (7255748140937/1325000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (2154643/500000000000000000000 : ℝ)*base89 + (2154643/500000000000000000000 : ℝ)*base91 + (2154643/500000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
theorem rectangle_w1206_s9 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37680987/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2817/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2287/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2287/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3521/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1206_s9 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1206_box_0 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-31434929/156250000 : ℝ)*x 0 + (537537807/1000000000 : ℝ)*x 1 + (5375377849/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (31434929/156250000 : ℝ)^8399 ≤ (11995619510283/100000000000000 : ℝ)^6351 := by
    have hnat : (31434929 : ℕ)^8399*100000000000000^6351 ≤ 11995619510283^6351*156250000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      31434929 156250000 11995619510283 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (537537807/1000000000 : ℝ)^8399 ≤ (44002191439163/100000000000000 : ℝ)^6351 := by
    have hnat : (537537807 : ℕ)^8399*100000000000000^6351 ≤ 44002191439163^6351*1000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      537537807 1000000000 44002191439163 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5375377849/10000000000 : ℝ)^8399 ≤ (5500273630839/12500000000000 : ℝ)^6351 := by
    have hnat : (5375377849 : ℕ)^8399*12500000000000^6351 ≤ 5500273630839^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5375377849 10000000000 5500273630839 12500000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-31434929/156250000 : ℝ), (537537807/1000000000 : ℝ), (5375377849/10000000000 : ℝ)] ![(11995619510283/100000000000000 : ℝ), (44002191439163/100000000000000 : ℝ), (5500273630839/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-31434929/156250000 : ℝ)|^8399 ≤ (11995619510283/100000000000000 : ℝ)^6351
        have hw : |(-31434929/156250000 : ℝ)|=(31434929/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(537537807/1000000000 : ℝ)|^8399 ≤ (44002191439163/100000000000000 : ℝ)^6351
        have hw : |(537537807/1000000000 : ℝ)|=(537537807/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5375377849/10000000000 : ℝ)|^8399 ≤ (5500273630839/12500000000000 : ℝ)^6351
        have hw : |(5375377849/10000000000 : ℝ)|=(5375377849/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_1 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5296530803/10000000000 : ℝ)*x 0 + (-2118918729/10000000000 : ℝ)*x 1 + (5375377951/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5296530803/10000000000 : ℝ)^8399 ≤ (21575325145303/50000000000000 : ℝ)^6351 := by
    have hnat : (5296530803 : ℕ)^8399*50000000000000^6351 ≤ 21575325145303^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5296530803 10000000000 21575325145303 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2118918729/10000000000 : ℝ)^8399 ≤ (6423579771781/50000000000000 : ℝ)^6351 := by
    have hnat : (2118918729 : ℕ)^8399*50000000000000^6351 ≤ 6423579771781^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2118918729 10000000000 6423579771781 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5375377951/10000000000 : ℝ)^8399 ≤ (1100054753773/2500000000000 : ℝ)^6351 := by
    have hnat : (5375377951 : ℕ)^8399*2500000000000^6351 ≤ 1100054753773^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5375377951 10000000000 1100054753773 2500000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5296530803/10000000000 : ℝ), (-2118918729/10000000000 : ℝ), (5375377951/10000000000 : ℝ)] ![(21575325145303/50000000000000 : ℝ), (6423579771781/50000000000000 : ℝ), (1100054753773/2500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5296530803/10000000000 : ℝ)|^8399 ≤ (21575325145303/50000000000000 : ℝ)^6351
        have hw : |(5296530803/10000000000 : ℝ)|=(5296530803/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2118918729/10000000000 : ℝ)|^8399 ≤ (6423579771781/50000000000000 : ℝ)^6351
        have hw : |(-2118918729/10000000000 : ℝ)|=(2118918729/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5375377951/10000000000 : ℝ)|^8399 ≤ (1100054753773/2500000000000 : ℝ)^6351
        have hw : |(5375377951/10000000000 : ℝ)|=(5375377951/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_2 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2648265253/5000000000 : ℝ)*x 0 + (2687689017/5000000000 : ℝ)*x 1 + (-423783803/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2648265253/5000000000 : ℝ)^8399 ≤ (5393830886337/12500000000000 : ℝ)^6351 := by
    have hnat : (2648265253 : ℕ)^8399*12500000000000^6351 ≤ 5393830886337^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2648265253 5000000000 5393830886337 12500000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2687689017/5000000000 : ℝ)^8399 ≤ (44002191049443/100000000000000 : ℝ)^6351 := by
    have hnat : (2687689017 : ℕ)^8399*100000000000000^6351 ≤ 44002191049443^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2687689017 5000000000 44002191049443 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (423783803/2000000000 : ℝ)^8399 ≤ (6423580918387/50000000000000 : ℝ)^6351 := by
    have hnat : (423783803 : ℕ)^8399*50000000000000^6351 ≤ 6423580918387^6351*2000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      423783803 2000000000 6423580918387 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2648265253/5000000000 : ℝ), (2687689017/5000000000 : ℝ), (-423783803/2000000000 : ℝ)] ![(5393830886337/12500000000000 : ℝ), (44002191049443/100000000000000 : ℝ), (6423580918387/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2648265253/5000000000 : ℝ)|^8399 ≤ (5393830886337/12500000000000 : ℝ)^6351
        have hw : |(2648265253/5000000000 : ℝ)|=(2648265253/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2687689017/5000000000 : ℝ)|^8399 ≤ (44002191049443/100000000000000 : ℝ)^6351
        have hw : |(2687689017/5000000000 : ℝ)|=(2687689017/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-423783803/2000000000 : ℝ)|^8399 ≤ (6423580918387/50000000000000 : ℝ)^6351
        have hw : |(-423783803/2000000000 : ℝ)|=(423783803/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_3 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (89252323/200000000 : ℝ)*x 0 + (2152180783/5000000000 : ℝ)*x 1 + (4304361461/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (89252323/200000000 : ℝ)^8399 ≤ (34402741643233/100000000000000 : ℝ)^6351 := by
    have hnat : (89252323 : ℕ)^8399*100000000000000^6351 ≤ 34402741643233^6351*200000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      89252323 200000000 34402741643233 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2152180783/5000000000 : ℝ)^8399 ≤ (32798629700381/100000000000000 : ℝ)^6351 := by
    have hnat : (2152180783 : ℕ)^8399*100000000000000^6351 ≤ 32798629700381^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2152180783 5000000000 32798629700381 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4304361461/10000000000 : ℝ)^8399 ≤ (32798628642293/100000000000000 : ℝ)^6351 := by
    have hnat : (4304361461 : ℕ)^8399*100000000000000^6351 ≤ 32798628642293^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4304361461 10000000000 32798628642293 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(89252323/200000000 : ℝ), (2152180783/5000000000 : ℝ), (4304361461/10000000000 : ℝ)] ![(34402741643233/100000000000000 : ℝ), (32798629700381/100000000000000 : ℝ), (32798628642293/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(89252323/200000000 : ℝ)|^8399 ≤ (34402741643233/100000000000000 : ℝ)^6351
        have hw : |(89252323/200000000 : ℝ)|=(89252323/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2152180783/5000000000 : ℝ)|^8399 ≤ (32798629700381/100000000000000 : ℝ)^6351
        have hw : |(2152180783/5000000000 : ℝ)|=(2152180783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4304361461/10000000000 : ℝ)|^8399 ≤ (32798628642293/100000000000000 : ℝ)^6351
        have hw : |(4304361461/10000000000 : ℝ)|=(4304361461/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_4 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2262858601/10000000000 : ℝ)*x 0 + (2640952427/5000000000 : ℝ)*x 1 + (5281901851/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2262858601/10000000000 : ℝ)^8399 ≤ (2802750884417/20000000000000 : ℝ)^6351 := by
    have hnat : (2262858601 : ℕ)^8399*20000000000000^6351 ≤ 2802750884417^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2262858601 10000000000 2802750884417 20000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2640952427/5000000000 : ℝ)^8399 ≤ (42993138946153/100000000000000 : ℝ)^6351 := by
    have hnat : (2640952427 : ℕ)^8399*100000000000000^6351 ≤ 42993138946153^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2640952427 5000000000 42993138946153 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5281901851/10000000000 : ℝ)^8399 ≤ (10748276655087/25000000000000 : ℝ)^6351 := by
    have hnat : (5281901851 : ℕ)^8399*25000000000000^6351 ≤ 10748276655087^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5281901851 10000000000 10748276655087 25000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2262858601/10000000000 : ℝ), (2640952427/5000000000 : ℝ), (5281901851/10000000000 : ℝ)] ![(2802750884417/20000000000000 : ℝ), (42993138946153/100000000000000 : ℝ), (10748276655087/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2262858601/10000000000 : ℝ)|^8399 ≤ (2802750884417/20000000000000 : ℝ)^6351
        have hw : |(-2262858601/10000000000 : ℝ)|=(2262858601/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2640952427/5000000000 : ℝ)|^8399 ≤ (42993138946153/100000000000000 : ℝ)^6351
        have hw : |(2640952427/5000000000 : ℝ)|=(2640952427/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5281901851/10000000000 : ℝ)|^8399 ≤ (10748276655087/25000000000000 : ℝ)^6351
        have hw : |(5281901851/10000000000 : ℝ)|=(5281901851/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_5 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2681237769/5000000000 : ℝ)*x 0 + (-2155873637/10000000000 : ℝ)*x 1 + (5281903967/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2681237769/5000000000 : ℝ)^8399 ≤ (43862568266051/100000000000000 : ℝ)^6351 := by
    have hnat : (2681237769 : ℕ)^8399*100000000000000^6351 ≤ 43862568266051^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2681237769 5000000000 43862568266051 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2155873637/10000000000 : ℝ)^8399 ≤ (13144302317241/100000000000000 : ℝ)^6351 := by
    have hnat : (2155873637 : ℕ)^8399*100000000000000^6351 ≤ 13144302317241^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2155873637 10000000000 13144302317241 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5281903967/10000000000 : ℝ)^8399 ≤ (42993129398037/100000000000000 : ℝ)^6351 := by
    have hnat : (5281903967 : ℕ)^8399*100000000000000^6351 ≤ 42993129398037^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5281903967 10000000000 42993129398037 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2681237769/5000000000 : ℝ), (-2155873637/10000000000 : ℝ), (5281903967/10000000000 : ℝ)] ![(43862568266051/100000000000000 : ℝ), (13144302317241/100000000000000 : ℝ), (42993129398037/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2681237769/5000000000 : ℝ)|^8399 ≤ (43862568266051/100000000000000 : ℝ)^6351
        have hw : |(2681237769/5000000000 : ℝ)|=(2681237769/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2155873637/10000000000 : ℝ)|^8399 ≤ (13144302317241/100000000000000 : ℝ)^6351
        have hw : |(-2155873637/10000000000 : ℝ)|=(2155873637/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5281903967/10000000000 : ℝ)|^8399 ≤ (42993129398037/100000000000000 : ℝ)^6351
        have hw : |(5281903967/10000000000 : ℝ)|=(5281903967/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_6 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5362476271/10000000000 : ℝ)*x 0 + (2640951741/5000000000 : ℝ)*x 1 + (-1077936651/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5362476271/10000000000 : ℝ)^8399 ≤ (43862576195047/100000000000000 : ℝ)^6351 := by
    have hnat : (5362476271 : ℕ)^8399*100000000000000^6351 ≤ 43862576195047^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5362476271 10000000000 43862576195047 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2640951741/5000000000 : ℝ)^8399 ≤ (42993124177253/100000000000000 : ℝ)^6351 := by
    have hnat : (2640951741 : ℕ)^8399*100000000000000^6351 ≤ 42993124177253^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2640951741 5000000000 42993124177253 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1077936651/5000000000 : ℝ)^8399 ≤ (13144299616117/100000000000000 : ℝ)^6351 := by
    have hnat : (1077936651 : ℕ)^8399*100000000000000^6351 ≤ 13144299616117^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1077936651 5000000000 13144299616117 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5362476271/10000000000 : ℝ), (2640951741/5000000000 : ℝ), (-1077936651/5000000000 : ℝ)] ![(43862576195047/100000000000000 : ℝ), (42993124177253/100000000000000 : ℝ), (13144299616117/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5362476271/10000000000 : ℝ)|^8399 ≤ (43862576195047/100000000000000 : ℝ)^6351
        have hw : |(5362476271/10000000000 : ℝ)|=(5362476271/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2640951741/5000000000 : ℝ)|^8399 ≤ (42993124177253/100000000000000 : ℝ)^6351
        have hw : |(2640951741/5000000000 : ℝ)|=(2640951741/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1077936651/5000000000 : ℝ)|^8399 ≤ (13144299616117/100000000000000 : ℝ)^6351
        have hw : |(-1077936651/5000000000 : ℝ)|=(1077936651/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_7 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (849693869/2000000000 : ℝ)*x 0 + (68928353/156250000 : ℝ)*x 1 + (4411414533/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (849693869/2000000000 : ℝ)^8399 ≤ (16118292473607/50000000000000 : ℝ)^6351 := by
    have hnat : (849693869 : ℕ)^8399*50000000000000^6351 ≤ 16118292473607^6351*2000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      849693869 2000000000 16118292473607 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (68928353/156250000 : ℝ)^8399 ≤ (33881707817481/100000000000000 : ℝ)^6351 := by
    have hnat : (68928353 : ℕ)^8399*100000000000000^6351 ≤ 33881707817481^6351*156250000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      68928353 156250000 33881707817481 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4411414533/10000000000 : ℝ)^8399 ≤ (33881707218207/100000000000000 : ℝ)^6351 := by
    have hnat : (4411414533 : ℕ)^8399*100000000000000^6351 ≤ 33881707218207^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4411414533 10000000000 33881707218207 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(849693869/2000000000 : ℝ), (68928353/156250000 : ℝ), (4411414533/10000000000 : ℝ)] ![(16118292473607/50000000000000 : ℝ), (33881707817481/100000000000000 : ℝ), (33881707218207/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(849693869/2000000000 : ℝ)|^8399 ≤ (16118292473607/50000000000000 : ℝ)^6351
        have hw : |(849693869/2000000000 : ℝ)|=(849693869/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(68928353/156250000 : ℝ)|^8399 ≤ (33881707817481/100000000000000 : ℝ)^6351
        have hw : |(68928353/156250000 : ℝ)|=(68928353/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4411414533/10000000000 : ℝ)|^8399 ≤ (33881707218207/100000000000000 : ℝ)^6351
        have hw : |(4411414533/10000000000 : ℝ)|=(4411414533/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_8 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2210294781/10000000000 : ℝ)*x 0 + (5218211169/10000000000 : ℝ)*x 1 + (5384990027/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2210294781/10000000000 : ℝ)^8399 ≤ (21226373367/156250000000 : ℝ)^6351 := by
    have hnat : (2210294781 : ℕ)^8399*156250000000^6351 ≤ 21226373367^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2210294781 10000000000 21226373367 156250000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5218211169/10000000000 : ℝ)^8399 ≤ (42308844701213/100000000000000 : ℝ)^6351 := by
    have hnat : (5218211169 : ℕ)^8399*100000000000000^6351 ≤ 42308844701213^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5218211169 10000000000 42308844701213 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5384990027/10000000000 : ℝ)^8399 ≤ (22053138168701/50000000000000 : ℝ)^6351 := by
    have hnat : (5384990027 : ℕ)^8399*50000000000000^6351 ≤ 22053138168701^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5384990027 10000000000 22053138168701 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2210294781/10000000000 : ℝ), (5218211169/10000000000 : ℝ), (5384990027/10000000000 : ℝ)] ![(21226373367/156250000000 : ℝ), (42308844701213/100000000000000 : ℝ), (22053138168701/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2210294781/10000000000 : ℝ)|^8399 ≤ (21226373367/156250000000 : ℝ)^6351
        have hw : |(-2210294781/10000000000 : ℝ)|=(2210294781/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5218211169/10000000000 : ℝ)|^8399 ≤ (42308844701213/100000000000000 : ℝ)^6351
        have hw : |(5218211169/10000000000 : ℝ)|=(5218211169/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5384990027/10000000000 : ℝ)|^8399 ≤ (22053138168701/50000000000000 : ℝ)^6351
        have hw : |(5384990027/10000000000 : ℝ)|=(5384990027/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_9 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1057949237/2000000000 : ℝ)*x 0 + (-2115051143/10000000000 : ℝ)*x 1 + (1346247483/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1057949237/2000000000 : ℝ)^8399 ≤ (8615513437487/20000000000000 : ℝ)^6351 := by
    have hnat : (1057949237 : ℕ)^8399*20000000000000^6351 ≤ 8615513437487^6351*2000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1057949237 2000000000 8615513437487 20000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2115051143/10000000000 : ℝ)^8399 ≤ (801009843477/6250000000000 : ℝ)^6351 := by
    have hnat : (2115051143 : ℕ)^8399*6250000000000^6351 ≤ 801009843477^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2115051143 10000000000 801009843477 6250000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1346247483/2500000000 : ℝ)^8399 ≤ (2205313765419/5000000000000 : ℝ)^6351 := by
    have hnat : (1346247483 : ℕ)^8399*5000000000000^6351 ≤ 2205313765419^6351*2500000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1346247483 2500000000 2205313765419 5000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1057949237/2000000000 : ℝ), (-2115051143/10000000000 : ℝ), (1346247483/2500000000 : ℝ)] ![(8615513437487/20000000000000 : ℝ), (801009843477/6250000000000 : ℝ), (2205313765419/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1057949237/2000000000 : ℝ)|^8399 ≤ (8615513437487/20000000000000 : ℝ)^6351
        have hw : |(1057949237/2000000000 : ℝ)|=(1057949237/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2115051143/10000000000 : ℝ)|^8399 ≤ (801009843477/6250000000000 : ℝ)^6351
        have hw : |(-2115051143/10000000000 : ℝ)|=(2115051143/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1346247483/2500000000 : ℝ)|^8399 ≤ (2205313765419/5000000000000 : ℝ)^6351
        have hw : |(1346247483/2500000000 : ℝ)|=(1346247483/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_10 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (5289746211/10000000000 : ℝ)*x 0 + (5384990121/10000000000 : ℝ)*x 1 + (-528762713/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5289746211/10000000000 : ℝ)^8399 ≤ (21538783733723/50000000000000 : ℝ)^6351 := by
    have hnat : (5289746211 : ℕ)^8399*50000000000000^6351 ≤ 21538783733723^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5289746211 10000000000 21538783733723 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5384990121/10000000000 : ℝ)^8399 ≤ (5513284669449/12500000000000 : ℝ)^6351 := by
    have hnat : (5384990121 : ℕ)^8399*12500000000000^6351 ≤ 5513284669449^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5384990121 10000000000 5513284669449 12500000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (528762713/2500000000 : ℝ)^8399 ≤ (6408077581851/50000000000000 : ℝ)^6351 := by
    have hnat : (528762713 : ℕ)^8399*50000000000000^6351 ≤ 6408077581851^6351*2500000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      528762713 2500000000 6408077581851 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5289746211/10000000000 : ℝ), (5384990121/10000000000 : ℝ), (-528762713/2500000000 : ℝ)] ![(21538783733723/50000000000000 : ℝ), (5513284669449/12500000000000 : ℝ), (6408077581851/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5289746211/10000000000 : ℝ)|^8399 ≤ (21538783733723/50000000000000 : ℝ)^6351
        have hw : |(5289746211/10000000000 : ℝ)|=(5289746211/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5384990121/10000000000 : ℝ)|^8399 ≤ (5513284669449/12500000000000 : ℝ)^6351
        have hw : |(5384990121/10000000000 : ℝ)|=(5384990121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-528762713/2500000000 : ℝ)|^8399 ≤ (6408077581851/50000000000000 : ℝ)^6351
        have hw : |(-528762713/2500000000 : ℝ)|=(528762713/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_11 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (4484363963/10000000000 : ℝ)*x 0 + (171733879/400000000 : ℝ)*x 1 + (2146673591/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4484363963/10000000000 : ℝ)^8399 ≤ (34624635519923/100000000000000 : ℝ)^6351 := by
    have hnat : (4484363963 : ℕ)^8399*100000000000000^6351 ≤ 34624635519923^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4484363963 10000000000 34624635519923 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (171733879/400000000 : ℝ)^8399 ≤ (1307507247629/4000000000000 : ℝ)^6351 := by
    have hnat : (171733879 : ℕ)^8399*4000000000000^6351 ≤ 1307507247629^6351*400000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      171733879 400000000 1307507247629 4000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2146673591/5000000000 : ℝ)^8399 ≤ (32687683274947/100000000000000 : ℝ)^6351 := by
    have hnat : (2146673591 : ℕ)^8399*100000000000000^6351 ≤ 32687683274947^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2146673591 5000000000 32687683274947 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4484363963/10000000000 : ℝ), (171733879/400000000 : ℝ), (2146673591/5000000000 : ℝ)] ![(34624635519923/100000000000000 : ℝ), (1307507247629/4000000000000 : ℝ), (32687683274947/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4484363963/10000000000 : ℝ)|^8399 ≤ (34624635519923/100000000000000 : ℝ)^6351
        have hw : |(4484363963/10000000000 : ℝ)|=(4484363963/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(171733879/400000000 : ℝ)|^8399 ≤ (1307507247629/4000000000000 : ℝ)^6351
        have hw : |(171733879/400000000 : ℝ)|=(171733879/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2146673591/5000000000 : ℝ)|^8399 ≤ (32687683274947/100000000000000 : ℝ)^6351
        have hw : |(2146673591/5000000000 : ℝ)|=(2146673591/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_12 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (-2064679269/10000000000 : ℝ)*x 0 + (169932421/312500000 : ℝ)*x 1 + (5273838101/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2064679269/10000000000 : ℝ)^8399 ≤ (12414060742369/100000000000000 : ℝ)^6351 := by
    have hnat : (2064679269 : ℕ)^8399*100000000000000^6351 ≤ 12414060742369^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2064679269 10000000000 12414060742369 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (169932421/312500000 : ℝ)^8399 ≤ (44679613501779/100000000000000 : ℝ)^6351 := by
    have hnat : (169932421 : ℕ)^8399*100000000000000^6351 ≤ 44679613501779^6351*312500000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      169932421 312500000 44679613501779 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5273838101/10000000000 : ℝ)^8399 ≤ (21453162867999/50000000000000 : ℝ)^6351 := by
    have hnat : (5273838101 : ℕ)^8399*50000000000000^6351 ≤ 21453162867999^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5273838101 10000000000 21453162867999 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2064679269/10000000000 : ℝ), (169932421/312500000 : ℝ), (5273838101/10000000000 : ℝ)] ![(12414060742369/100000000000000 : ℝ), (44679613501779/100000000000000 : ℝ), (21453162867999/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2064679269/10000000000 : ℝ)|^8399 ≤ (12414060742369/100000000000000 : ℝ)^6351
        have hw : |(-2064679269/10000000000 : ℝ)|=(2064679269/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(169932421/312500000 : ℝ)|^8399 ≤ (44679613501779/100000000000000 : ℝ)^6351
        have hw : |(169932421/312500000 : ℝ)|=(169932421/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5273838101/10000000000 : ℝ)|^8399 ≤ (21453162867999/50000000000000 : ℝ)^6351
        have hw : |(5273838101/10000000000 : ℝ)|=(5273838101/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_13 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (2684081873/5000000000 : ℝ)*x 0 + (-1079503059/5000000000 : ℝ)*x 1 + (5273838051/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2684081873/5000000000 : ℝ)^8399 ≤ (43924109177337/100000000000000 : ℝ)^6351 := by
    have hnat : (2684081873 : ℕ)^8399*100000000000000^6351 ≤ 43924109177337^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2684081873 5000000000 43924109177337 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1079503059/5000000000 : ℝ)^8399 ≤ (1316956560389/10000000000000 : ℝ)^6351 := by
    have hnat : (1079503059 : ℕ)^8399*10000000000000^6351 ≤ 1316956560389^6351*5000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1079503059 5000000000 1316956560389 10000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5273838051/10000000000 : ℝ)^8399 ≤ (21453162599019/50000000000000 : ℝ)^6351 := by
    have hnat : (5273838051 : ℕ)^8399*50000000000000^6351 ≤ 21453162599019^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5273838051 10000000000 21453162599019 50000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2684081873/5000000000 : ℝ), (-1079503059/5000000000 : ℝ), (5273838051/10000000000 : ℝ)] ![(43924109177337/100000000000000 : ℝ), (1316956560389/10000000000000 : ℝ), (21453162599019/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2684081873/5000000000 : ℝ)|^8399 ≤ (43924109177337/100000000000000 : ℝ)^6351
        have hw : |(2684081873/5000000000 : ℝ)|=(2684081873/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1079503059/5000000000 : ℝ)|^8399 ≤ (1316956560389/10000000000000 : ℝ)^6351
        have hw : |(-1079503059/5000000000 : ℝ)|=(1079503059/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5273838051/10000000000 : ℝ)|^8399 ≤ (21453162599019/50000000000000 : ℝ)^6351
        have hw : |(5273838051/10000000000 : ℝ)|=(5273838051/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_14 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1073632811/2000000000 : ℝ)*x 0 + (1318459481/2500000000 : ℝ)*x 1 + (-2159005873/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1073632811/2000000000 : ℝ)^8399 ≤ (4392411252099/10000000000000 : ℝ)^6351 := by
    have hnat : (1073632811 : ℕ)^8399*10000000000000^6351 ≤ 4392411252099^6351*2000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1073632811 2000000000 4392411252099 10000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1318459481/2500000000 : ℝ)^8399 ≤ (2145316191581/5000000000000 : ℝ)^6351 := by
    have hnat : (1318459481 : ℕ)^8399*5000000000000^6351 ≤ 2145316191581^6351*2500000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1318459481 2500000000 2145316191581 5000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2159005873/10000000000 : ℝ)^8399 ≤ (13169563627517/100000000000000 : ℝ)^6351 := by
    have hnat : (2159005873 : ℕ)^8399*100000000000000^6351 ≤ 13169563627517^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2159005873 10000000000 13169563627517 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1073632811/2000000000 : ℝ), (1318459481/2500000000 : ℝ), (-2159005873/10000000000 : ℝ)] ![(4392411252099/10000000000000 : ℝ), (2145316191581/5000000000000 : ℝ), (13169563627517/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1073632811/2000000000 : ℝ)|^8399 ≤ (4392411252099/10000000000000 : ℝ)^6351
        have hw : |(1073632811/2000000000 : ℝ)|=(1073632811/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1318459481/2500000000 : ℝ)|^8399 ≤ (2145316191581/5000000000000 : ℝ)^6351
        have hw : |(1318459481/2500000000 : ℝ)|=(1318459481/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2159005873/10000000000 : ℝ)|^8399 ≤ (13169563627517/100000000000000 : ℝ)^6351
        have hw : |(-2159005873/10000000000 : ℝ)|=(2159005873/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1206_box_15 (p : ℝ) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (845951849/2000000000 : ℝ)*x 0 + (4420647441/10000000000 : ℝ)*x 1 + (552580839/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (845951849/2000000000 : ℝ)^8399 ≤ (32048969186253/100000000000000 : ℝ)^6351 := by
    have hnat : (845951849 : ℕ)^8399*100000000000000^6351 ≤ 32048969186253^6351*2000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      845951849 2000000000 32048969186253 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4420647441/10000000000 : ℝ)^8399 ≤ (33975519101397/100000000000000 : ℝ)^6351 := by
    have hnat : (4420647441 : ℕ)^8399*100000000000000^6351 ≤ 33975519101397^6351*10000000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4420647441 10000000000 33975519101397 100000000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (552580839/1250000000 : ℝ)^8399 ≤ (2123469480739/6250000000000 : ℝ)^6351 := by
    have hnat : (552580839 : ℕ)^8399*6250000000000^6351 ≤ 2123469480739^6351*1250000000^8399 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      552580839 1250000000 2123469480739 6250000000000 8399 6351 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8399/2048 : ℝ)) 8399 6351 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(845951849/2000000000 : ℝ), (4420647441/10000000000 : ℝ), (552580839/1250000000 : ℝ)] ![(32048969186253/100000000000000 : ℝ), (33975519101397/100000000000000 : ℝ), (2123469480739/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(845951849/2000000000 : ℝ)|^8399 ≤ (32048969186253/100000000000000 : ℝ)^6351
        have hw : |(845951849/2000000000 : ℝ)|=(845951849/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4420647441/10000000000 : ℝ)|^8399 ≤ (33975519101397/100000000000000 : ℝ)^6351
        have hw : |(4420647441/10000000000 : ℝ)|=(4420647441/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(552580839/1250000000 : ℝ)|^8399 ≤ (2123469480739/6250000000000 : ℝ)^6351
        have hw : |(552580839/1250000000 : ℝ)|=(552580839/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1206_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37680987/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3521/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2287/20000 : ℝ)*pair X i i ≤ pair X i h) :
    -(389/625 : ℝ) ≤ X 0 0 ∧ X 0 0 ≤ -(59349/100000 : ℝ) ∧ (40001/50000 : ℝ) ≤ X 0 1 ∧ X 0 1 ≤ (83267/100000 : ℝ) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (3521/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2287/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (3521/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2287/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (3521/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2287/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (3521/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2287/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (3521/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2287/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (3521/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2287/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2287/20000 : ℝ) ^ (4199/1024 : ℝ) ≤ (13747270490981701/100000000000000000000 : ℝ) := by
    have hpowers : (2287/20000 : ℝ)^4199 ≤ (13747270490981701/100000000000000000000 : ℝ)^1024 := by
      have hnat : (2287 : ℕ)^4199*100000000000000000000^1024 ≤ 13747270490981701^1024*20000^4199 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2287 20000 13747270490981701 100000000000000000000 4199 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2287/20000 : ℝ)) (X := (13747270490981701/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (3521/25000 : ℝ) ^ (4199/1024 : ℝ) ≤ (6461120928940673/20000000000000000000 : ℝ) := by
    have hpowers : (3521/25000 : ℝ)^4199 ≤ (6461120928940673/20000000000000000000 : ℝ)^1024 := by
      have hnat : (3521 : ℕ)^4199*20000000000000000000^1024 ≤ 6461120928940673^1024*25000^4199 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3521 25000 6461120928940673 20000000000000000000 4199 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (3521/25000 : ℝ)) (X := (6461120928940673/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50013747270490981701/50000000000000000000 : ℝ) ≤ (10000670433052013/10000000000000000 : ℝ) ^ (4199/1024 : ℝ) := by
    have hpowers : (50013747270490981701/50000000000000000000 : ℝ)^1024 ≤ (10000670433052013/10000000000000000 : ℝ)^4199 := by
      have hnat : (50013747270490981701 : ℕ)^1024*10000000000000000^4199 ≤ 10000670433052013^4199*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50013747270490981701 50000000000000000000 10000670433052013 10000000000000000 1024 4199 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000670433052013/10000000000000000 : ℝ)) (X := (50013747270490981701/50000000000000000000 : ℝ)) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (50023026437567842533/50000000000000000000 : ℝ) ≤ (10001122884868549/10000000000000000 : ℝ) ^ (4199/1024 : ℝ) := by
    have hpowers : (50023026437567842533/50000000000000000000 : ℝ)^1024 ≤ (10001122884868549/10000000000000000 : ℝ)^4199 := by
      have hnat : (50023026437567842533 : ℕ)^1024*10000000000000000^4199 ≤ 10001122884868549^4199*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50023026437567842533 50000000000000000000 10001122884868549 10000000000000000 1024 4199 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10001122884868549/10000000000000000 : ℝ)) (X := (50023026437567842533/50000000000000000000 : ℝ)) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (10006461120928940673/10000000000000000000 : ℝ) ≤ (2000315067337017/2000000000000000 : ℝ) ^ (4199/1024 : ℝ) := by
    have hpowers : (10006461120928940673/10000000000000000000 : ℝ)^1024 ≤ (2000315067337017/2000000000000000 : ℝ)^4199 := by
      have hnat : (10006461120928940673 : ℕ)^1024*2000000000000000^4199 ≤ 2000315067337017^4199*10000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10006461120928940673 10000000000000000000 2000315067337017 2000000000000000 1024 4199 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000315067337017/2000000000000000 : ℝ)) (X := (10006461120928940673/10000000000000000000 : ℝ)) (by norm_num) 4199 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(13747270490981701/100000000000000000000 : ℝ) ≤ ((26481428404110604117/26490000000000000000 : ℝ)+2*(56556477067/33112500000000 : ℝ)*(2287/20000 : ℝ))^(4199/1024 : ℝ) := by
    rw [show (26481428404110604117/26490000000000000000 : ℝ)+2*(56556477067/33112500000000 : ℝ)*(2287/20000 : ℝ)=(10000670433052013/10000000000000000 : ℝ) by norm_num, show 1+2*(13747270490981701/100000000000000000000 : ℝ)=(50013747270490981701/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(6461120928940673/20000000000000000000 : ℝ)+(13747270490981701/100000000000000000000 : ℝ) ≤ ((26481428404110604117/26490000000000000000 : ℝ)+(56556477067/33112500000000 : ℝ)*((3521/25000 : ℝ)+(2287/20000 : ℝ)))^(4199/1024 : ℝ) := by
    rw [show (26481428404110604117/26490000000000000000 : ℝ)+(56556477067/33112500000000 : ℝ)*((3521/25000 : ℝ)+(2287/20000 : ℝ))=(10001122884868549/10000000000000000 : ℝ) by norm_num, show 1+(6461120928940673/20000000000000000000 : ℝ)+(13747270490981701/100000000000000000000 : ℝ)=(50023026437567842533/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(6461120928940673/20000000000000000000 : ℝ) ≤ ((26481428404110604117/26490000000000000000 : ℝ)+2*(56556477067/33112500000000 : ℝ)*(3521/25000 : ℝ))^(4199/1024 : ℝ) := by
    rw [show (26481428404110604117/26490000000000000000 : ℝ)+2*(56556477067/33112500000000 : ℝ)*(3521/25000 : ℝ)=(2000315067337017/2000000000000000 : ℝ) by norm_num, show 1+2*(6461120928940673/20000000000000000000 : ℝ)=(10006461120928940673/10000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (26481428404110604117/26490000000000000000 : ℝ)*(X 1 0+X 2 0)+(56556477067/33112500000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4199/1024 : ℝ)) (lo := (2287/20000 : ℝ)) (hi := (3521/25000 : ℝ)) (c := (26481428404110604117/26490000000000000000 : ℝ)) (alpha := (56556477067/33112500000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (26481428404110604117/26490000000000000000 : ℝ)*(X 0 1+X 2 1)+(56556477067/33112500000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4199/1024 : ℝ)) (lo := (2287/20000 : ℝ)) (hi := (3521/25000 : ℝ)) (c := (26481428404110604117/26490000000000000000 : ℝ)) (alpha := (56556477067/33112500000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (26481428404110604117/26490000000000000000 : ℝ)*(X 0 2+X 1 2)+(56556477067/33112500000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4199/1024 : ℝ)) (lo := (2287/20000 : ℝ)) (hi := (3521/25000 : ℝ)) (c := (26481428404110604117/26490000000000000000 : ℝ)) (alpha := (56556477067/33112500000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-31434929/156250000 : ℝ)*X 0 0+(537537807/1000000000 : ℝ)*X 0 1+(5375377849/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5296530803/10000000000 : ℝ)*X 1 0+(-2118918729/10000000000 : ℝ)*X 1 1+(5375377951/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2648265253/5000000000 : ℝ)*X 2 0+(2687689017/5000000000 : ℝ)*X 2 1+(-423783803/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((89252323/200000000 : ℝ)*X 0 0+(2152180783/5000000000 : ℝ)*X 0 1+(4304361461/10000000000 : ℝ)*X 0 2+(89252323/200000000 : ℝ)*X 1 0+(2152180783/5000000000 : ℝ)*X 1 1+(4304361461/10000000000 : ℝ)*X 1 2+(89252323/200000000 : ℝ)*X 2 0+(2152180783/5000000000 : ℝ)*X 2 1+(4304361461/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2262858601/10000000000 : ℝ)*X 0 0+(2640952427/5000000000 : ℝ)*X 0 1+(5281901851/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2681237769/5000000000 : ℝ)*X 1 0+(-2155873637/10000000000 : ℝ)*X 1 1+(5281903967/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5362476271/10000000000 : ℝ)*X 2 0+(2640951741/5000000000 : ℝ)*X 2 1+(-1077936651/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((849693869/2000000000 : ℝ)*X 0 0+(68928353/156250000 : ℝ)*X 0 1+(4411414533/10000000000 : ℝ)*X 0 2+(849693869/2000000000 : ℝ)*X 1 0+(68928353/156250000 : ℝ)*X 1 1+(4411414533/10000000000 : ℝ)*X 1 2+(849693869/2000000000 : ℝ)*X 2 0+(68928353/156250000 : ℝ)*X 2 1+(4411414533/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((-2210294781/10000000000 : ℝ)*X 0 0+(5218211169/10000000000 : ℝ)*X 0 1+(5384990027/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_8 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((1057949237/2000000000 : ℝ)*X 1 0+(-2115051143/10000000000 : ℝ)*X 1 1+(1346247483/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_9 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp10 : ((5289746211/10000000000 : ℝ)*X 2 0+(5384990121/10000000000 : ℝ)*X 2 1+(-528762713/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_10 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp11 : ((4484363963/10000000000 : ℝ)*X 0 0+(171733879/400000000 : ℝ)*X 0 1+(2146673591/5000000000 : ℝ)*X 0 2+(4484363963/10000000000 : ℝ)*X 1 0+(171733879/400000000 : ℝ)*X 1 1+(2146673591/5000000000 : ℝ)*X 1 2+(4484363963/10000000000 : ℝ)*X 2 0+(171733879/400000000 : ℝ)*X 2 1+(2146673591/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_11 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp12 : ((-2064679269/10000000000 : ℝ)*X 0 0+(169932421/312500000 : ℝ)*X 0 1+(5273838101/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_12 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((2684081873/5000000000 : ℝ)*X 1 0+(-1079503059/5000000000 : ℝ)*X 1 1+(5273838051/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_13 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((1073632811/2000000000 : ℝ)*X 2 0+(1318459481/2500000000 : ℝ)*X 2 1+(-2159005873/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_14 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((845951849/2000000000 : ℝ)*X 0 0+(4420647441/10000000000 : ℝ)*X 0 1+(552580839/1250000000 : ℝ)*X 0 2+(845951849/2000000000 : ℝ)*X 1 0+(4420647441/10000000000 : ℝ)*X 1 1+(552580839/1250000000 : ℝ)*X 1 2+(845951849/2000000000 : ℝ)*X 2 0+(4420647441/10000000000 : ℝ)*X 2 1+(552580839/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1206_box_15 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  refine ⟨?_,?_,?_,?_⟩
  ·
    have hcertificate_margin : (-389/625 : ℝ) ≤ (-8586853271635674969740366441829/13796875000000000000000000000000 : ℝ) := by norm_num
    linear_combination (55565013/100000000000000 : ℝ)*(lower1) + (4614747/1562500000000 : ℝ)*(lower2) + (32058901/20000000000000 : ℝ)*(lower3) + (248355907274787/6250000000000 : ℝ)*(major0) + (248355907274787/6250000000000 : ℝ)*(major1) + (248355907274787/6250000000000 : ℝ)*(major2) + (3529822087/100000000000000 : ℝ)*(sp2) + (2209274879/50000000000000 : ℝ)*(sp3) + (1332904928239923/25000000000000 : ℝ)*(sp4) + (5331602462166213/100000000000000 : ℝ)*(sp5) + (5331725851532061/100000000000000 : ℝ)*(sp6) + (2636401122258257/100000000000000 : ℝ)*(sp7) + (109668394457/100000000000000 : ℝ)*(sp8) + (25383837587/20000000000000 : ℝ)*(sp13) + (527281108161603/20000000000000 : ℝ)*(f.failure) + (1332932345338537/25000000000000 : ℝ)*(f.sum) + (1758108578841/1103750000000000000000000000 : ℝ)*base65 + (383836488615295193/55187500000000000000000000000000 : ℝ)*base67 + (541806663390857693/55187500000000000000000000000000 : ℝ)*base69 + (779260274004795193/55187500000000000000000000000000 : ℝ)*base71 + (3733060205711/4415000000000000000000000000 : ℝ)*base74 + (979763010876329807/55187500000000000000000000000000 : ℝ)*base76 + (860600663975607693/55187500000000000000000000000000 : ℝ)*base77 + (785483488965482693/55187500000000000000000000000000 : ℝ)*base79 + (40443576353769/1103750000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (3457839/500000000000000000000 : ℝ)*base90 + (3457839/500000000000000000000 : ℝ)*base92 + (3457839/500000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (59349/100000 : ℝ) ≤ (131017582031286208705034046386397/220750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (60264429/100000000000000 : ℝ)*(lower0) + (3484493/12500000000000 : ℝ)*(upper2) + (146787411/100000000000000 : ℝ)*(lower4) + (56663891/50000000000000 : ℝ)*(lower5) + (4038900084227159/100000000000000 : ℝ)*(major0) + (4038900084227159/100000000000000 : ℝ)*(major1) + (4038900084227159/100000000000000 : ℝ)*(major2) + (5378349338996149/100000000000000 : ℝ)*(sp0) + (5378343470072981/100000000000000 : ℝ)*(sp1) + (5378345733598557/100000000000000 : ℝ)*(sp2) + (2679662080298959/100000000000000 : ℝ)*(sp3) + (5868923167/100000000000000 : ℝ)*(sp5) + (450674699/12500000000000 : ℝ)*(sp6) + (5044813209/100000000000000 : ℝ)*(sp7) + (334958390639021/12500000000000 : ℝ)*(f.failure) + (5378349338996149/100000000000000 : ℝ)*(f.sum) + (47064466140529/13245000000000000000000000000 : ℝ)*base65 + (3081215930607671201/883000000000000000000000000000000 : ℝ)*base67 + (669229867872671201/883000000000000000000000000000000 : ℝ)*base69 + (11162095867871671201/883000000000000000000000000000000 : ℝ)*base71 + (21471052905347/6622500000000000000000000000 : ℝ)*base73 + (3324550453395671201/883000000000000000000000000000000 : ℝ)*base75 + (80949915495016671201/883000000000000000000000000000000 : ℝ)*base77 + (22615902918708328799/883000000000000000000000000000000 : ℝ)*base80 + (53743544197759/13245000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base86 + (118727/312500000000000000000 : ℝ)*base89 + (118727/312500000000000000000 : ℝ)*base91 + (118727/312500000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (40001/50000 : ℝ) ≤ (88304839930642689968861385724539/110375000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (27520359/100000000000000 : ℝ)*(upper0) + (13066261/50000000000000 : ℝ)*(lower1) + (128219261/100000000000000 : ℝ)*(lower3) + (111161191/100000000000000 : ℝ)*(upper4) + (1126539116886167/25000000000000 : ℝ)*(major0) + (1126539116886167/25000000000000 : ℝ)*(major1) + (1126539116886167/25000000000000 : ℝ)*(major2) + (46946646373/100000000000000 : ℝ)*(sp1) + (187820805719/100000000000000 : ℝ)*(sp2) + (27563695187/50000000000000 : ℝ)*(sp3) + (5995969624190647/100000000000000 : ℝ)*(sp8) + (2997961338772137/50000000000000 : ℝ)*(sp9) + (187368181355779/3125000000000 : ℝ)*(sp10) + (1494810027589467/50000000000000 : ℝ)*(sp11) + (747418795642327/25000000000000 : ℝ)*(f.failure) + (5995969624190647/100000000000000 : ℝ)*(f.sum) + (93287592672527/13245000000000000000000000000 : ℝ)*base66 + (1156638227066166513/220750000000000000000000000000000 : ℝ)*base67 + (1485538654009333487/220750000000000000000000000000000 : ℝ)*base70 + (763156327519333487/220750000000000000000000000000000 : ℝ)*base72 + (5208117507527/13245000000000000000000000000 : ℝ)*base74 + (2092798421065833487/220750000000000000000000000000000 : ℝ)*base76 + (1147997964560916513/220750000000000000000000000000000 : ℝ)*base77 + (2148814081247083487/220750000000000000000000000000000 : ℝ)*base80 + (66562530028397/13245000000000000000000000000 : ℝ)*base82 + (5336749/625000000000000000000 : ℝ)*base89 + (5336749/625000000000000000000 : ℝ)*base91 + (5336749/625000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (-83267/100000 : ℝ) ≤ (-183805714479788882685708642073167/220750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (36896387/100000000000000 : ℝ)*(lower0) + (710887/500000000000 : ℝ)*(upper1) + (94207529/50000000000000 : ℝ)*(lower2) + (101495137/100000000000000 : ℝ)*(upper3) + (42063691/20000000000000 : ℝ)*(upper5) + (2270729184770349/50000000000000 : ℝ)*(major0) + (2270729184770349/50000000000000 : ℝ)*(major1) + (2270729184770349/50000000000000 : ℝ)*(major2) + (790140607/6250000000000 : ℝ)*(sp4) + (4090514433/2000000000000 : ℝ)*(sp7) + (1524390521288769/25000000000000 : ℝ)*(sp12) + (1524393681851197/25000000000000 : ℝ)*(sp13) + (1524393681851197/25000000000000 : ℝ)*(sp14) + (1506446109114111/50000000000000 : ℝ)*(sp15) + (188318546496867/6250000000000 : ℝ)*(f.failure) + (1524393681851197/25000000000000 : ℝ)*(f.sum) + (2387136202871/1103750000000000000000000000 : ℝ)*base66 + (26138334066188775611/441500000000000000000000000000000 : ℝ)*base67 + (18198202544731224389/441500000000000000000000000000000 : ℝ)*base70 + (2068059376150224389/441500000000000000000000000000000 : ℝ)*base72 + (15031054606203/2207500000000000000000000000 : ℝ)*base73 + (2766592460368775611/441500000000000000000000000000000 : ℝ)*base75 + (6822166471868224389/441500000000000000000000000000000 : ℝ)*base78 + (3246524123579224389/441500000000000000000000000000000 : ℝ)*base80 + (5962154823763/2207500000000000000000000000 : ℝ)*base81 + (342729/156250000000000000000 : ℝ)*base89 + (342729/156250000000000000000 : ℝ)*base91 + (342729/156250000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1206_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37680987/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3521/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2287/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(389/625 : ℝ) ≤ X j i ∧ X j i ≤ -(59349/100000 : ℝ) else (40001/50000 : ℝ) ≤ X j i ∧ X j i ≤ (83267/100000 : ℝ) := by
  exact frame_box_of_interval_base (base_rectangle_w1206_box p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1206_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37680987/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2817/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2287/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(389/625 : ℝ) ≤ X j i ∧ X j i ≤ -(59349/100000 : ℝ) else (40001/50000 : ℝ) ≤ X j i ∧ X j i ≤ (83267/100000 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1206_s9 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1206_box p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  exact h1
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4199/1024 : ℝ) ≤ p) (hpb : p ≤ (8399/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37680987/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2817/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2287/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(389/625 : ℝ) ≤ X j i ∧ X j i ≤ -(59349/100000 : ℝ) else (40001/50000 : ℝ) ≤ X j i ∧ X j i ≤ (83267/100000 : ℝ) := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1206_b3 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
