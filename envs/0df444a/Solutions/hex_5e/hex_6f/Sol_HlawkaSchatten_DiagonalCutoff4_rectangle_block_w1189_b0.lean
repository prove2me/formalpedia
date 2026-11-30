-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1189_b0
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:52:58.573957+00:00
-- url     : https://prove2.me/submissions/fe880a48-4c05-49d6-99ad-612f9c4cf9b1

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
theorem support_rectangle_w1189_s0_0 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-938512057/5000000000 : ℝ)*x 0 + (6043530793/10000000000 : ℝ)*x 1 + (4786387651/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (938512057/5000000000 : ℝ)^4191 ≤ (2732106858213/25000000000000 : ℝ)^3167 := by
    have hnat : (938512057 : ℕ)^4191*25000000000000^3167 ≤ 2732106858213^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      938512057 5000000000 2732106858213 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6043530793/10000000000 : ℝ)^4191 ≤ (12838507035903/25000000000000 : ℝ)^3167 := by
    have hnat : (6043530793 : ℕ)^4191*25000000000000^3167 ≤ 12838507035903^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6043530793 10000000000 12838507035903 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4786387651/10000000000 : ℝ)^4191 ≤ (18858772202147/50000000000000 : ℝ)^3167 := by
    have hnat : (4786387651 : ℕ)^4191*50000000000000^3167 ≤ 18858772202147^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4786387651 10000000000 18858772202147 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-938512057/5000000000 : ℝ), (6043530793/10000000000 : ℝ), (4786387651/10000000000 : ℝ)] ![(2732106858213/25000000000000 : ℝ), (12838507035903/25000000000000 : ℝ), (18858772202147/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-938512057/5000000000 : ℝ)|^4191 ≤ (2732106858213/25000000000000 : ℝ)^3167
        have hw : |(-938512057/5000000000 : ℝ)|=(938512057/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6043530793/10000000000 : ℝ)|^4191 ≤ (12838507035903/25000000000000 : ℝ)^3167
        have hw : |(6043530793/10000000000 : ℝ)|=(6043530793/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4786387651/10000000000 : ℝ)|^4191 ≤ (18858772202147/50000000000000 : ℝ)^3167
        have hw : |(4786387651/10000000000 : ℝ)|=(4786387651/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s0_1 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1102829079/2000000000 : ℝ)*x 0 + (-2597162451/10000000000 : ℝ)*x 1 + (957277531/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1102829079/2000000000 : ℝ)^4191 ≤ (11371800674823/25000000000000 : ℝ)^3167 := by
    have hnat : (1102829079 : ℕ)^4191*25000000000000^3167 ≤ 11371800674823^3167*2000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1102829079 2000000000 11371800674823 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2597162451/10000000000 : ℝ)^4191 ≤ (8397626423541/50000000000000 : ℝ)^3167 := by
    have hnat : (2597162451 : ℕ)^4191*50000000000000^3167 ≤ 8397626423541^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2597162451 10000000000 8397626423541 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (957277531/2000000000 : ℝ)^4191 ≤ (37717544446007/100000000000000 : ℝ)^3167 := by
    have hnat : (957277531 : ℕ)^4191*100000000000000^3167 ≤ 37717544446007^3167*2000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      957277531 2000000000 37717544446007 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1102829079/2000000000 : ℝ), (-2597162451/10000000000 : ℝ), (957277531/2000000000 : ℝ)] ![(11371800674823/25000000000000 : ℝ), (8397626423541/50000000000000 : ℝ), (37717544446007/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1102829079/2000000000 : ℝ)|^4191 ≤ (11371800674823/25000000000000 : ℝ)^3167
        have hw : |(1102829079/2000000000 : ℝ)|=(1102829079/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2597162451/10000000000 : ℝ)|^4191 ≤ (8397626423541/50000000000000 : ℝ)^3167
        have hw : |(-2597162451/10000000000 : ℝ)|=(2597162451/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(957277531/2000000000 : ℝ)|^4191 ≤ (37717544446007/100000000000000 : ℝ)^3167
        have hw : |(957277531/2000000000 : ℝ)|=(957277531/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s0_2 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5514145779/10000000000 : ℝ)*x 0 + (1196596809/2500000000 : ℝ)*x 1 + (-2597162471/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5514145779/10000000000 : ℝ)^4191 ≤ (45487206891201/100000000000000 : ℝ)^3167 := by
    have hnat : (5514145779 : ℕ)^4191*100000000000000^3167 ≤ 45487206891201^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5514145779 10000000000 45487206891201 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1196596809/2500000000 : ℝ)^4191 ≤ (37717540076633/100000000000000 : ℝ)^3167 := by
    have hnat : (1196596809 : ℕ)^4191*100000000000000^3167 ≤ 37717540076633^3167*2500000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1196596809 2500000000 37717540076633 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2597162471/10000000000 : ℝ)^4191 ≤ (4198813254559/25000000000000 : ℝ)^3167 := by
    have hnat : (2597162471 : ℕ)^4191*25000000000000^3167 ≤ 4198813254559^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2597162471 10000000000 4198813254559 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5514145779/10000000000 : ℝ), (1196596809/2500000000 : ℝ), (-2597162471/10000000000 : ℝ)] ![(45487206891201/100000000000000 : ℝ), (37717540076633/100000000000000 : ℝ), (4198813254559/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5514145779/10000000000 : ℝ)|^4191 ≤ (45487206891201/100000000000000 : ℝ)^3167
        have hw : |(5514145779/10000000000 : ℝ)|=(5514145779/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1196596809/2500000000 : ℝ)|^4191 ≤ (37717540076633/100000000000000 : ℝ)^3167
        have hw : |(1196596809/2500000000 : ℝ)|=(1196596809/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2597162471/10000000000 : ℝ)|^4191 ≤ (4198813254559/25000000000000 : ℝ)^3167
        have hw : |(-2597162471/10000000000 : ℝ)|=(2597162471/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s0_3 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2098608049/5000000000 : ℝ)*x 0 + (3119000727/10000000000 : ℝ)*x 1 + (2821565939/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2098608049/5000000000 : ℝ)^4191 ≤ (31699452625289/100000000000000 : ℝ)^3167 := by
    have hnat : (2098608049 : ℕ)^4191*100000000000000^3167 ≤ 31699452625289^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2098608049 5000000000 31699452625289 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3119000727/10000000000 : ℝ)^4191 ≤ (21399975722691/100000000000000 : ℝ)^3167 := by
    have hnat : (3119000727 : ℕ)^4191*100000000000000^3167 ≤ 21399975722691^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3119000727 10000000000 21399975722691 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2821565939/5000000000 : ℝ)^4191 ≤ (23450285819691/50000000000000 : ℝ)^3167 := by
    have hnat : (2821565939 : ℕ)^4191*50000000000000^3167 ≤ 23450285819691^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2821565939 5000000000 23450285819691 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2098608049/5000000000 : ℝ), (3119000727/10000000000 : ℝ), (2821565939/5000000000 : ℝ)] ![(31699452625289/100000000000000 : ℝ), (21399975722691/100000000000000 : ℝ), (23450285819691/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2098608049/5000000000 : ℝ)|^4191 ≤ (31699452625289/100000000000000 : ℝ)^3167
        have hw : |(2098608049/5000000000 : ℝ)|=(2098608049/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3119000727/10000000000 : ℝ)|^4191 ≤ (21399975722691/100000000000000 : ℝ)^3167
        have hw : |(3119000727/10000000000 : ℝ)|=(3119000727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2821565939/5000000000 : ℝ)|^4191 ≤ (23450285819691/50000000000000 : ℝ)^3167
        have hw : |(2821565939/5000000000 : ℝ)|=(2821565939/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s0_4 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1882032809/10000000000 : ℝ)*x 0 + (2409396541/5000000000 : ℝ)*x 1 + (3004991369/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1882032809/10000000000 : ℝ)^4191 ≤ (2193406942563/20000000000000 : ℝ)^3167 := by
    have hnat : (1882032809 : ℕ)^4191*20000000000000^3167 ≤ 2193406942563^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1882032809 10000000000 2193406942563 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2409396541/5000000000 : ℝ)^4191 ≤ (38055840752961/100000000000000 : ℝ)^3167 := by
    have hnat : (2409396541 : ℕ)^4191*100000000000000^3167 ≤ 38055840752961^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2409396541 5000000000 38055840752961 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3004991369/5000000000 : ℝ)^4191 ≤ (12744281131113/25000000000000 : ℝ)^3167 := by
    have hnat : (3004991369 : ℕ)^4191*25000000000000^3167 ≤ 12744281131113^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3004991369 5000000000 12744281131113 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1882032809/10000000000 : ℝ), (2409396541/5000000000 : ℝ), (3004991369/5000000000 : ℝ)] ![(2193406942563/20000000000000 : ℝ), (38055840752961/100000000000000 : ℝ), (12744281131113/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1882032809/10000000000 : ℝ)|^4191 ≤ (2193406942563/20000000000000 : ℝ)^3167
        have hw : |(-1882032809/10000000000 : ℝ)|=(1882032809/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2409396541/5000000000 : ℝ)|^4191 ≤ (38055840752961/100000000000000 : ℝ)^3167
        have hw : |(2409396541/5000000000 : ℝ)|=(2409396541/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3004991369/5000000000 : ℝ)|^4191 ≤ (12744281131113/25000000000000 : ℝ)^3167
        have hw : |(3004991369/5000000000 : ℝ)|=(3004991369/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s0_5 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1293082489/2500000000 : ℝ)*x 0 + (-1373567361/10000000000 : ℝ)*x 1 + (3004991189/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1293082489/2500000000 : ℝ)^4191 ≤ (1306054060977/3125000000000 : ℝ)^3167 := by
    have hnat : (1293082489 : ℕ)^4191*3125000000000^3167 ≤ 1306054060977^3167*2500000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1293082489 2500000000 1306054060977 3125000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1373567361/10000000000 : ℝ)^4191 ≤ (1445829911519/20000000000000 : ℝ)^3167 := by
    have hnat : (1373567361 : ℕ)^4191*20000000000000^3167 ≤ 1445829911519^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1373567361 10000000000 1445829911519 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3004991189/5000000000 : ℝ)^4191 ≤ (12744280120897/25000000000000 : ℝ)^3167 := by
    have hnat : (3004991189 : ℕ)^4191*25000000000000^3167 ≤ 12744280120897^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3004991189 5000000000 12744280120897 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1293082489/2500000000 : ℝ), (-1373567361/10000000000 : ℝ), (3004991189/5000000000 : ℝ)] ![(1306054060977/3125000000000 : ℝ), (1445829911519/20000000000000 : ℝ), (12744280120897/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1293082489/2500000000 : ℝ)|^4191 ≤ (1306054060977/3125000000000 : ℝ)^3167
        have hw : |(1293082489/2500000000 : ℝ)|=(1293082489/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1373567361/10000000000 : ℝ)|^4191 ≤ (1445829911519/20000000000000 : ℝ)^3167
        have hw : |(-1373567361/10000000000 : ℝ)|=(1373567361/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3004991189/5000000000 : ℝ)|^4191 ≤ (12744280120897/25000000000000 : ℝ)^3167
        have hw : |(3004991189/5000000000 : ℝ)|=(3004991189/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s0_6 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2586164941/5000000000 : ℝ)*x 0 + (1201996517/2000000000 : ℝ)*x 1 + (-68678357/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2586164941/5000000000 : ℝ)^4191 ≤ (5224216144999/12500000000000 : ℝ)^3167 := by
    have hnat : (2586164941 : ℕ)^4191*12500000000000^3167 ≤ 5224216144999^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2586164941 5000000000 5224216144999 12500000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1201996517/2000000000 : ℝ)^4191 ≤ (10195424561417/20000000000000 : ℝ)^3167 := by
    have hnat : (1201996517 : ℕ)^4191*20000000000000^3167 ≤ 10195424561417^3167*2000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1201996517 2000000000 10195424561417 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (68678357/500000000 : ℝ)^4191 ≤ (361457400919/5000000000000 : ℝ)^3167 := by
    have hnat : (68678357 : ℕ)^4191*5000000000000^3167 ≤ 361457400919^3167*500000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      68678357 500000000 361457400919 5000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2586164941/5000000000 : ℝ), (1201996517/2000000000 : ℝ), (-68678357/500000000 : ℝ)] ![(5224216144999/12500000000000 : ℝ), (10195424561417/20000000000000 : ℝ), (361457400919/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2586164941/5000000000 : ℝ)|^4191 ≤ (5224216144999/12500000000000 : ℝ)^3167
        have hw : |(2586164941/5000000000 : ℝ)|=(2586164941/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1201996517/2000000000 : ℝ)|^4191 ≤ (10195424561417/20000000000000 : ℝ)^3167
        have hw : |(1201996517/2000000000 : ℝ)|=(1201996517/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-68678357/500000000 : ℝ)|^4191 ≤ (361457400919/5000000000000 : ℝ)^3167
        have hw : |(-68678357/500000000 : ℝ)|=(68678357/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s0_7 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4207272841/10000000000 : ℝ)*x 0 + (557806677/1000000000 : ℝ)*x 1 + (3186359933/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4207272841/10000000000 : ℝ)^4191 ≤ (6360000683131/20000000000000 : ℝ)^3167 := by
    have hnat : (4207272841 : ℕ)^4191*20000000000000^3167 ≤ 6360000683131^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4207272841 10000000000 6360000683131 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (557806677/1000000000 : ℝ)^4191 ≤ (46186300205399/100000000000000 : ℝ)^3167 := by
    have hnat : (557806677 : ℕ)^4191*100000000000000^3167 ≤ 46186300205399^3167*1000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      557806677 1000000000 46186300205399 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3186359933/10000000000 : ℝ)^4191 ≤ (11006848185199/50000000000000 : ℝ)^3167 := by
    have hnat : (3186359933 : ℕ)^4191*50000000000000^3167 ≤ 11006848185199^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3186359933 10000000000 11006848185199 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4207272841/10000000000 : ℝ), (557806677/1000000000 : ℝ), (3186359933/10000000000 : ℝ)] ![(6360000683131/20000000000000 : ℝ), (46186300205399/100000000000000 : ℝ), (11006848185199/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4207272841/10000000000 : ℝ)|^4191 ≤ (6360000683131/20000000000000 : ℝ)^3167
        have hw : |(4207272841/10000000000 : ℝ)|=(4207272841/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(557806677/1000000000 : ℝ)|^4191 ≤ (46186300205399/100000000000000 : ℝ)^3167
        have hw : |(557806677/1000000000 : ℝ)|=(557806677/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3186359933/10000000000 : ℝ)|^4191 ≤ (11006848185199/50000000000000 : ℝ)^3167
        have hw : |(3186359933/10000000000 : ℝ)|=(3186359933/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1189_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75195779/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    (121/20000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (6909/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (2/5 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (0 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (2/5 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (0 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (2/5 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (0 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have base19 : ((1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).2]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base24 : ((-1 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 2).1]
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
  have hpowlo : (0 : ℝ) ^ (8381/2048 : ℝ) ≤ (0 : ℝ) := by
    have hpowers : (0 : ℝ)^8381 ≤ (0 : ℝ)^2048 := by
      have hnat : (0 : ℕ)^8381*1^2048 ≤ 0^2048*1^8381 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        0 1 0 1 8381 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (0 : ℝ)) (X := (0 : ℝ)) (by norm_num) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (2/5 : ℝ) ^ (8381/2048 : ℝ) ≤ (1176213104736324341/50000000000000000000 : ℝ) := by
    have hpowers : (2/5 : ℝ)^8381 ≤ (1176213104736324341/50000000000000000000 : ℝ)^2048 := by
      have hnat : (2 : ℕ)^8381*50000000000000000000^2048 ≤ 1176213104736324341^2048*5^8381 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 5 1176213104736324341 50000000000000000000 8381 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2/5 : ℝ)) (X := (1176213104736324341/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (1 : ℝ) ≤ (1 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (1 : ℝ)^2048 ≤ (1 : ℝ)^8381 := by
      have hnat : (1 : ℕ)^2048*1^8381 ≤ 1^8381*1^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (51176213104736324341/50000000000000000000 : ℝ) ≤ (1005698042095691/1000000000000000 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (51176213104736324341/50000000000000000000 : ℝ)^2048 ≤ (1005698042095691/1000000000000000 : ℝ)^8381 := by
      have hnat : (51176213104736324341 : ℕ)^2048*1000000000000000^8381 ≤ 1005698042095691^8381*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51176213104736324341 50000000000000000000 1005698042095691 1000000000000000 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1005698042095691/1000000000000000 : ℝ)) (X := (51176213104736324341/50000000000000000000 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (26176213104736324341/25000000000000000000 : ℝ) ≤ (505698042095691/500000000000000 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (26176213104736324341/25000000000000000000 : ℝ)^2048 ≤ (505698042095691/500000000000000 : ℝ)^8381 := by
      have hnat : (26176213104736324341 : ℕ)^2048*500000000000000^8381 ≤ 505698042095691^8381*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        26176213104736324341 25000000000000000000 505698042095691 500000000000000 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (505698042095691/500000000000000 : ℝ)) (X := (26176213104736324341/25000000000000000000 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(0 : ℝ) ≤ ((1 : ℝ)+2*(5698042095691/400000000000000 : ℝ)*(0 : ℝ))^(8381/2048 : ℝ) := by
    rw [show (1 : ℝ)+2*(5698042095691/400000000000000 : ℝ)*(0 : ℝ)=(1 : ℝ) by norm_num, show 1+2*(0 : ℝ)=(1 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(1176213104736324341/50000000000000000000 : ℝ)+(0 : ℝ) ≤ ((1 : ℝ)+(5698042095691/400000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ)))^(8381/2048 : ℝ) := by
    rw [show (1 : ℝ)+(5698042095691/400000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ))=(1005698042095691/1000000000000000 : ℝ) by norm_num, show 1+(1176213104736324341/50000000000000000000 : ℝ)+(0 : ℝ)=(51176213104736324341/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(1176213104736324341/50000000000000000000 : ℝ) ≤ ((1 : ℝ)+2*(5698042095691/400000000000000 : ℝ)*(2/5 : ℝ))^(8381/2048 : ℝ) := by
    rw [show (1 : ℝ)+2*(5698042095691/400000000000000 : ℝ)*(2/5 : ℝ)=(505698042095691/500000000000000 : ℝ) by norm_num, show 1+2*(1176213104736324341/50000000000000000000 : ℝ)=(26176213104736324341/25000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1 : ℝ)*(X 1 0+X 2 0)+(5698042095691/400000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (5698042095691/400000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1 : ℝ)*(X 0 1+X 2 1)+(5698042095691/400000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (5698042095691/400000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1 : ℝ)*(X 0 2+X 1 2)+(5698042095691/400000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (5698042095691/400000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-938512057/5000000000 : ℝ)*X 0 0+(6043530793/10000000000 : ℝ)*X 0 1+(4786387651/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1102829079/2000000000 : ℝ)*X 1 0+(-2597162451/10000000000 : ℝ)*X 1 1+(957277531/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5514145779/10000000000 : ℝ)*X 2 0+(1196596809/2500000000 : ℝ)*X 2 1+(-2597162471/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2098608049/5000000000 : ℝ)*X 0 0+(3119000727/10000000000 : ℝ)*X 0 1+(2821565939/5000000000 : ℝ)*X 0 2+(2098608049/5000000000 : ℝ)*X 1 0+(3119000727/10000000000 : ℝ)*X 1 1+(2821565939/5000000000 : ℝ)*X 1 2+(2098608049/5000000000 : ℝ)*X 2 0+(3119000727/10000000000 : ℝ)*X 2 1+(2821565939/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s0_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1882032809/10000000000 : ℝ)*X 0 0+(2409396541/5000000000 : ℝ)*X 0 1+(3004991369/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s0_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1293082489/2500000000 : ℝ)*X 1 0+(-1373567361/10000000000 : ℝ)*X 1 1+(3004991189/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s0_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2586164941/5000000000 : ℝ)*X 2 0+(1201996517/2000000000 : ℝ)*X 2 1+(-68678357/500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s0_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4207272841/10000000000 : ℝ)*X 0 0+(557806677/1000000000 : ℝ)*X 0 1+(3186359933/10000000000 : ℝ)*X 0 2+(4207272841/10000000000 : ℝ)*X 1 0+(557806677/1000000000 : ℝ)*X 1 1+(3186359933/10000000000 : ℝ)*X 1 2+(4207272841/10000000000 : ℝ)*X 2 0+(557806677/1000000000 : ℝ)*X 2 1+(3186359933/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s0_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (18060073306600625101287/2500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (34254983/50000000000000 : ℝ)*(base1) + (864988173/50000000000000 : ℝ)*(base19) + (829040987/50000000000000 : ℝ)*(base23) + (25457923/20000000000000 : ℝ)*(base24) + (51298341/12500000000000 : ℝ)*(upper3) + (297911203522819/50000000000000 : ℝ)*(major0) + (297911203522819/50000000000000 : ℝ)*(major1) + (297911203522819/50000000000000 : ℝ)*(major2) + (795460136809763/100000000000000 : ℝ)*(sp0) + (795462090238939/100000000000000 : ℝ)*(sp1) + (49716377177731/6250000000000 : ℝ)*(sp2) + (198088820032653/50000000000000 : ℝ)*(sp3) + (117247359/3125000000000 : ℝ)*(sp4) + (3044499737/100000000000000 : ℝ)*(sp7) + (6190324266797/1562500000000 : ℝ)*(f.failure) + (159092764043057/20000000000000 : ℝ)*(f.sum) + (16736980237071/10000000000000000000000000000 : ℝ)*base66 + (6166639532929/20000000000000000000000000000 : ℝ)*base67 + (83814202847071/20000000000000000000000000000 : ℝ)*base70 + (7658794127071/20000000000000000000000000000 : ℝ)*base72 + (28263674557071/10000000000000000000000000000 : ℝ)*base74 + (6926506607071/20000000000000000000000000000 : ℝ)*base76 + (46608740292929/20000000000000000000000000000 : ℝ)*base77 + (3690924087071/20000000000000000000000000000 : ℝ)*base80 + (55344594657071/10000000000000000000000000000 : ℝ)*base82 + (437637/78125000000000000000 : ℝ)*base90 + (437637/78125000000000000000 : ℝ)*base92 + (437637/78125000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (61841384683556310908451/10000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (64314791/100000000000000 : ℝ)*(base1) + (1574392403/100000000000000 : ℝ)*(base19) + (156696559/10000000000000 : ℝ)*(base23) + (165790199/100000000000000 : ℝ)*(upper3) + (190746467/100000000000000 : ℝ)*(upper5) + (628804311964787/100000000000000 : ℝ)*(major0) + (628804311964787/100000000000000 : ℝ)*(major1) + (628804311964787/100000000000000 : ℝ)*(major2) + (3216098981/100000000000000 : ℝ)*(sp1) + (3285455773/100000000000000 : ℝ)*(sp2) + (419748519998441/50000000000000 : ℝ)*(sp4) + (419746092595353/50000000000000 : ℝ)*(sp5) + (104936515407591/12500000000000 : ℝ)*(sp6) + (418111377794737/100000000000000 : ℝ)*(sp7) + (52263930263691/12500000000000 : ℝ)*(f.failure) + (83949697568209/10000000000000 : ℝ)*(f.sum) + (33159449147183/20000000000000000000000000000 : ℝ)*base66 + (412687116127183/40000000000000000000000000000 : ℝ)*base68 + (1507454952817/40000000000000000000000000000 : ℝ)*base69 + (292327493487183/40000000000000000000000000000 : ℝ)*base72 + (125054327427183/20000000000000000000000000000 : ℝ)*base74 + (35426034672817/40000000000000000000000000000 : ℝ)*base75 + (265474486767183/40000000000000000000000000000 : ℝ)*base78 + (522325715487183/40000000000000000000000000000 : ℝ)*base80 + (42745284072817/20000000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base87 + (1410289/625000000000000000000 : ℝ)*base89 + (1410289/625000000000000000000 : ℝ)*base91 + (1410289/625000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1189_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75195779/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (121/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (6909/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1189_s0 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1189_s1_0 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2078285297/10000000000 : ℝ)*x 0 + (2844567483/5000000000 : ℝ)*x 1 + (5011949243/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2078285297/10000000000 : ℝ)^4191 ≤ (2501069611261/20000000000000 : ℝ)^3167 := by
    have hnat : (2078285297 : ℕ)^4191*20000000000000^3167 ≤ 2501069611261^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2078285297 10000000000 2501069611261 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2844567483/5000000000 : ℝ)^4191 ≤ (47407195289413/100000000000000 : ℝ)^3167 := by
    have hnat : (2844567483 : ℕ)^4191*100000000000000^3167 ≤ 47407195289413^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2844567483 5000000000 47407195289413 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5011949243/10000000000 : ℝ)^4191 ≤ (40087456636779/100000000000000 : ℝ)^3167 := by
    have hnat : (5011949243 : ℕ)^4191*100000000000000^3167 ≤ 40087456636779^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5011949243 10000000000 40087456636779 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2078285297/10000000000 : ℝ), (2844567483/5000000000 : ℝ), (5011949243/10000000000 : ℝ)] ![(2501069611261/20000000000000 : ℝ), (47407195289413/100000000000000 : ℝ), (40087456636779/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2078285297/10000000000 : ℝ)|^4191 ≤ (2501069611261/20000000000000 : ℝ)^3167
        have hw : |(-2078285297/10000000000 : ℝ)|=(2078285297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2844567483/5000000000 : ℝ)|^4191 ≤ (47407195289413/100000000000000 : ℝ)^3167
        have hw : |(2844567483/5000000000 : ℝ)|=(2844567483/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5011949243/10000000000 : ℝ)|^4191 ≤ (40087456636779/100000000000000 : ℝ)^3167
        have hw : |(5011949243/10000000000 : ℝ)|=(5011949243/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s1_1 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (541654781/1000000000 : ℝ)*x 0 + (-2442866877/10000000000 : ℝ)*x 1 + (5011949521/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (541654781/1000000000 : ℝ)^4191 ≤ (22212423209659/50000000000000 : ℝ)^3167 := by
    have hnat : (541654781 : ℕ)^4191*50000000000000^3167 ≤ 22212423209659^3167*1000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      541654781 1000000000 22212423209659 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2442866877/10000000000 : ℝ)^4191 ≤ (7743846991997/50000000000000 : ℝ)^3167 := by
    have hnat : (2442866877 : ℕ)^4191*50000000000000^3167 ≤ 7743846991997^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2442866877 10000000000 7743846991997 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5011949521/10000000000 : ℝ)^4191 ≤ (20043729789639/50000000000000 : ℝ)^3167 := by
    have hnat : (5011949521 : ℕ)^4191*50000000000000^3167 ≤ 20043729789639^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5011949521 10000000000 20043729789639 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(541654781/1000000000 : ℝ), (-2442866877/10000000000 : ℝ), (5011949521/10000000000 : ℝ)] ![(22212423209659/50000000000000 : ℝ), (7743846991997/50000000000000 : ℝ), (20043729789639/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(541654781/1000000000 : ℝ)|^4191 ≤ (22212423209659/50000000000000 : ℝ)^3167
        have hw : |(541654781/1000000000 : ℝ)|=(541654781/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2442866877/10000000000 : ℝ)|^4191 ≤ (7743846991997/50000000000000 : ℝ)^3167
        have hw : |(-2442866877/10000000000 : ℝ)|=(2442866877/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5011949521/10000000000 : ℝ)|^4191 ≤ (20043729789639/50000000000000 : ℝ)^3167
        have hw : |(5011949521/10000000000 : ℝ)|=(5011949521/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s1_2 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2708273451/5000000000 : ℝ)*x 0 + (5011950121/10000000000 : ℝ)*x 1 + (-76339603/312500000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2708273451/5000000000 : ℝ)^4191 ≤ (44424836564269/100000000000000 : ℝ)^3167 := by
    have hnat : (2708273451 : ℕ)^4191*100000000000000^3167 ≤ 44424836564269^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2708273451 5000000000 44424836564269 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5011950121/10000000000 : ℝ)^4191 ≤ (20043732964997/50000000000000 : ℝ)^3167 := by
    have hnat : (5011950121 : ℕ)^4191*50000000000000^3167 ≤ 20043732964997^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5011950121 10000000000 20043732964997 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (76339603/312500000 : ℝ)^4191 ≤ (15487697499361/100000000000000 : ℝ)^3167 := by
    have hnat : (76339603 : ℕ)^4191*100000000000000^3167 ≤ 15487697499361^3167*312500000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      76339603 312500000 15487697499361 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2708273451/5000000000 : ℝ), (5011950121/10000000000 : ℝ), (-76339603/312500000 : ℝ)] ![(44424836564269/100000000000000 : ℝ), (20043732964997/50000000000000 : ℝ), (15487697499361/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2708273451/5000000000 : ℝ)|^4191 ≤ (44424836564269/100000000000000 : ℝ)^3167
        have hw : |(2708273451/5000000000 : ℝ)|=(2708273451/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5011950121/10000000000 : ℝ)|^4191 ≤ (20043732964997/50000000000000 : ℝ)^3167
        have hw : |(5011950121/10000000000 : ℝ)|=(5011950121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-76339603/312500000 : ℝ)|^4191 ≤ (15487697499361/100000000000000 : ℝ)^3167
        have hw : |(-76339603/312500000 : ℝ)|=(76339603/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s1_3 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2156714459/5000000000 : ℝ)*x 0 + (3685774297/10000000000 : ℝ)*x 1 + (5045449087/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2156714459/5000000000 : ℝ)^4191 ≤ (32866105876833/100000000000000 : ℝ)^3167 := by
    have hnat : (2156714459 : ℕ)^4191*100000000000000^3167 ≤ 32866105876833^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2156714459 5000000000 32866105876833 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3685774297/10000000000 : ℝ)^4191 ≤ (6672868727403/25000000000000 : ℝ)^3167 := by
    have hnat : (3685774297 : ℕ)^4191*25000000000000^3167 ≤ 6672868727403^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3685774297 10000000000 6672868727403 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5045449087/10000000000 : ℝ)^4191 ≤ (40442419201853/100000000000000 : ℝ)^3167 := by
    have hnat : (5045449087 : ℕ)^4191*100000000000000^3167 ≤ 40442419201853^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5045449087 10000000000 40442419201853 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2156714459/5000000000 : ℝ), (3685774297/10000000000 : ℝ), (5045449087/10000000000 : ℝ)] ![(32866105876833/100000000000000 : ℝ), (6672868727403/25000000000000 : ℝ), (40442419201853/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2156714459/5000000000 : ℝ)|^4191 ≤ (32866105876833/100000000000000 : ℝ)^3167
        have hw : |(2156714459/5000000000 : ℝ)|=(2156714459/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3685774297/10000000000 : ℝ)|^4191 ≤ (6672868727403/25000000000000 : ℝ)^3167
        have hw : |(3685774297/10000000000 : ℝ)|=(3685774297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5045449087/10000000000 : ℝ)|^4191 ≤ (40442419201853/100000000000000 : ℝ)^3167
        have hw : |(5045449087/10000000000 : ℝ)|=(5045449087/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s1_4 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-519757043/2500000000 : ℝ)*x 0 + (2510515347/5000000000 : ℝ)*x 1 + (2839938341/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (519757043/2500000000 : ℝ)^4191 ≤ (6255631843497/50000000000000 : ℝ)^3167 := by
    have hnat : (519757043 : ℕ)^4191*50000000000000^3167 ≤ 6255631843497^3167*2500000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      519757043 2500000000 6255631843497 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2510515347/5000000000 : ℝ)^4191 ≤ (40183607642163/100000000000000 : ℝ)^3167 := by
    have hnat : (2510515347 : ℕ)^4191*100000000000000^3167 ≤ 40183607642163^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2510515347 5000000000 40183607642163 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2839938341/5000000000 : ℝ)^4191 ≤ (47305128652367/100000000000000 : ℝ)^3167 := by
    have hnat : (2839938341 : ℕ)^4191*100000000000000^3167 ≤ 47305128652367^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2839938341 5000000000 47305128652367 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-519757043/2500000000 : ℝ), (2510515347/5000000000 : ℝ), (2839938341/5000000000 : ℝ)] ![(6255631843497/50000000000000 : ℝ), (40183607642163/100000000000000 : ℝ), (47305128652367/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-519757043/2500000000 : ℝ)|^4191 ≤ (6255631843497/50000000000000 : ℝ)^3167
        have hw : |(-519757043/2500000000 : ℝ)|=(519757043/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2510515347/5000000000 : ℝ)|^4191 ≤ (40183607642163/100000000000000 : ℝ)^3167
        have hw : |(2510515347/5000000000 : ℝ)|=(2510515347/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2839938341/5000000000 : ℝ)|^4191 ≤ (47305128652367/100000000000000 : ℝ)^3167
        have hw : |(2839938341/5000000000 : ℝ)|=(2839938341/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s1_5 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5242526043/10000000000 : ℝ)*x 0 + (-354987823/2000000000 : ℝ)*x 1 + (2839938747/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5242526043/10000000000 : ℝ)^4191 ≤ (42545969810613/100000000000000 : ℝ)^3167 := by
    have hnat : (5242526043 : ℕ)^4191*100000000000000^3167 ≤ 42545969810613^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5242526043 10000000000 42545969810613 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (354987823/2000000000 : ℝ)^4191 ≤ (5074446286057/50000000000000 : ℝ)^3167 := by
    have hnat : (354987823 : ℕ)^4191*50000000000000^3167 ≤ 5074446286057^3167*2000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      354987823 2000000000 5074446286057 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2839938747/5000000000 : ℝ)^4191 ≤ (47305137601789/100000000000000 : ℝ)^3167 := by
    have hnat : (2839938747 : ℕ)^4191*100000000000000^3167 ≤ 47305137601789^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2839938747 5000000000 47305137601789 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5242526043/10000000000 : ℝ), (-354987823/2000000000 : ℝ), (2839938747/5000000000 : ℝ)] ![(42545969810613/100000000000000 : ℝ), (5074446286057/50000000000000 : ℝ), (47305137601789/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5242526043/10000000000 : ℝ)|^4191 ≤ (42545969810613/100000000000000 : ℝ)^3167
        have hw : |(5242526043/10000000000 : ℝ)|=(5242526043/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-354987823/2000000000 : ℝ)|^4191 ≤ (5074446286057/50000000000000 : ℝ)^3167
        have hw : |(-354987823/2000000000 : ℝ)|=(354987823/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2839938747/5000000000 : ℝ)|^4191 ≤ (47305137601789/100000000000000 : ℝ)^3167
        have hw : |(2839938747/5000000000 : ℝ)|=(2839938747/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s1_6 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1310631469/2500000000 : ℝ)*x 0 + (5679878247/10000000000 : ℝ)*x 1 + (-887469127/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1310631469/2500000000 : ℝ)^4191 ≤ (21272984008551/50000000000000 : ℝ)^3167 := by
    have hnat : (1310631469 : ℕ)^4191*50000000000000^3167 ≤ 21272984008551^3167*2500000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1310631469 2500000000 21272984008551 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5679878247/10000000000 : ℝ)^4191 ≤ (9461029180189/20000000000000 : ℝ)^3167 := by
    have hnat : (5679878247 : ℕ)^4191*20000000000000^3167 ≤ 9461029180189^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5679878247 10000000000 9461029180189 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (887469127/5000000000 : ℝ)^4191 ≤ (2537221514303/25000000000000 : ℝ)^3167 := by
    have hnat : (887469127 : ℕ)^4191*25000000000000^3167 ≤ 2537221514303^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      887469127 5000000000 2537221514303 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1310631469/2500000000 : ℝ), (5679878247/10000000000 : ℝ), (-887469127/5000000000 : ℝ)] ![(21272984008551/50000000000000 : ℝ), (9461029180189/20000000000000 : ℝ), (2537221514303/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1310631469/2500000000 : ℝ)|^4191 ≤ (21272984008551/50000000000000 : ℝ)^3167
        have hw : |(1310631469/2500000000 : ℝ)|=(1310631469/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5679878247/10000000000 : ℝ)|^4191 ≤ (9461029180189/20000000000000 : ℝ)^3167
        have hw : |(5679878247/10000000000 : ℝ)|=(5679878247/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-887469127/5000000000 : ℝ)|^4191 ≤ (2537221514303/25000000000000 : ℝ)^3167
        have hw : |(-887469127/5000000000 : ℝ)|=(887469127/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s1_7 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4314918939/10000000000 : ℝ)*x 0 + (5027215463/10000000000 : ℝ)*x 1 + (740872327/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4314918939/10000000000 : ℝ)^4191 ≤ (657622615711/2000000000000 : ℝ)^3167 := by
    have hnat : (4314918939 : ℕ)^4191*2000000000000^3167 ≤ 657622615711^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4314918939 10000000000 657622615711 2000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5027215463/10000000000 : ℝ)^4191 ≤ (40249121863089/100000000000000 : ℝ)^3167 := by
    have hnat : (5027215463 : ℕ)^4191*100000000000000^3167 ≤ 40249121863089^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5027215463 10000000000 40249121863089 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (740872327/2000000000 : ℝ)^4191 ≤ (26869747328803/100000000000000 : ℝ)^3167 := by
    have hnat : (740872327 : ℕ)^4191*100000000000000^3167 ≤ 26869747328803^3167*2000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      740872327 2000000000 26869747328803 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4314918939/10000000000 : ℝ), (5027215463/10000000000 : ℝ), (740872327/2000000000 : ℝ)] ![(657622615711/2000000000000 : ℝ), (40249121863089/100000000000000 : ℝ), (26869747328803/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4314918939/10000000000 : ℝ)|^4191 ≤ (657622615711/2000000000000 : ℝ)^3167
        have hw : |(4314918939/10000000000 : ℝ)|=(4314918939/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5027215463/10000000000 : ℝ)|^4191 ≤ (40249121863089/100000000000000 : ℝ)^3167
        have hw : |(5027215463/10000000000 : ℝ)|=(5027215463/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(740872327/2000000000 : ℝ)|^4191 ≤ (26869747328803/100000000000000 : ℝ)^3167
        have hw : |(740872327/2000000000 : ℝ)|=(740872327/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1189_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75195779/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (6909/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (121/20000 : ℝ)*pair X i i ≤ pair X i h) :
    (1477/25000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (5057/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (6909/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (121/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (6909/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (121/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (6909/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (121/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (6909/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (121/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (6909/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (121/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (6909/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (121/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have base1 : ((1 : ℝ)*N 0+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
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
  have hpowlo : (121/20000 : ℝ) ^ (8381/2048 : ℝ) ≤ (16724010919/20000000000000000000 : ℝ) := by
    have hpowers : (121/20000 : ℝ)^8381 ≤ (16724010919/20000000000000000000 : ℝ)^2048 := by
      have hnat : (121 : ℕ)^8381*20000000000000000000^2048 ≤ 16724010919^2048*20000^8381 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        121 20000 16724010919 20000000000000000000 8381 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (121/20000 : ℝ)) (X := (16724010919/20000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (6909/25000 : ℝ) ^ (8381/2048 : ℝ) ≤ (518032713559144553/100000000000000000000 : ℝ) := by
    have hpowers : (6909/25000 : ℝ)^8381 ≤ (518032713559144553/100000000000000000000 : ℝ)^2048 := by
      have hnat : (6909 : ℕ)^8381*100000000000000000000^2048 ≤ 518032713559144553^2048*25000^8381 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6909 25000 518032713559144553 100000000000000000000 8381 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (6909/25000 : ℝ)) (X := (518032713559144553/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (10000000016724010919/10000000000000000000 : ℝ) ≤ (10000000004086717/10000000000000000 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (10000000016724010919/10000000000000000000 : ℝ)^2048 ≤ (10000000004086717/10000000000000000 : ℝ)^8381 := by
      have hnat : (10000000016724010919 : ℕ)^2048*10000000000000000^8381 ≤ 10000000004086717^8381*10000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        10000000016724010919 10000000000000000000 10000000004086717 10000000000000000 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000000004086717/10000000000000000 : ℝ)) (X := (10000000016724010919/10000000000000000000 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (25129508199294799787/25000000000000000000 : ℝ) ≤ (10012634064664739/10000000000000000 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (25129508199294799787/25000000000000000000 : ℝ)^2048 ≤ (10012634064664739/10000000000000000 : ℝ)^8381 := by
      have hnat : (25129508199294799787 : ℕ)^2048*10000000000000000^8381 ≤ 10012634064664739^8381*25000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25129508199294799787 25000000000000000000 10012634064664739 10000000000000000 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10012634064664739/10000000000000000 : ℝ)) (X := (25129508199294799787/25000000000000000000 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (50518032713559144553/50000000000000000000 : ℝ) ≤ (10025268125242761/10000000000000000 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (50518032713559144553/50000000000000000000 : ℝ)^2048 ≤ (10025268125242761/10000000000000000 : ℝ)^8381 := by
      have hnat : (50518032713559144553 : ℕ)^2048*10000000000000000^8381 ≤ 10025268125242761^8381*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50518032713559144553 50000000000000000000 10025268125242761 10000000000000000 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10025268125242761/10000000000000000 : ℝ)) (X := (50518032713559144553/50000000000000000000 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(16724010919/20000000000000000000 : ℝ) ≤ ((270294712897168640607/270310000000000000000 : ℝ)+2*(6317030289011/1351550000000000 : ℝ)*(121/20000 : ℝ))^(8381/2048 : ℝ) := by
    rw [show (270294712897168640607/270310000000000000000 : ℝ)+2*(6317030289011/1351550000000000 : ℝ)*(121/20000 : ℝ)=(10000000004086717/10000000000000000 : ℝ) by norm_num, show 1+2*(16724010919/20000000000000000000 : ℝ)=(10000000016724010919/10000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(518032713559144553/100000000000000000000 : ℝ)+(16724010919/20000000000000000000 : ℝ) ≤ ((270294712897168640607/270310000000000000000 : ℝ)+(6317030289011/1351550000000000 : ℝ)*((6909/25000 : ℝ)+(121/20000 : ℝ)))^(8381/2048 : ℝ) := by
    rw [show (270294712897168640607/270310000000000000000 : ℝ)+(6317030289011/1351550000000000 : ℝ)*((6909/25000 : ℝ)+(121/20000 : ℝ))=(10012634064664739/10000000000000000 : ℝ) by norm_num, show 1+(518032713559144553/100000000000000000000 : ℝ)+(16724010919/20000000000000000000 : ℝ)=(25129508199294799787/25000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(518032713559144553/100000000000000000000 : ℝ) ≤ ((270294712897168640607/270310000000000000000 : ℝ)+2*(6317030289011/1351550000000000 : ℝ)*(6909/25000 : ℝ))^(8381/2048 : ℝ) := by
    rw [show (270294712897168640607/270310000000000000000 : ℝ)+2*(6317030289011/1351550000000000 : ℝ)*(6909/25000 : ℝ)=(10025268125242761/10000000000000000 : ℝ) by norm_num, show 1+2*(518032713559144553/100000000000000000000 : ℝ)=(50518032713559144553/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (270294712897168640607/270310000000000000000 : ℝ)*(X 1 0+X 2 0)+(6317030289011/1351550000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (121/20000 : ℝ)) (hi := (6909/25000 : ℝ)) (c := (270294712897168640607/270310000000000000000 : ℝ)) (alpha := (6317030289011/1351550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (270294712897168640607/270310000000000000000 : ℝ)*(X 0 1+X 2 1)+(6317030289011/1351550000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (121/20000 : ℝ)) (hi := (6909/25000 : ℝ)) (c := (270294712897168640607/270310000000000000000 : ℝ)) (alpha := (6317030289011/1351550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (270294712897168640607/270310000000000000000 : ℝ)*(X 0 2+X 1 2)+(6317030289011/1351550000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (121/20000 : ℝ)) (hi := (6909/25000 : ℝ)) (c := (270294712897168640607/270310000000000000000 : ℝ)) (alpha := (6317030289011/1351550000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-2078285297/10000000000 : ℝ)*X 0 0+(2844567483/5000000000 : ℝ)*X 0 1+(5011949243/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((541654781/1000000000 : ℝ)*X 1 0+(-2442866877/10000000000 : ℝ)*X 1 1+(5011949521/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2708273451/5000000000 : ℝ)*X 2 0+(5011950121/10000000000 : ℝ)*X 2 1+(-76339603/312500000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2156714459/5000000000 : ℝ)*X 0 0+(3685774297/10000000000 : ℝ)*X 0 1+(5045449087/10000000000 : ℝ)*X 0 2+(2156714459/5000000000 : ℝ)*X 1 0+(3685774297/10000000000 : ℝ)*X 1 1+(5045449087/10000000000 : ℝ)*X 1 2+(2156714459/5000000000 : ℝ)*X 2 0+(3685774297/10000000000 : ℝ)*X 2 1+(5045449087/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s1_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-519757043/2500000000 : ℝ)*X 0 0+(2510515347/5000000000 : ℝ)*X 0 1+(2839938341/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s1_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5242526043/10000000000 : ℝ)*X 1 0+(-354987823/2000000000 : ℝ)*X 1 1+(2839938747/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s1_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1310631469/2500000000 : ℝ)*X 2 0+(5679878247/10000000000 : ℝ)*X 2 1+(-887469127/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s1_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4314918939/10000000000 : ℝ)*X 0 0+(5027215463/10000000000 : ℝ)*X 0 1+(740872327/2000000000 : ℝ)*X 0 2+(4314918939/10000000000 : ℝ)*X 1 0+(5027215463/10000000000 : ℝ)*X 1 1+(740872327/2000000000 : ℝ)*X 1 2+(4314918939/10000000000 : ℝ)*X 2 0+(5027215463/10000000000 : ℝ)*X 2 1+(740872327/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s1_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (57141289444897490432786688597/6757750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (14718207/50000000000000 : ℝ)*(base1) + (2016620861/100000000000000 : ℝ)*(base19) + (1769071483/100000000000000 : ℝ)*(base23) + (329760711/100000000000000 : ℝ)*(upper3) + (112493507/100000000000000 : ℝ)*(upper5) + (553051338821143/50000000000000 : ℝ)*(major0) + (553051338821143/50000000000000 : ℝ)*(major1) + (553051338821143/50000000000000 : ℝ)*(major2) + (147671269319411/10000000000000 : ℝ)*(sp0) + (147672116384023/10000000000000 : ℝ)*(sp1) + (184590176423701/12500000000000 : ℝ)*(sp2) + (183868872466357/25000000000000 : ℝ)*(sp3) + (2103340679/20000000000000 : ℝ)*(sp4) + (6373666037/100000000000000 : ℝ)*(sp7) + (18387047324197/2500000000000 : ℝ)*(f.failure) + (1476723180461091/100000000000000 : ℝ)*(f.sum) + (382374848002557/135155000000000000000000000000 : ℝ)*base65 + (77640029098761053801/13515500000000000000000000000000000 : ℝ)*base67 + (68158119057444053801/13515500000000000000000000000000000 : ℝ)*base69 + (26806512940456053801/13515500000000000000000000000000000 : ℝ)*base71 + (881692088200057/135155000000000000000000000000 : ℝ)*base73 + (34988604931060946199/13515500000000000000000000000000000 : ℝ)*base76 + (30442207903658053801/13515500000000000000000000000000000 : ℝ)*base77 + (46411800839997946199/13515500000000000000000000000000000 : ℝ)*base80 + (855374405745027/135155000000000000000000000000 : ℝ)*base81 + (1464463/125000000000000000000 : ℝ)*base89 + (1464463/125000000000000000000 : ℝ)*base91 + (1464463/125000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (54104852206890231922614048429/6757750000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1198428437/50000000000000 : ℝ)*(base19) + (166315299/6250000000000 : ℝ)*(base23) + (51234611/50000000000000 : ℝ)*(upper2) + (368545567/100000000000000 : ℝ)*(upper3) + (59833709/25000000000000 : ℝ)*(upper5) + (1136872887134751/100000000000000 : ℝ)*(major0) + (1136872887134751/100000000000000 : ℝ)*(major1) + (1136872887134751/100000000000000 : ℝ)*(major2) + (11830191957/100000000000000 : ℝ)*(sp1) + (1919669921/12500000000000 : ℝ)*(sp2) + (189725443763461/12500000000000 : ℝ)*(sp4) + (1517789323058857/100000000000000 : ℝ)*(sp5) + (303557106340707/20000000000000 : ℝ)*(sp6) + (377970978641883/50000000000000 : ℝ)*(sp7) + (377970978641883/50000000000000 : ℝ)*(f.failure) + (189725443763461/12500000000000 : ℝ)*(f.sum) + (82593072108033/33788750000000000000000000000 : ℝ)*base65 + (77437426834878366143/27031000000000000000000000000000000 : ℝ)*base68 + (112260738588745633857/27031000000000000000000000000000000 : ℝ)*base69 + (78372712673006633857/27031000000000000000000000000000000 : ℝ)*base71 + (8467803161081/16894375000000000000000000000 : ℝ)*base74 + (12901925827836633857/27031000000000000000000000000000000 : ℝ)*base75 + (256048216998181633857/27031000000000000000000000000000000 : ℝ)*base77 + (151401310190890633857/27031000000000000000000000000000000 : ℝ)*base79 + (125389575115381/67577500000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base88 + (20788143/2500000000000000000000 : ℝ)*base90 + (20788143/2500000000000000000000 : ℝ)*base92 + (20788143/2500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1189_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75195779/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (6909/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (121/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1477/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (5057/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1189_s1 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1189_s2_0 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1064515337/5000000000 : ℝ)*x 0 + (5502104991/10000000000 : ℝ)*x 1 + (258333337/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1064515337/5000000000 : ℝ)^4191 ≤ (12911004479889/100000000000000 : ℝ)^3167 := by
    have hnat : (1064515337 : ℕ)^4191*100000000000000^3167 ≤ 12911004479889^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1064515337 5000000000 12911004479889 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5502104991/10000000000 : ℝ)^4191 ≤ (11338952724883/25000000000000 : ℝ)^3167 := by
    have hnat : (5502104991 : ℕ)^4191*25000000000000^3167 ≤ 11338952724883^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5502104991 10000000000 11338952724883 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (258333337/500000000 : ℝ)^4191 ≤ (10433296152421/25000000000000 : ℝ)^3167 := by
    have hnat : (258333337 : ℕ)^4191*25000000000000^3167 ≤ 10433296152421^3167*500000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      258333337 500000000 10433296152421 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1064515337/5000000000 : ℝ), (5502104991/10000000000 : ℝ), (258333337/500000000 : ℝ)] ![(12911004479889/100000000000000 : ℝ), (11338952724883/25000000000000 : ℝ), (10433296152421/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1064515337/5000000000 : ℝ)|^4191 ≤ (12911004479889/100000000000000 : ℝ)^3167
        have hw : |(-1064515337/5000000000 : ℝ)|=(1064515337/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5502104991/10000000000 : ℝ)|^4191 ≤ (11338952724883/25000000000000 : ℝ)^3167
        have hw : |(5502104991/10000000000 : ℝ)|=(5502104991/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(258333337/500000000 : ℝ)|^4191 ≤ (10433296152421/25000000000000 : ℝ)^3167
        have hw : |(258333337/500000000 : ℝ)|=(258333337/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s2_1 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5371872871/10000000000 : ℝ)*x 0 + (-1151556539/5000000000 : ℝ)*x 1 + (5166670683/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5371872871/10000000000 : ℝ)^4191 ≤ (2746288201003/6250000000000 : ℝ)^3167 := by
    have hnat : (5371872871 : ℕ)^4191*6250000000000^3167 ≤ 2746288201003^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5371872871 10000000000 2746288201003 6250000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1151556539/5000000000 : ℝ)^4191 ≤ (14326162009013/100000000000000 : ℝ)^3167 := by
    have hnat : (1151556539 : ℕ)^4191*100000000000000^3167 ≤ 14326162009013^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1151556539 5000000000 14326162009013 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5166670683/10000000000 : ℝ)^4191 ≤ (20866613378383/50000000000000 : ℝ)^3167 := by
    have hnat : (5166670683 : ℕ)^4191*50000000000000^3167 ≤ 20866613378383^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5166670683 10000000000 20866613378383 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5371872871/10000000000 : ℝ), (-1151556539/5000000000 : ℝ), (5166670683/10000000000 : ℝ)] ![(2746288201003/6250000000000 : ℝ), (14326162009013/100000000000000 : ℝ), (20866613378383/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5371872871/10000000000 : ℝ)|^4191 ≤ (2746288201003/6250000000000 : ℝ)^3167
        have hw : |(5371872871/10000000000 : ℝ)|=(5371872871/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1151556539/5000000000 : ℝ)|^4191 ≤ (14326162009013/100000000000000 : ℝ)^3167
        have hw : |(-1151556539/5000000000 : ℝ)|=(1151556539/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5166670683/10000000000 : ℝ)|^4191 ≤ (20866613378383/50000000000000 : ℝ)^3167
        have hw : |(5166670683/10000000000 : ℝ)|=(5166670683/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s2_2 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5371874407/10000000000 : ℝ)*x 0 + (1033333703/2000000000 : ℝ)*x 1 + (-1151556937/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5371874407/10000000000 : ℝ)^4191 ≤ (21970313921281/50000000000000 : ℝ)^3167 := by
    have hnat : (5371874407 : ℕ)^4191*50000000000000^3167 ≤ 21970313921281^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5371874407 10000000000 21970313921281 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1033333703/2000000000 : ℝ)^4191 ≤ (20866601791409/50000000000000 : ℝ)^3167 := by
    have hnat : (1033333703 : ℕ)^4191*50000000000000^3167 ≤ 20866601791409^3167*2000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1033333703 2000000000 20866601791409 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1151556937/5000000000 : ℝ)^4191 ≤ (7163084280683/50000000000000 : ℝ)^3167 := by
    have hnat : (1151556937 : ℕ)^4191*50000000000000^3167 ≤ 7163084280683^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1151556937 5000000000 7163084280683 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5371874407/10000000000 : ℝ), (1033333703/2000000000 : ℝ), (-1151556937/5000000000 : ℝ)] ![(21970313921281/50000000000000 : ℝ), (20866601791409/50000000000000 : ℝ), (7163084280683/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5371874407/10000000000 : ℝ)|^4191 ≤ (21970313921281/50000000000000 : ℝ)^3167
        have hw : |(5371874407/10000000000 : ℝ)|=(5371874407/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1033333703/2000000000 : ℝ)|^4191 ≤ (20866601791409/50000000000000 : ℝ)^3167
        have hw : |(1033333703/2000000000 : ℝ)|=(1033333703/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1151556937/5000000000 : ℝ)|^4191 ≤ (7163084280683/50000000000000 : ℝ)^3167
        have hw : |(-1151556937/5000000000 : ℝ)|=(1151556937/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s2_3 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4348358129/10000000000 : ℝ)*x 0 + (1006098019/2500000000 : ℝ)*x 1 + (4697891157/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4348358129/10000000000 : ℝ)^4191 ≤ (830469043869/2500000000000 : ℝ)^3167 := by
    have hnat : (4348358129 : ℕ)^4191*2500000000000^3167 ≤ 830469043869^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4348358129 10000000000 830469043869 2500000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1006098019/2500000000 : ℝ)^4191 ≤ (5996754785231/20000000000000 : ℝ)^3167 := by
    have hnat : (1006098019 : ℕ)^4191*20000000000000^3167 ≤ 5996754785231^3167*2500000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1006098019 2500000000 5996754785231 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4697891157/10000000000 : ℝ)^4191 ≤ (9199366075487/25000000000000 : ℝ)^3167 := by
    have hnat : (4697891157 : ℕ)^4191*25000000000000^3167 ≤ 9199366075487^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4697891157 10000000000 9199366075487 25000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4348358129/10000000000 : ℝ), (1006098019/2500000000 : ℝ), (4697891157/10000000000 : ℝ)] ![(830469043869/2500000000000 : ℝ), (5996754785231/20000000000000 : ℝ), (9199366075487/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4348358129/10000000000 : ℝ)|^4191 ≤ (830469043869/2500000000000 : ℝ)^3167
        have hw : |(4348358129/10000000000 : ℝ)|=(4348358129/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1006098019/2500000000 : ℝ)|^4191 ≤ (5996754785231/20000000000000 : ℝ)^3167
        have hw : |(1006098019/2500000000 : ℝ)|=(1006098019/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4697891157/10000000000 : ℝ)|^4191 ≤ (9199366075487/25000000000000 : ℝ)^3167
        have hw : |(4697891157/10000000000 : ℝ)|=(4697891157/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s2_4 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2129120081/10000000000 : ℝ)*x 0 + (5168906031/10000000000 : ℝ)*x 1 + (5499844707/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2129120081/10000000000 : ℝ)^4191 ≤ (2582344396069/20000000000000 : ℝ)^3167 := by
    have hnat : (2129120081 : ℕ)^4191*20000000000000^3167 ≤ 2582344396069^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2129120081 10000000000 2582344396069 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5168906031/10000000000 : ℝ)^4191 ≤ (8351424453287/20000000000000 : ℝ)^3167 := by
    have hnat : (5168906031 : ℕ)^4191*20000000000000^3167 ≤ 8351424453287^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5168906031 10000000000 8351424453287 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5499844707/10000000000 : ℝ)^4191 ≤ (45331155739589/100000000000000 : ℝ)^3167 := by
    have hnat : (5499844707 : ℕ)^4191*100000000000000^3167 ≤ 45331155739589^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5499844707 10000000000 45331155739589 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2129120081/10000000000 : ℝ), (5168906031/10000000000 : ℝ), (5499844707/10000000000 : ℝ)] ![(2582344396069/20000000000000 : ℝ), (8351424453287/20000000000000 : ℝ), (45331155739589/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2129120081/10000000000 : ℝ)|^4191 ≤ (2582344396069/20000000000000 : ℝ)^3167
        have hw : |(-2129120081/10000000000 : ℝ)|=(2129120081/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5168906031/10000000000 : ℝ)|^4191 ≤ (8351424453287/20000000000000 : ℝ)^3167
        have hw : |(5168906031/10000000000 : ℝ)|=(5168906031/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5499844707/10000000000 : ℝ)|^4191 ≤ (45331155739589/100000000000000 : ℝ)^3167
        have hw : |(5499844707/10000000000 : ℝ)|=(5499844707/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s2_5 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2643250327/5000000000 : ℝ)*x 0 + (-984968747/5000000000 : ℝ)*x 1 + (5499844719/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2643250327/5000000000 : ℝ)^4191 ≤ (4301887803007/10000000000000 : ℝ)^3167 := by
    have hnat : (2643250327 : ℕ)^4191*10000000000000^3167 ≤ 4301887803007^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2643250327 5000000000 4301887803007 10000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (984968747/5000000000 : ℝ)^4191 ≤ (291249152257/2500000000000 : ℝ)^3167 := by
    have hnat : (984968747 : ℕ)^4191*2500000000000^3167 ≤ 291249152257^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      984968747 5000000000 291249152257 2500000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5499844719/10000000000 : ℝ)^4191 ≤ (45331155870477/100000000000000 : ℝ)^3167 := by
    have hnat : (5499844719 : ℕ)^4191*100000000000000^3167 ≤ 45331155870477^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5499844719 10000000000 45331155870477 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2643250327/5000000000 : ℝ), (-984968747/5000000000 : ℝ), (5499844719/10000000000 : ℝ)] ![(4301887803007/10000000000000 : ℝ), (291249152257/2500000000000 : ℝ), (45331155870477/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2643250327/5000000000 : ℝ)|^4191 ≤ (4301887803007/10000000000000 : ℝ)^3167
        have hw : |(2643250327/5000000000 : ℝ)|=(2643250327/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-984968747/5000000000 : ℝ)|^4191 ≤ (291249152257/2500000000000 : ℝ)^3167
        have hw : |(-984968747/5000000000 : ℝ)|=(984968747/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5499844719/10000000000 : ℝ)|^4191 ≤ (45331155870477/100000000000000 : ℝ)^3167
        have hw : |(5499844719/10000000000 : ℝ)|=(5499844719/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s2_6 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2643250407/5000000000 : ℝ)*x 0 + (5499844727/10000000000 : ℝ)*x 1 + (-1969937261/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2643250407/5000000000 : ℝ)^4191 ≤ (860377595061/2000000000000 : ℝ)^3167 := by
    have hnat : (2643250407 : ℕ)^4191*2000000000000^3167 ≤ 860377595061^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2643250407 5000000000 860377595061 2000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5499844727/10000000000 : ℝ)^4191 ≤ (9066231191547/20000000000000 : ℝ)^3167 := by
    have hnat : (5499844727 : ℕ)^4191*20000000000000^3167 ≤ 9066231191547^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5499844727 10000000000 9066231191547 20000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1969937261/10000000000 : ℝ)^4191 ≤ (5824982133407/50000000000000 : ℝ)^3167 := by
    have hnat : (1969937261 : ℕ)^4191*50000000000000^3167 ≤ 5824982133407^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1969937261 10000000000 5824982133407 50000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2643250407/5000000000 : ℝ), (5499844727/10000000000 : ℝ), (-1969937261/10000000000 : ℝ)] ![(860377595061/2000000000000 : ℝ), (9066231191547/20000000000000 : ℝ), (5824982133407/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2643250407/5000000000 : ℝ)|^4191 ≤ (860377595061/2000000000000 : ℝ)^3167
        have hw : |(2643250407/5000000000 : ℝ)|=(2643250407/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5499844727/10000000000 : ℝ)|^4191 ≤ (9066231191547/20000000000000 : ℝ)^3167
        have hw : |(5499844727/10000000000 : ℝ)|=(5499844727/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1969937261/10000000000 : ℝ)|^4191 ≤ (5824982133407/50000000000000 : ℝ)^3167
        have hw : |(-1969937261/10000000000 : ℝ)|=(1969937261/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1189_s2_7 (p : ℝ) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2174269891/5000000000 : ℝ)*x 0 + (4693397713/10000000000 : ℝ)*x 1 + (4028928243/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2174269891/5000000000 : ℝ)^4191 ≤ (4152574772493/12500000000000 : ℝ)^3167 := by
    have hnat : (2174269891 : ℕ)^4191*12500000000000^3167 ≤ 4152574772493^3167*5000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2174269891 5000000000 4152574772493 12500000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4693397713/10000000000 : ℝ)^4191 ≤ (36750895324941/100000000000000 : ℝ)^3167 := by
    have hnat : (4693397713 : ℕ)^4191*100000000000000^3167 ≤ 36750895324941^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4693397713 10000000000 36750895324941 100000000000000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4028928243/10000000000 : ℝ)^4191 ≤ (58649426731/195312500000 : ℝ)^3167 := by
    have hnat : (4028928243 : ℕ)^4191*195312500000^3167 ≤ 58649426731^3167*10000000000^4191 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4028928243 10000000000 58649426731 195312500000 4191 3167 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4191/1024 : ℝ)) 4191 3167 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2174269891/5000000000 : ℝ), (4693397713/10000000000 : ℝ), (4028928243/10000000000 : ℝ)] ![(4152574772493/12500000000000 : ℝ), (36750895324941/100000000000000 : ℝ), (58649426731/195312500000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2174269891/5000000000 : ℝ)|^4191 ≤ (4152574772493/12500000000000 : ℝ)^3167
        have hw : |(2174269891/5000000000 : ℝ)|=(2174269891/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4693397713/10000000000 : ℝ)|^4191 ≤ (36750895324941/100000000000000 : ℝ)^3167
        have hw : |(4693397713/10000000000 : ℝ)|=(4693397713/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4028928243/10000000000 : ℝ)|^4191 ≤ (58649426731/195312500000 : ℝ)^3167
        have hw : |(4028928243/10000000000 : ℝ)|=(4028928243/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1189_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75195779/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (5057/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1477/25000 : ℝ)*pair X i i ≤ pair X i h) :
    (9277/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (16367/100000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (5057/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (1477/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (5057/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (1477/25000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (5057/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (1477/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (5057/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (1477/25000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (5057/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (1477/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (5057/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (1477/25000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (1477/25000 : ℝ) ^ (8381/2048 : ℝ) ≤ (938391661285181/100000000000000000000 : ℝ) := by
    have hpowers : (1477/25000 : ℝ)^8381 ≤ (938391661285181/100000000000000000000 : ℝ)^2048 := by
      have hnat : (1477 : ℕ)^8381*100000000000000000000^2048 ≤ 938391661285181^2048*25000^8381 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1477 25000 938391661285181 100000000000000000000 8381 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1477/25000 : ℝ)) (X := (938391661285181/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hpowhi : (5057/25000 : ℝ) ^ (8381/2048 : ℝ) ≤ (144464633097607161/100000000000000000000 : ℝ) := by
    have hpowers : (5057/25000 : ℝ)^8381 ≤ (144464633097607161/100000000000000000000 : ℝ)^2048 := by
      have hnat : (5057 : ℕ)^8381*100000000000000000000^2048 ≤ 144464633097607161^2048*25000^8381 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5057 25000 144464633097607161 100000000000000000000 8381 2048 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (5057/25000 : ℝ)) (X := (144464633097607161/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner00 : (50000938391661285181/50000000000000000000 : ℝ) ≤ (625002866323373/625000000000000 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (50000938391661285181/50000000000000000000 : ℝ)^2048 ≤ (625002866323373/625000000000000 : ℝ)^8381 := by
      have hnat : (50000938391661285181 : ℕ)^2048*625000000000000^8381 ≤ 625002866323373^8381*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50000938391661285181 50000000000000000000 625002866323373 625000000000000 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (625002866323373/625000000000000 : ℝ)) (X := (50000938391661285181/50000000000000000000 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner10 : (50072701512379446171/50000000000000000000 : ℝ) ≤ (2000710230145241/2000000000000000 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (50072701512379446171/50000000000000000000 : ℝ)^2048 ≤ (2000710230145241/2000000000000000 : ℝ)^8381 := by
      have hnat : (50072701512379446171 : ℕ)^2048*2000000000000000^8381 ≤ 2000710230145241^8381*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50072701512379446171 50000000000000000000 2000710230145241 2000000000000000 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000710230145241/2000000000000000 : ℝ)) (X := (50072701512379446171/50000000000000000000 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have hcorner11 : (50144464633097607161/50000000000000000000 : ℝ) ≤ (5003528220139221/5000000000000000 : ℝ) ^ (8381/2048 : ℝ) := by
    have hpowers : (50144464633097607161/50000000000000000000 : ℝ)^2048 ≤ (5003528220139221/5000000000000000 : ℝ)^8381 := by
      have hnat : (50144464633097607161 : ℕ)^2048*5000000000000000^8381 ≤ 5003528220139221^8381*50000000000000000000^2048 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50144464633097607161 50000000000000000000 5003528220139221 5000000000000000 2048 8381 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5003528220139221/5000000000000000 : ℝ)) (X := (50144464633097607161/50000000000000000000 : ℝ)) (by norm_num) 8381 2048 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(938391661285181/100000000000000000000 : ℝ) ≤ ((17894904778832748671/17900000000000000000 : ℝ)+2*(3505289552237/1432000000000000 : ℝ)*(1477/25000 : ℝ))^(8381/2048 : ℝ) := by
    rw [show (17894904778832748671/17900000000000000000 : ℝ)+2*(3505289552237/1432000000000000 : ℝ)*(1477/25000 : ℝ)=(625002866323373/625000000000000 : ℝ) by norm_num, show 1+2*(938391661285181/100000000000000000000 : ℝ)=(50000938391661285181/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(144464633097607161/100000000000000000000 : ℝ)+(938391661285181/100000000000000000000 : ℝ) ≤ ((17894904778832748671/17900000000000000000 : ℝ)+(3505289552237/1432000000000000 : ℝ)*((5057/25000 : ℝ)+(1477/25000 : ℝ)))^(8381/2048 : ℝ) := by
    rw [show (17894904778832748671/17900000000000000000 : ℝ)+(3505289552237/1432000000000000 : ℝ)*((5057/25000 : ℝ)+(1477/25000 : ℝ))=(2000710230145241/2000000000000000 : ℝ) by norm_num, show 1+(144464633097607161/100000000000000000000 : ℝ)+(938391661285181/100000000000000000000 : ℝ)=(50072701512379446171/50000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(144464633097607161/100000000000000000000 : ℝ) ≤ ((17894904778832748671/17900000000000000000 : ℝ)+2*(3505289552237/1432000000000000 : ℝ)*(5057/25000 : ℝ))^(8381/2048 : ℝ) := by
    rw [show (17894904778832748671/17900000000000000000 : ℝ)+2*(3505289552237/1432000000000000 : ℝ)*(5057/25000 : ℝ)=(5003528220139221/5000000000000000 : ℝ) by norm_num, show 1+2*(144464633097607161/100000000000000000000 : ℝ)=(50144464633097607161/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (17894904778832748671/17900000000000000000 : ℝ)*(X 1 0+X 2 0)+(3505289552237/1432000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (1477/25000 : ℝ)) (hi := (5057/25000 : ℝ)) (c := (17894904778832748671/17900000000000000000 : ℝ)) (alpha := (3505289552237/1432000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (17894904778832748671/17900000000000000000 : ℝ)*(X 0 1+X 2 1)+(3505289552237/1432000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (1477/25000 : ℝ)) (hi := (5057/25000 : ℝ)) (c := (17894904778832748671/17900000000000000000 : ℝ)) (alpha := (3505289552237/1432000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (17894904778832748671/17900000000000000000 : ℝ)*(X 0 2+X 1 2)+(3505289552237/1432000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (8381/2048 : ℝ)) (lo := (1477/25000 : ℝ)) (hi := (5057/25000 : ℝ)) (c := (17894904778832748671/17900000000000000000 : ℝ)) (alpha := (3505289552237/1432000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1064515337/5000000000 : ℝ)*X 0 0+(5502104991/10000000000 : ℝ)*X 0 1+(258333337/500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5371872871/10000000000 : ℝ)*X 1 0+(-1151556539/5000000000 : ℝ)*X 1 1+(5166670683/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5371874407/10000000000 : ℝ)*X 2 0+(1033333703/2000000000 : ℝ)*X 2 1+(-1151556937/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4348358129/10000000000 : ℝ)*X 0 0+(1006098019/2500000000 : ℝ)*X 0 1+(4697891157/10000000000 : ℝ)*X 0 2+(4348358129/10000000000 : ℝ)*X 1 0+(1006098019/2500000000 : ℝ)*X 1 1+(4697891157/10000000000 : ℝ)*X 1 2+(4348358129/10000000000 : ℝ)*X 2 0+(1006098019/2500000000 : ℝ)*X 2 1+(4697891157/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s2_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2129120081/10000000000 : ℝ)*X 0 0+(5168906031/10000000000 : ℝ)*X 0 1+(5499844707/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s2_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2643250327/5000000000 : ℝ)*X 1 0+(-984968747/5000000000 : ℝ)*X 1 1+(5499844719/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s2_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2643250407/5000000000 : ℝ)*X 2 0+(5499844727/10000000000 : ℝ)*X 2 1+(-1969937261/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s2_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2174269891/5000000000 : ℝ)*X 0 0+(4693397713/10000000000 : ℝ)*X 0 1+(4028928243/10000000000 : ℝ)*X 0 2+(2174269891/5000000000 : ℝ)*X 1 0+(4693397713/10000000000 : ℝ)*X 1 1+(4028928243/10000000000 : ℝ)*X 1 2+(2174269891/5000000000 : ℝ)*X 2 0+(4693397713/10000000000 : ℝ)*X 2 1+(4028928243/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1189_s2_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (515967950242282677131948061/55937500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (280537263/20000000000000 : ℝ)*(base19) + (1865825943/100000000000000 : ℝ)*(base23) + (50463657/100000000000000 : ℝ)*(upper2) + (160088667/25000000000000 : ℝ)*(upper3) + (259591179/100000000000000 : ℝ)*(upper4) + (139564585209899/6250000000000 : ℝ)*(major0) + (139564585209899/6250000000000 : ℝ)*(major1) + (139564585209899/6250000000000 : ℝ)*(major2) + (1490608517909329/50000000000000 : ℝ)*(sp0) + (74531301091123/2500000000000 : ℝ)*(sp1) + (745312895126323/25000000000000 : ℝ)*(sp2) + (742397043094247/50000000000000 : ℝ)*(sp3) + (568914259/1562500000000 : ℝ)*(sp4) + (1180420631/6250000000000 : ℝ)*(sp7) + (148481297291859/10000000000000 : ℝ)*(f.failure) + (1490626723165617/50000000000000 : ℝ)*(f.sum) + (13616854614687/4475000000000000000000000000 : ℝ)*base66 + (268207640147168271/111875000000000000000000000000000 : ℝ)*base68 + (1263728123302168271/111875000000000000000000000000000 : ℝ)*base70 + (897806599127168271/111875000000000000000000000000000 : ℝ)*base72 + (7596581544137/4475000000000000000000000000 : ℝ)*base74 + (748578452822168271/111875000000000000000000000000000 : ℝ)*base76 + (1403246272749668271/111875000000000000000000000000000 : ℝ)*base78 + (282394894418418271/111875000000000000000000000000000 : ℝ)*base80 + (28558588864987/4475000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base87 + (7863161/500000000000000000000 : ℝ)*base89 + (7863161/500000000000000000000 : ℝ)*base91 + (7863161/500000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (404729946568378506558591579/55937500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (174380359/10000000000000 : ℝ)*(base19) + (1904488873/100000000000000 : ℝ)*(base23) + (1478341/20000000000000 : ℝ)*(upper2) + (108747821/50000000000000 : ℝ)*(upper3) + (151480793/100000000000000 : ℝ)*(upper5) + (141458379720083/6250000000000 : ℝ)*(major0) + (141458379720083/6250000000000 : ℝ)*(major1) + (141458379720083/6250000000000 : ℝ)*(major2) + (17134261313/100000000000000 : ℝ)*(sp1) + (20555101353/100000000000000 : ℝ)*(sp2) + (3021707055928873/100000000000000 : ℝ)*(sp4) + (302168817786397/10000000000000 : ℝ)*(sp5) + (377710574542331/12500000000000 : ℝ)*(sp6) + (1504960853933921/100000000000000 : ℝ)*(sp7) + (1504960853933921/100000000000000 : ℝ)*(f.failure) + (3021707055928873/100000000000000 : ℝ)*(f.sum) + (2051749894013/559375000000000000000000000 : ℝ)*base66 + (238214631951147193/111875000000000000000000000000000 : ℝ)*base67 + (512477836650102807/111875000000000000000000000000000 : ℝ)*base70 + (13830805369272193/111875000000000000000000000000000 : ℝ)*base71 + (10488804061073/2237500000000000000000000000 : ℝ)*base73 + (927034676426352807/111875000000000000000000000000000 : ℝ)*base76 + (868399350293227807/111875000000000000000000000000000 : ℝ)*base78 + (1320358150681352807/111875000000000000000000000000000 : ℝ)*base80 + (2075524672749/1118750000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base87 + (4119459/5000000000000000000000 : ℝ)*base89 + (4119459/5000000000000000000000 : ℝ)*base91 + (4119459/5000000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1189_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75195779/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (5057/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1477/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (9277/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16367/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1189_s2 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1189_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75195779/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (9277/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16367/100000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1189_s0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1189_s1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1189_s2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (8381/2048 : ℝ) ≤ p) (hpb : p ≤ (4191/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75195779/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (9277/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16367/100000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1189_b0 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
