-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c302052_s1
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:17:20.604151+00:00
-- url     : https://prove2.me/submissions/7907b1b3-9139-4095-b571-420cc6c8a06d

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
theorem collision_support_c302052_s1_s1_0 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-146007607/1000000000 : ℝ)*x 0 + (3316953197/10000000000 : ℝ)*x 1 + (-375106517/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (146007607/1000000000 : ℝ)^67 ≤ (7983967712019/100000000000000 : ℝ)^51 := by
    have hnat : (146007607 : ℕ)^67*100000000000000^51 ≤ 7983967712019^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      146007607 1000000000 7983967712019 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3316953197/10000000000 : ℝ)^67 ≤ (2346297399127/10000000000000 : ℝ)^51 := by
    have hnat : (3316953197 : ℕ)^67*10000000000000^51 ≤ 2346297399127^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3316953197 10000000000 2346297399127 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (375106517/500000000 : ℝ)^67 ≤ (68553058284941/100000000000000 : ℝ)^51 := by
    have hnat : (375106517 : ℕ)^67*100000000000000^51 ≤ 68553058284941^51*500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      375106517 500000000 68553058284941 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-146007607/1000000000 : ℝ), (3316953197/10000000000 : ℝ), (-375106517/500000000 : ℝ)] ![(7983967712019/100000000000000 : ℝ), (2346297399127/10000000000000 : ℝ), (68553058284941/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-146007607/1000000000 : ℝ)|^67 ≤ (7983967712019/100000000000000 : ℝ)^51
        have hw : |(-146007607/1000000000 : ℝ)|=(146007607/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3316953197/10000000000 : ℝ)|^67 ≤ (2346297399127/10000000000000 : ℝ)^51
        have hw : |(3316953197/10000000000 : ℝ)|=(3316953197/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-375106517/500000000 : ℝ)|^67 ≤ (68553058284941/100000000000000 : ℝ)^51
        have hw : |(-375106517/500000000 : ℝ)|=(375106517/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1183082181/2500000000 : ℝ)*x 0 + (-2919024121/10000000000 : ℝ)*x 1 + (-2617981219/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1183082181/2500000000 : ℝ)^67 ≤ (37422915568829/100000000000000 : ℝ)^51 := by
    have hnat : (1183082181 : ℕ)^67*100000000000000^51 ≤ 37422915568829^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1183082181 2500000000 37422915568829 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2919024121/10000000000 : ℝ)^67 ≤ (19836685776937/100000000000000 : ℝ)^51 := by
    have hnat : (2919024121 : ℕ)^67*100000000000000^51 ≤ 19836685776937^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2919024121 10000000000 19836685776937 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2617981219/5000000000 : ℝ)^67 ≤ (1335637457601/3125000000000 : ℝ)^51 := by
    have hnat : (2617981219 : ℕ)^67*3125000000000^51 ≤ 1335637457601^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2617981219 5000000000 1335637457601 3125000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1183082181/2500000000 : ℝ), (-2919024121/10000000000 : ℝ), (-2617981219/5000000000 : ℝ)] ![(37422915568829/100000000000000 : ℝ), (19836685776937/100000000000000 : ℝ), (1335637457601/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1183082181/2500000000 : ℝ)|^67 ≤ (37422915568829/100000000000000 : ℝ)^51
        have hw : |(1183082181/2500000000 : ℝ)|=(1183082181/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2919024121/10000000000 : ℝ)|^67 ≤ (19836685776937/100000000000000 : ℝ)^51
        have hw : |(-2919024121/10000000000 : ℝ)|=(2919024121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2617981219/5000000000 : ℝ)|^67 ≤ (1335637457601/3125000000000 : ℝ)^51
        have hw : |(-2617981219/5000000000 : ℝ)|=(2617981219/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_2 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5062090597/10000000000 : ℝ)*x 0 + (383380267/625000000 : ℝ)*x 1 + (1247513189/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5062090597/10000000000 : ℝ)^67 ≤ (8177125559371/20000000000000 : ℝ)^51 := by
    have hnat : (5062090597 : ℕ)^67*20000000000000^51 ≤ 8177125559371^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5062090597 10000000000 8177125559371 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (383380267/625000000 : ℝ)^67 ≤ (52621281543273/100000000000000 : ℝ)^51 := by
    have hnat : (383380267 : ℕ)^67*100000000000000^51 ≤ 52621281543273^51*625000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      383380267 625000000 52621281543273 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1247513189/10000000000 : ℝ)^67 ≤ (129861812979/2000000000000 : ℝ)^51 := by
    have hnat : (1247513189 : ℕ)^67*2000000000000^51 ≤ 129861812979^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1247513189 10000000000 129861812979 2000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5062090597/10000000000 : ℝ), (383380267/625000000 : ℝ), (1247513189/10000000000 : ℝ)] ![(8177125559371/20000000000000 : ℝ), (52621281543273/100000000000000 : ℝ), (129861812979/2000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5062090597/10000000000 : ℝ)|^67 ≤ (8177125559371/20000000000000 : ℝ)^51
        have hw : |(5062090597/10000000000 : ℝ)|=(5062090597/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(383380267/625000000 : ℝ)|^67 ≤ (52621281543273/100000000000000 : ℝ)^51
        have hw : |(383380267/625000000 : ℝ)|=(383380267/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1247513189/10000000000 : ℝ)|^67 ≤ (129861812979/2000000000000 : ℝ)^51
        have hw : |(1247513189/10000000000 : ℝ)|=(1247513189/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_7 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1038793923/10000000000 : ℝ)*x 0 + (1608370683/10000000000 : ℝ)*x 1 + (-356076593/400000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1038793923/10000000000 : ℝ)^67 ≤ (319057987637/6250000000000 : ℝ)^51 := by
    have hnat : (1038793923 : ℕ)^67*6250000000000^51 ≤ 319057987637^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1038793923 10000000000 319057987637 6250000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1608370683/10000000000 : ℝ)^67 ≤ (9065865124181/100000000000000 : ℝ)^51 := by
    have hnat : (1608370683 : ℕ)^67*100000000000000^51 ≤ 9065865124181^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1608370683 10000000000 9065865124181 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (356076593/400000000 : ℝ)^67 ≤ (4291460353309/5000000000000 : ℝ)^51 := by
    have hnat : (356076593 : ℕ)^67*5000000000000^51 ≤ 4291460353309^51*400000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      356076593 400000000 4291460353309 5000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1038793923/10000000000 : ℝ), (1608370683/10000000000 : ℝ), (-356076593/400000000 : ℝ)] ![(319057987637/6250000000000 : ℝ), (9065865124181/100000000000000 : ℝ), (4291460353309/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1038793923/10000000000 : ℝ)|^67 ≤ (319057987637/6250000000000 : ℝ)^51
        have hw : |(-1038793923/10000000000 : ℝ)|=(1038793923/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1608370683/10000000000 : ℝ)|^67 ≤ (9065865124181/100000000000000 : ℝ)^51
        have hw : |(1608370683/10000000000 : ℝ)|=(1608370683/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-356076593/400000000 : ℝ)|^67 ≤ (4291460353309/5000000000000 : ℝ)^51
        have hw : |(-356076593/400000000 : ℝ)|=(356076593/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_8 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (841130097/2500000000 : ℝ)*x 0 + (-199817291/1000000000 : ℝ)*x 1 + (-7122929251/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (841130097/2500000000 : ℝ)^67 ≤ (23905999284831/100000000000000 : ℝ)^51 := by
    have hnat : (841130097 : ℕ)^67*100000000000000^51 ≤ 23905999284831^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      841130097 2500000000 23905999284831 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (199817291/1000000000 : ℝ)^67 ≤ (602828584447/5000000000000 : ℝ)^51 := by
    have hnat : (199817291 : ℕ)^67*5000000000000^51 ≤ 602828584447^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      199817291 1000000000 602828584447 5000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (7122929251/10000000000 : ℝ)^67 ≤ (64037429003873/100000000000000 : ℝ)^51 := by
    have hnat : (7122929251 : ℕ)^67*100000000000000^51 ≤ 64037429003873^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7122929251 10000000000 64037429003873 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(841130097/2500000000 : ℝ), (-199817291/1000000000 : ℝ), (-7122929251/10000000000 : ℝ)] ![(23905999284831/100000000000000 : ℝ), (602828584447/5000000000000 : ℝ), (64037429003873/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(841130097/2500000000 : ℝ)|^67 ≤ (23905999284831/100000000000000 : ℝ)^51
        have hw : |(841130097/2500000000 : ℝ)|=(841130097/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-199817291/1000000000 : ℝ)|^67 ≤ (602828584447/5000000000000 : ℝ)^51
        have hw : |(-199817291/1000000000 : ℝ)|=(199817291/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-7122929251/10000000000 : ℝ)|^67 ≤ (64037429003873/100000000000000 : ℝ)^51
        have hw : |(-7122929251/10000000000 : ℝ)|=(7122929251/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_9 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (3736946087/10000000000 : ℝ)*x 0 + (243297439/312500000 : ℝ)*x 1 + (99682277/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (3736946087/10000000000 : ℝ)^67 ≤ (2744128636857/10000000000000 : ℝ)^51 := by
    have hnat : (3736946087 : ℕ)^67*10000000000000^51 ≤ 2744128636857^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3736946087 10000000000 2744128636857 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (243297439/312500000 : ℝ)^67 ≤ (35987497087609/50000000000000 : ℝ)^51 := by
    have hnat : (243297439 : ℕ)^67*50000000000000^51 ≤ 35987497087609^51*312500000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      243297439 312500000 35987497087609 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (99682277/5000000000 : ℝ)^67 ≤ (72964931099/12500000000000 : ℝ)^51 := by
    have hnat : (99682277 : ℕ)^67*12500000000000^51 ≤ 72964931099^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      99682277 5000000000 72964931099 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(3736946087/10000000000 : ℝ), (243297439/312500000 : ℝ), (99682277/5000000000 : ℝ)] ![(2744128636857/10000000000000 : ℝ), (35987497087609/50000000000000 : ℝ), (72964931099/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(3736946087/10000000000 : ℝ)|^67 ≤ (2744128636857/10000000000000 : ℝ)^51
        have hw : |(3736946087/10000000000 : ℝ)|=(3736946087/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(243297439/312500000 : ℝ)|^67 ≤ (35987497087609/50000000000000 : ℝ)^51
        have hw : |(243297439/312500000 : ℝ)|=(243297439/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(99682277/5000000000 : ℝ)|^67 ≤ (72964931099/12500000000000 : ℝ)^51
        have hw : |(99682277/5000000000 : ℝ)|=(99682277/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_13 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4430053519/10000000000 : ℝ)*x 0 + (7183134381/10000000000 : ℝ)*x 1 + (-28559207/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4430053519/10000000000 : ℝ)^67 ≤ (34314561589587/100000000000000 : ℝ)^51 := by
    have hnat : (4430053519 : ℕ)^67*100000000000000^51 ≤ 34314561589587^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4430053519 10000000000 34314561589587 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7183134381/10000000000 : ℝ)^67 ≤ (64749441641711/100000000000000 : ℝ)^51 := by
    have hnat : (7183134381 : ℕ)^67*100000000000000^51 ≤ 64749441641711^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7183134381 10000000000 64749441641711 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (28559207/1000000000 : ℝ)^67 ≤ (233999190531/25000000000000 : ℝ)^51 := by
    have hnat : (28559207 : ℕ)^67*25000000000000^51 ≤ 233999190531^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      28559207 1000000000 233999190531 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4430053519/10000000000 : ℝ), (7183134381/10000000000 : ℝ), (-28559207/1000000000 : ℝ)] ![(34314561589587/100000000000000 : ℝ), (64749441641711/100000000000000 : ℝ), (233999190531/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4430053519/10000000000 : ℝ)|^67 ≤ (34314561589587/100000000000000 : ℝ)^51
        have hw : |(4430053519/10000000000 : ℝ)|=(4430053519/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7183134381/10000000000 : ℝ)|^67 ≤ (64749441641711/100000000000000 : ℝ)^51
        have hw : |(7183134381/10000000000 : ℝ)|=(7183134381/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-28559207/1000000000 : ℝ)|^67 ≤ (233999190531/25000000000000 : ℝ)^51
        have hw : |(-28559207/1000000000 : ℝ)|=(28559207/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_14 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-257090279/10000000000 : ℝ)*x 0 + (362444711/2000000000 : ℝ)*x 1 + (-9118278223/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (257090279/10000000000 : ℝ)^67 ≤ (815246604227/100000000000000 : ℝ)^51 := by
    have hnat : (257090279 : ℕ)^67*100000000000000^51 ≤ 815246604227^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      257090279 10000000000 815246604227 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (362444711/2000000000 : ℝ)^67 ≤ (1060459031663/10000000000000 : ℝ)^51 := by
    have hnat : (362444711 : ℕ)^67*10000000000000^51 ≤ 1060459031663^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      362444711 2000000000 1060459031663 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (9118278223/10000000000 : ℝ)^67 ≤ (44290081538427/50000000000000 : ℝ)^51 := by
    have hnat : (9118278223 : ℕ)^67*50000000000000^51 ≤ 44290081538427^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      9118278223 10000000000 44290081538427 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-257090279/10000000000 : ℝ), (362444711/2000000000 : ℝ), (-9118278223/10000000000 : ℝ)] ![(815246604227/100000000000000 : ℝ), (1060459031663/10000000000000 : ℝ), (44290081538427/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-257090279/10000000000 : ℝ)|^67 ≤ (815246604227/100000000000000 : ℝ)^51
        have hw : |(-257090279/10000000000 : ℝ)|=(257090279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(362444711/2000000000 : ℝ)|^67 ≤ (1060459031663/10000000000000 : ℝ)^51
        have hw : |(362444711/2000000000 : ℝ)|=(362444711/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-9118278223/10000000000 : ℝ)|^67 ≤ (44290081538427/50000000000000 : ℝ)^51
        have hw : |(-9118278223/10000000000 : ℝ)|=(9118278223/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_15 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1454558847/5000000000 : ℝ)*x 0 + (-290950847/1250000000 : ℝ)*x 1 + (-144959961/200000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1454558847/5000000000 : ℝ)^67 ≤ (19748292006059/100000000000000 : ℝ)^51 := by
    have hnat : (1454558847 : ℕ)^67*100000000000000^51 ≤ 19748292006059^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1454558847 5000000000 19748292006059 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (290950847/1250000000 : ℝ)^67 ≤ (920816384111/6250000000000 : ℝ)^51 := by
    have hnat : (290950847 : ℕ)^67*6250000000000^51 ≤ 920816384111^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      290950847 1250000000 920816384111 6250000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (144959961/200000000 : ℝ)^67 ≤ (32759322914303/50000000000000 : ℝ)^51 := by
    have hnat : (144959961 : ℕ)^67*50000000000000^51 ≤ 32759322914303^51*200000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      144959961 200000000 32759322914303 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1454558847/5000000000 : ℝ), (-290950847/1250000000 : ℝ), (-144959961/200000000 : ℝ)] ![(19748292006059/100000000000000 : ℝ), (920816384111/6250000000000 : ℝ), (32759322914303/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1454558847/5000000000 : ℝ)|^67 ≤ (19748292006059/100000000000000 : ℝ)^51
        have hw : |(1454558847/5000000000 : ℝ)|=(1454558847/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-290950847/1250000000 : ℝ)|^67 ≤ (920816384111/6250000000000 : ℝ)^51
        have hw : |(-290950847/1250000000 : ℝ)|=(290950847/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-144959961/200000000 : ℝ)|^67 ≤ (32759322914303/50000000000000 : ℝ)^51
        have hw : |(-144959961/200000000 : ℝ)|=(144959961/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_16 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (7382226093/10000000000 : ℝ)*x 0 + (4168538233/10000000000 : ℝ)*x 1 + (173000149/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7382226093/10000000000 : ℝ)^67 ≤ (67117280526021/100000000000000 : ℝ)^51 := by
    have hnat : (7382226093 : ℕ)^67*100000000000000^51 ≤ 67117280526021^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7382226093 10000000000 67117280526021 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4168538233/10000000000 : ℝ)^67 ≤ (31678383863141/100000000000000 : ℝ)^51 := by
    have hnat : (4168538233 : ℕ)^67*100000000000000^51 ≤ 31678383863141^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4168538233 10000000000 31678383863141 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (173000149/5000000000 : ℝ)^67 ≤ (1204335596979/100000000000000 : ℝ)^51 := by
    have hnat : (173000149 : ℕ)^67*100000000000000^51 ≤ 1204335596979^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      173000149 5000000000 1204335596979 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7382226093/10000000000 : ℝ), (4168538233/10000000000 : ℝ), (173000149/5000000000 : ℝ)] ![(67117280526021/100000000000000 : ℝ), (31678383863141/100000000000000 : ℝ), (1204335596979/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7382226093/10000000000 : ℝ)|^67 ≤ (67117280526021/100000000000000 : ℝ)^51
        have hw : |(7382226093/10000000000 : ℝ)|=(7382226093/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4168538233/10000000000 : ℝ)|^67 ≤ (31678383863141/100000000000000 : ℝ)^51
        have hw : |(4168538233/10000000000 : ℝ)|=(4168538233/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(173000149/5000000000 : ℝ)|^67 ≤ (1204335596979/100000000000000 : ℝ)^51
        have hw : |(173000149/5000000000 : ℝ)|=(173000149/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_20 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (8239135883/10000000000 : ℝ)*x 0 + (761245841/2500000000 : ℝ)*x 1 + (-408385413/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8239135883/10000000000 : ℝ)^67 ≤ (9691736829417/12500000000000 : ℝ)^51 := by
    have hnat : (8239135883 : ℕ)^67*12500000000000^51 ≤ 9691736829417^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8239135883 10000000000 9691736829417 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (761245841/2500000000 : ℝ)^67 ≤ (20968740807563/100000000000000 : ℝ)^51 := by
    have hnat : (761245841 : ℕ)^67*100000000000000^51 ≤ 20968740807563^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      761245841 2500000000 20968740807563 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (408385413/10000000000 : ℝ)^67 ≤ (748682272493/50000000000000 : ℝ)^51 := by
    have hnat : (408385413 : ℕ)^67*50000000000000^51 ≤ 748682272493^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      408385413 10000000000 748682272493 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8239135883/10000000000 : ℝ), (761245841/2500000000 : ℝ), (-408385413/10000000000 : ℝ)] ![(9691736829417/12500000000000 : ℝ), (20968740807563/100000000000000 : ℝ), (748682272493/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8239135883/10000000000 : ℝ)|^67 ≤ (9691736829417/12500000000000 : ℝ)^51
        have hw : |(8239135883/10000000000 : ℝ)|=(8239135883/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(761245841/2500000000 : ℝ)|^67 ≤ (20968740807563/100000000000000 : ℝ)^51
        have hw : |(761245841/2500000000 : ℝ)|=(761245841/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-408385413/10000000000 : ℝ)|^67 ≤ (748682272493/50000000000000 : ℝ)^51
        have hw : |(-408385413/10000000000 : ℝ)|=(408385413/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_21 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-106959/1250000000 : ℝ)*x 0 + (2349920673/5000000000 : ℝ)*x 1 + (-87844883/125000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (106959/1250000000 : ℝ)^67 ≤ (453073271/100000000000000 : ℝ)^51 := by
    have hnat : (106959 : ℕ)^67*100000000000000^51 ≤ 453073271^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      106959 1250000000 453073271 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2349920673/5000000000 : ℝ)^67 ≤ (37085773195823/100000000000000 : ℝ)^51 := by
    have hnat : (2349920673 : ℕ)^67*100000000000000^51 ≤ 37085773195823^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2349920673 5000000000 37085773195823 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (87844883/125000000 : ℝ)^67 ≤ (7864221714317/12500000000000 : ℝ)^51 := by
    have hnat : (87844883 : ℕ)^67*12500000000000^51 ≤ 7864221714317^51*125000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      87844883 125000000 7864221714317 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-106959/1250000000 : ℝ), (2349920673/5000000000 : ℝ), (-87844883/125000000 : ℝ)] ![(453073271/100000000000000 : ℝ), (37085773195823/100000000000000 : ℝ), (7864221714317/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-106959/1250000000 : ℝ)|^67 ≤ (453073271/100000000000000 : ℝ)^51
        have hw : |(-106959/1250000000 : ℝ)|=(106959/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2349920673/5000000000 : ℝ)|^67 ≤ (37085773195823/100000000000000 : ℝ)^51
        have hw : |(2349920673/5000000000 : ℝ)|=(2349920673/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-87844883/125000000 : ℝ)|^67 ≤ (7864221714317/12500000000000 : ℝ)^51
        have hw : |(-87844883/125000000 : ℝ)|=(87844883/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_22 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (216171889/312500000 : ℝ)*x 0 + (-70849857/312500000 : ℝ)*x 1 + (-3390097701/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (216171889/312500000 : ℝ)^67 ≤ (30811098566341/50000000000000 : ℝ)^51 := by
    have hnat : (216171889 : ℕ)^67*50000000000000^51 ≤ 30811098566341^51*312500000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      216171889 312500000 30811098566341 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (70849857/312500000 : ℝ)^67 ≤ (1423276940933/10000000000000 : ℝ)^51 := by
    have hnat : (70849857 : ℕ)^67*10000000000000^51 ≤ 1423276940933^51*312500000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      70849857 312500000 1423276940933 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3390097701/10000000000 : ℝ)^67 ≤ (6036258360611/25000000000000 : ℝ)^51 := by
    have hnat : (3390097701 : ℕ)^67*25000000000000^51 ≤ 6036258360611^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3390097701 10000000000 6036258360611 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(216171889/312500000 : ℝ), (-70849857/312500000 : ℝ), (-3390097701/10000000000 : ℝ)] ![(30811098566341/50000000000000 : ℝ), (1423276940933/10000000000000 : ℝ), (6036258360611/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(216171889/312500000 : ℝ)|^67 ≤ (30811098566341/50000000000000 : ℝ)^51
        have hw : |(216171889/312500000 : ℝ)|=(216171889/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-70849857/312500000 : ℝ)|^67 ≤ (1423276940933/10000000000000 : ℝ)^51
        have hw : |(-70849857/312500000 : ℝ)|=(70849857/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3390097701/10000000000 : ℝ)|^67 ≤ (6036258360611/25000000000000 : ℝ)^51
        have hw : |(-3390097701/10000000000 : ℝ)|=(3390097701/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_23 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (111209753/312500000 : ℝ)*x 0 + (3753378021/5000000000 : ℝ)*x 1 + (1123178937/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (111209753/312500000 : ℝ)^67 ≤ (12867435194429/50000000000000 : ℝ)^51 := by
    have hnat : (111209753 : ℕ)^67*50000000000000^51 ≤ 12867435194429^51*312500000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      111209753 312500000 12867435194429 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3753378021/5000000000 : ℝ)^67 ≤ (68608593250043/100000000000000 : ℝ)^51 := by
    have hnat : (3753378021 : ℕ)^67*100000000000000^51 ≤ 68608593250043^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3753378021 5000000000 68608593250043 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1123178937/10000000000 : ℝ)^67 ≤ (5656536346551/100000000000000 : ℝ)^51 := by
    have hnat : (1123178937 : ℕ)^67*100000000000000^51 ≤ 5656536346551^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1123178937 10000000000 5656536346551 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(111209753/312500000 : ℝ), (3753378021/5000000000 : ℝ), (1123178937/10000000000 : ℝ)] ![(12867435194429/50000000000000 : ℝ), (68608593250043/100000000000000 : ℝ), (5656536346551/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(111209753/312500000 : ℝ)|^67 ≤ (12867435194429/50000000000000 : ℝ)^51
        have hw : |(111209753/312500000 : ℝ)|=(111209753/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3753378021/5000000000 : ℝ)|^67 ≤ (68608593250043/100000000000000 : ℝ)^51
        have hw : |(3753378021/5000000000 : ℝ)|=(3753378021/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1123178937/10000000000 : ℝ)|^67 ≤ (5656536346551/100000000000000 : ℝ)^51
        have hw : |(1123178937/10000000000 : ℝ)|=(1123178937/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c302052_s1_s1_27 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (854306233/1000000000 : ℝ)*x 0 + (656528447/2500000000 : ℝ)*x 1 + (-98231369/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (854306233/1000000000 : ℝ)^67 ≤ (81312817608183/100000000000000 : ℝ)^51 := by
    have hnat : (854306233 : ℕ)^67*100000000000000^51 ≤ 81312817608183^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      854306233 1000000000 81312817608183 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (656528447/2500000000 : ℝ)^67 ≤ (17263839729503/100000000000000 : ℝ)^51 := by
    have hnat : (656528447 : ℕ)^67*100000000000000^51 ≤ 17263839729503^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      656528447 2500000000 17263839729503 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (98231369/2500000000 : ℝ)^67 ≤ (711671324287/50000000000000 : ℝ)^51 := by
    have hnat : (98231369 : ℕ)^67*50000000000000^51 ≤ 711671324287^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      98231369 2500000000 711671324287 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(854306233/1000000000 : ℝ), (656528447/2500000000 : ℝ), (-98231369/2500000000 : ℝ)] ![(81312817608183/100000000000000 : ℝ), (17263839729503/100000000000000 : ℝ), (711671324287/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(854306233/1000000000 : ℝ)|^67 ≤ (81312817608183/100000000000000 : ℝ)^51
        have hw : |(854306233/1000000000 : ℝ)|=(854306233/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(656528447/2500000000 : ℝ)|^67 ≤ (17263839729503/100000000000000 : ℝ)^51
        have hw : |(656528447/2500000000 : ℝ)|=(656528447/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-98231369/2500000000 : ℝ)|^67 ≤ (711671324287/50000000000000 : ℝ)^51
        have hw : |(-98231369/2500000000 : ℝ)|=(98231369/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c302052_s1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]])
    (hprev0 : (0 : ℝ) ≤ ((22261/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(22261/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(90587/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(90587/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-39163/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-39163/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((75381/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(75381/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38713/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38713/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-59581/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-59581/100000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (4769/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (4769/6250 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (4769/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (4769/6250 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (4769/6250 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (4769/6250 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base7 : ((1 : ℝ)*T) ≤ (36753/20000 : ℝ) := by
    linarith only [f.Tcap]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base49 : ((1 : ℝ)*X 0 2+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base53 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 1+(1 : ℝ)*P 2) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 2,f.sum]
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
  rcases hprev0 with ⟨ratio_s0_0,ratio_s0_1,ratio_s0_2⟩
  have s1_pow0 : (22261/25000 : ℝ) ^ (65/16 : ℝ) ≤ (31206060025863485559/50000000000000000000 : ℝ) := by
    have hpowers : (22261/25000 : ℝ)^65 ≤ (31206060025863485559/50000000000000000000 : ℝ)^16 := by
      have hnat : (22261 : ℕ)^65*50000000000000000000^16 ≤ 31206060025863485559^16*25000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        22261 25000 31206060025863485559 50000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (22261/25000 : ℝ)) (X := (31206060025863485559/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (81206060025863485559/50000000000000000000 : ℝ) ≤ (11267940316290109/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (81206060025863485559/50000000000000000000 : ℝ)^16 ≤ (11267940316290109/10000000000000000 : ℝ)^65 := by
      have hnat : (81206060025863485559 : ℕ)^16*10000000000000000^65 ≤ 11267940316290109^65*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        81206060025863485559 50000000000000000000 11267940316290109 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11267940316290109/10000000000000000 : ℝ)) (X := (81206060025863485559/50000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (56206060025863485559/25000000000000000000 : ℝ) ≤ (12206960541156759/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (56206060025863485559/25000000000000000000 : ℝ)^16 ≤ (12206960541156759/10000000000000000 : ℝ)^65 := by
      have hnat : (56206060025863485559 : ℕ)^16*10000000000000000^65 ≤ 12206960541156759^65*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        56206060025863485559 25000000000000000000 12206960541156759 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12206960541156759/10000000000000000 : ℝ)) (X := (56206060025863485559/25000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1267940316290109/8904400000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(18780404497333/178088000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (22261/25000 : ℝ)) (alpha := (1267940316290109/8904400000000000 : ℝ)) (beta := (18780404497333/178088000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (22261/25000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1267940316290109/8904400000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(18780404497333/178088000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (90587/100000 : ℝ) ^ (65/16 : ℝ) ≤ (66923728120220611289/100000000000000000000 : ℝ) := by
    have hpowers : (90587/100000 : ℝ)^65 ≤ (66923728120220611289/100000000000000000000 : ℝ)^16 := by
      have hnat : (90587 : ℕ)^65*100000000000000000000^16 ≤ 66923728120220611289^16*100000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        90587 100000 66923728120220611289 100000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (90587/100000 : ℝ)) (X := (66923728120220611289/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (166923728120220611289/100000000000000000000 : ℝ) ≤ (11344194922382401/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (166923728120220611289/100000000000000000000 : ℝ)^16 ≤ (11344194922382401/10000000000000000 : ℝ)^65 := by
      have hnat : (166923728120220611289 : ℕ)^16*10000000000000000^65 ≤ 11344194922382401^65*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        166923728120220611289 100000000000000000000 11344194922382401 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11344194922382401/10000000000000000 : ℝ)) (X := (166923728120220611289/100000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (116923728120220611289/50000000000000000000 : ℝ) ≤ (2465154745246963/2000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (116923728120220611289/50000000000000000000 : ℝ)^16 ≤ (2465154745246963/2000000000000000 : ℝ)^65 := by
      have hnat : (116923728120220611289 : ℕ)^16*2000000000000000^65 ≤ 2465154745246963^65*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        116923728120220611289 50000000000000000000 2465154745246963 2000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2465154745246963/2000000000000000 : ℝ)) (X := (116923728120220611289/50000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(1344194922382401/9058700000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(490789401926207/4529350000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (90587/100000 : ℝ)) (alpha := (1344194922382401/9058700000000000 : ℝ)) (beta := (490789401926207/4529350000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (90587/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(1344194922382401/9058700000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(490789401926207/4529350000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (39163/50000 : ℝ) ^ (65/16 : ℝ) ≤ (18533733728220819991/50000000000000000000 : ℝ) := by
    have hpowers : (39163/50000 : ℝ)^65 ≤ (18533733728220819991/50000000000000000000 : ℝ)^16 := by
      have hnat : (39163 : ℕ)^65*50000000000000000000^16 ≤ 18533733728220819991^16*50000^65 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        39163 50000 18533733728220819991 50000000000000000000 65 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (39163/50000 : ℝ)) (X := (18533733728220819991/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (68533733728220819991/50000000000000000000 : ℝ) ≤ (1350880520988251/1250000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (68533733728220819991/50000000000000000000 : ℝ)^16 ≤ (1350880520988251/1250000000000000 : ℝ)^65 := by
      have hnat : (68533733728220819991 : ℕ)^16*1250000000000000^65 ≤ 1350880520988251^65*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        68533733728220819991 50000000000000000000 1350880520988251 1250000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1350880520988251/1250000000000000 : ℝ)) (X := (68533733728220819991/50000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (43533733728220819991/25000000000000000000 : ℝ) ≤ (11462912906593059/10000000000000000 : ℝ) ^ (65/16 : ℝ) := by
    have hpowers : (43533733728220819991/25000000000000000000 : ℝ)^16 ≤ (11462912906593059/10000000000000000 : ℝ)^65 := by
      have hnat : (43533733728220819991 : ℕ)^16*10000000000000000^65 ≤ 11462912906593059^65*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        43533733728220819991 25000000000000000000 11462912906593059 10000000000000000 16 65 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (11462912906593059/10000000000000000 : ℝ)) (X := (43533733728220819991/25000000000000000000 : ℝ)) (by norm_num) 65 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(100880520988251/979075000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(655868738687051/7832600000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (65/16 : ℝ)) (rho := (39163/50000 : ℝ)) (alpha := (100880520988251/979075000000000 : ℝ)) (beta := (655868738687051/7832600000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (39163/50000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(100880520988251/979075000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(655868738687051/7832600000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-146007607/1000000000 : ℝ)*X 0 0+(3316953197/10000000000 : ℝ)*X 0 1+(-375106517/500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((1183082181/2500000000 : ℝ)*X 1 0+(-2919024121/10000000000 : ℝ)*X 1 1+(-2617981219/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((5062090597/10000000000 : ℝ)*X 2 0+(383380267/625000000 : ℝ)*X 2 1+(1247513189/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_7 : ((-1038793923/10000000000 : ℝ)*X 0 0+(1608370683/10000000000 : ℝ)*X 0 1+(-356076593/400000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_8 : ((841130097/2500000000 : ℝ)*X 1 0+(-199817291/1000000000 : ℝ)*X 1 1+(-7122929251/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_9 : ((3736946087/10000000000 : ℝ)*X 2 0+(243297439/312500000 : ℝ)*X 2 1+(99682277/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_13 : ((4430053519/10000000000 : ℝ)*X 0 0+(7183134381/10000000000 : ℝ)*X 0 1+(-28559207/1000000000 : ℝ)*X 0 2+(4430053519/10000000000 : ℝ)*X 1 0+(7183134381/10000000000 : ℝ)*X 1 1+(-28559207/1000000000 : ℝ)*X 1 2+(4430053519/10000000000 : ℝ)*X 2 0+(7183134381/10000000000 : ℝ)*X 2 1+(-28559207/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_14 : ((-257090279/10000000000 : ℝ)*X 0 0+(362444711/2000000000 : ℝ)*X 0 1+(-9118278223/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_15 : ((1454558847/5000000000 : ℝ)*X 1 0+(-290950847/1250000000 : ℝ)*X 1 1+(-144959961/200000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_16 : ((7382226093/10000000000 : ℝ)*X 2 0+(4168538233/10000000000 : ℝ)*X 2 1+(173000149/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_20 : ((8239135883/10000000000 : ℝ)*X 0 0+(761245841/2500000000 : ℝ)*X 0 1+(-408385413/10000000000 : ℝ)*X 0 2+(8239135883/10000000000 : ℝ)*X 1 0+(761245841/2500000000 : ℝ)*X 1 1+(-408385413/10000000000 : ℝ)*X 1 2+(8239135883/10000000000 : ℝ)*X 2 0+(761245841/2500000000 : ℝ)*X 2 1+(-408385413/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_21 : ((-106959/1250000000 : ℝ)*X 0 0+(2349920673/5000000000 : ℝ)*X 0 1+(-87844883/125000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_22 : ((216171889/312500000 : ℝ)*X 1 0+(-70849857/312500000 : ℝ)*X 1 1+(-3390097701/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_23 : ((111209753/312500000 : ℝ)*X 2 0+(3753378021/5000000000 : ℝ)*X 2 1+(1123178937/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_27 : ((854306233/1000000000 : ℝ)*X 0 0+(656528447/2500000000 : ℝ)*X 0 1+(-98231369/2500000000 : ℝ)*X 0 2+(854306233/1000000000 : ℝ)*X 1 0+(656528447/2500000000 : ℝ)*X 1 1+(-98231369/2500000000 : ℝ)*X 1 2+(854306233/1000000000 : ℝ)*X 2 0+(656528447/2500000000 : ℝ)*X 2 1+(-98231369/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c302052_s1_s1_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s1_0 : (0 : ℝ) ≤ ((75381/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(75381/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (14380711908766910966538877501863/1974360747443525000000000000000000000 : ℝ) := by norm_num
    linear_combination (54579064581/125000000000 : ℝ)*(base7) + (1345706761/200000000000 : ℝ)*(base39) + (64307861737/250000000000 : ℝ)*(base59) + (149367247431/62500000000 : ℝ)*(major_s1_0) + (149367247431/62500000000 : ℝ)*(major_s1_1) + (149367247431/62500000000 : ℝ)*(major_s1_2) + (281951/31250000000 : ℝ)*(sp_s1_0) + (346103/100000000000 : ℝ)*(sp_s1_1) + (363766325939/125000000000 : ℝ)*(sp_s1_7) + (582032282549/200000000000 : ℝ)*(sp_s1_8) + (2910174562447/1000000000000 : ℝ)*(sp_s1_9) + (407749639201/200000000000 : ℝ)*(sp_s1_13) + (4366563/125000000000 : ℝ)*(sp_s1_14) + (302771/31250000000 : ℝ)*(sp_s1_15) + (1602115679357/1000000000000 : ℝ)*(f.failure) + (2910174562447/1000000000000 : ℝ)*(f.sum) + (11465731955858471513/177382934050000000000000000000000 : ℝ)*base63 + (1371615047560299/1958150000000000000000000000 : ℝ)*base64 + (2077245658366049/2264675000000000000000000000 : ℝ)*base67 + (303982920688753/1958150000000000000000000000 : ℝ)*base68 + (2737242352559342581/8718075430000000000000000000000 : ℝ)*base70 + (20578382217529/44522000000000000000000000 : ℝ)*base73 + (248255766558973/1132337500000000000000000000 : ℝ)*base74 + (63363466016147/1113050000000000000000000000 : ℝ)*base76 + (8091102368607225707/25206965087500000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base81 + (8369/10000000000000000 : ℝ)*base87 + (8369/10000000000000000 : ℝ)*base89 + (8369/10000000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s1_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38713/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38713/50000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (5499335684412530498889/783260000000000000000000000 : ℝ) := by norm_num
    linear_combination (66120856591/125000000000 : ℝ)*(base7) + (12053919797/1000000000000 : ℝ)*(base39) + (27311/200000000000 : ℝ)*(base49) + (328483/250000000000 : ℝ)*(base53) + (105311535507/1000000000000 : ℝ)*(base59) + (2083966276507/1000000000000 : ℝ)*(major_s1_0) + (2083966276507/1000000000000 : ℝ)*(major_s1_1) + (83358598503/40000000000 : ℝ)*(major_s1_2) + (60507141/1000000000000 : ℝ)*(sp_s1_8) + (305858638467/125000000000 : ℝ)*(sp_s1_14) + (489361720119/200000000000 : ℝ)*(sp_s1_15) + (611717605417/250000000000 : ℝ)*(sp_s1_16) + (96298883689/50000000000 : ℝ)*(sp_s1_20) + (3032429/100000000000 : ℝ)*(sp_s1_27) + (698520572671/500000000000 : ℝ)*(f.failure) + (611717605417/250000000000 : ℝ)*(f.sum) + (82230767062246829381/354765868100000000000000000000000 : ℝ)*base63 + (75513510690579/313304000000000000000000000 : ℝ)*base65 + (634424822745031/4529350000000000000000000000 : ℝ)*base67 + (7844864827727/48953750000000000000000000 : ℝ)*base69 + (120188258804601840019/348723017200000000000000000000000 : ℝ)*base71 + (192483244238279/890440000000000000000000000 : ℝ)*base73 + (84119624977373/9058700000000000000000000000 : ℝ)*base74 + (1310682194787697/8904400000000000000000000000 : ℝ)*base76 + (136328657863802664591/403311441400000000000000000000000 : ℝ)*base78 + (1693/5000000000000000 : ℝ)*base86 + (1693/5000000000000000 : ℝ)*base88 + (1693/5000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s1_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-59581/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-59581/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (11460156506472243962892054723579/1974360747443525000000000000000000000 : ℝ) := by norm_num
    linear_combination (7022296231/20000000000 : ℝ)*(base7) + (373179490229/1000000000000 : ℝ)*(base39) + (133503/1000000000000 : ℝ)*(base43) + (136723495361/1000000000000 : ℝ)*(base49) + (260214628927/1000000000000 : ℝ)*(base59) + (68112709441/31250000000 : ℝ)*(major_s1_0) + (2179606568609/1000000000000 : ℝ)*(major_s1_1) + (68112709441/31250000000 : ℝ)*(major_s1_2) + (4583029/500000000000 : ℝ)*(sp_s1_2) + (18485313/250000000000 : ℝ)*(sp_s1_9) + (2682979759029/1000000000000 : ℝ)*(sp_s1_21) + (670744973133/250000000000 : ℝ)*(sp_s1_22) + (2682896651719/1000000000000 : ℝ)*(sp_s1_23) + (1812271010593/1000000000000 : ℝ)*(sp_s1_27) + (1461156199043/1000000000000 : ℝ)*(f.failure) + (670744973133/250000000000 : ℝ)*(f.sum) + (170277264726268679577/354765868100000000000000000000000 : ℝ)*base62 + (186880692596049/979075000000000000000000000 : ℝ)*base64 + (2666870944819117/4529350000000000000000000000 : ℝ)*base67 + (634697983429483/979075000000000000000000000 : ℝ)*base68 + (55365180943937473/544879714375000000000000000000 : ℝ)*base71 + (645578331029/2782625000000000000000000 : ℝ)*base73 + (5909160719539471/9058700000000000000000000000 : ℝ)*base74 + (197254072582847/556525000000000000000000000 : ℝ)*base76 + (23983533350756976791/50413930175000000000000000000000 : ℝ)*base79 + (4431/10000000000000000 : ℝ)*base87 + (4431/10000000000000000 : ℝ)*base89 + (4431/10000000000000000 : ℝ)*base91 + hcertificate_margin
  exact ⟨ratio_s1_0,ratio_s1_1,ratio_s1_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]])
    (hprev0 : (0 : ℝ) ≤ ((22261/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(22261/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(90587/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(90587/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-39163/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-39163/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((75381/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(75381/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38713/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38713/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-59581/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-59581/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c302052_s1 p hpa hpb X hX hprev0

#print axioms solution
