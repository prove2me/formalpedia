-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304054_s5
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:45:21.376515+00:00
-- url     : https://prove2.me/submissions/8e85211c-b8c9-46f7-9e3c-5eaa316c0a2b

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
theorem collision_support_c304054_s5_s5_0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1731847851/10000000000 : ℝ)*x 0 + (56495313/125000000 : ℝ)*x 1 + (-790589293/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1731847851/10000000000 : ℝ)^67 ≤ (1248880375779/12500000000000 : ℝ)^51 := by
    have hnat : (1731847851 : ℕ)^67*12500000000000^51 ≤ 1248880375779^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1731847851 10000000000 1248880375779 12500000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (56495313/125000000 : ℝ)^67 ≤ (17614456349527/50000000000000 : ℝ)^51 := by
    have hnat : (56495313 : ℕ)^67*50000000000000^51 ≤ 17614456349527^51*125000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      56495313 125000000 17614456349527 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (790589293/1250000000 : ℝ)^67 ≤ (27390022142259/50000000000000 : ℝ)^51 := by
    have hnat : (790589293 : ℕ)^67*50000000000000^51 ≤ 27390022142259^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      790589293 1250000000 27390022142259 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1731847851/10000000000 : ℝ), (56495313/125000000 : ℝ), (-790589293/1250000000 : ℝ)] ![(1248880375779/12500000000000 : ℝ), (17614456349527/50000000000000 : ℝ), (27390022142259/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1731847851/10000000000 : ℝ)|^67 ≤ (1248880375779/12500000000000 : ℝ)^51
        have hw : |(-1731847851/10000000000 : ℝ)|=(1731847851/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(56495313/125000000 : ℝ)|^67 ≤ (17614456349527/50000000000000 : ℝ)^51
        have hw : |(56495313/125000000 : ℝ)|=(56495313/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-790589293/1250000000 : ℝ)|^67 ≤ (27390022142259/50000000000000 : ℝ)^51
        have hw : |(-790589293/1250000000 : ℝ)|=(790589293/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5137775139/10000000000 : ℝ)*x 0 + (2558958223/5000000000 : ℝ)*x 1 + (2575776457/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5137775139/10000000000 : ℝ)^67 ≤ (41690573288631/100000000000000 : ℝ)^51 := by
    have hnat : (5137775139 : ℕ)^67*100000000000000^51 ≤ 41690573288631^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5137775139 10000000000 41690573288631 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2558958223/5000000000 : ℝ)^67 ≤ (41479003120019/100000000000000 : ℝ)^51 := by
    have hnat : (2558958223 : ℕ)^67*100000000000000^51 ≤ 41479003120019^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2558958223 5000000000 41479003120019 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2575776457/10000000000 : ℝ)^67 ≤ (16830423572107/100000000000000 : ℝ)^51 := by
    have hnat : (2575776457 : ℕ)^67*100000000000000^51 ≤ 16830423572107^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2575776457 10000000000 16830423572107 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5137775139/10000000000 : ℝ), (2558958223/5000000000 : ℝ), (2575776457/10000000000 : ℝ)] ![(41690573288631/100000000000000 : ℝ), (41479003120019/100000000000000 : ℝ), (16830423572107/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5137775139/10000000000 : ℝ)|^67 ≤ (41690573288631/100000000000000 : ℝ)^51
        have hw : |(5137775139/10000000000 : ℝ)|=(5137775139/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2558958223/5000000000 : ℝ)|^67 ≤ (41479003120019/100000000000000 : ℝ)^51
        have hw : |(2558958223/5000000000 : ℝ)|=(2558958223/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2575776457/10000000000 : ℝ)|^67 ≤ (16830423572107/100000000000000 : ℝ)^51
        have hw : |(2575776457/10000000000 : ℝ)|=(2575776457/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-799716101/5000000000 : ℝ)*x 0 + (811546117/2000000000 : ℝ)*x 1 + (-3407416211/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (799716101/5000000000 : ℝ)^67 ≤ (8999733040847/100000000000000 : ℝ)^51 := by
    have hnat : (799716101 : ℕ)^67*100000000000000^51 ≤ 8999733040847^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      799716101 5000000000 8999733040847 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (811546117/2000000000 : ℝ)^67 ≤ (15288387095999/50000000000000 : ℝ)^51 := by
    have hnat : (811546117 : ℕ)^67*50000000000000^51 ≤ 15288387095999^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      811546117 2000000000 15288387095999 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3407416211/5000000000 : ℝ)^67 ≤ (12084698552069/20000000000000 : ℝ)^51 := by
    have hnat : (3407416211 : ℕ)^67*20000000000000^51 ≤ 12084698552069^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3407416211 5000000000 12084698552069 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-799716101/5000000000 : ℝ), (811546117/2000000000 : ℝ), (-3407416211/5000000000 : ℝ)] ![(8999733040847/100000000000000 : ℝ), (15288387095999/50000000000000 : ℝ), (12084698552069/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-799716101/5000000000 : ℝ)|^67 ≤ (8999733040847/100000000000000 : ℝ)^51
        have hw : |(-799716101/5000000000 : ℝ)|=(799716101/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(811546117/2000000000 : ℝ)|^67 ≤ (15288387095999/50000000000000 : ℝ)^51
        have hw : |(811546117/2000000000 : ℝ)|=(811546117/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3407416211/5000000000 : ℝ)|^67 ≤ (12084698552069/20000000000000 : ℝ)^51
        have hw : |(-3407416211/5000000000 : ℝ)|=(3407416211/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5270528287/10000000000 : ℝ)*x 0 + (-994894661/5000000000 : ℝ)*x 1 + (-5436007859/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5270528287/10000000000 : ℝ)^67 ≤ (4311145743407/10000000000000 : ℝ)^51 := by
    have hnat : (5270528287 : ℕ)^67*10000000000000^51 ≤ 4311145743407^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5270528287 10000000000 4311145743407 10000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (994894661/5000000000 : ℝ)^67 ≤ (5995080412853/50000000000000 : ℝ)^51 := by
    have hnat : (994894661 : ℕ)^67*50000000000000^51 ≤ 5995080412853^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      994894661 5000000000 5995080412853 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5436007859/10000000000 : ℝ)^67 ≤ (44898381725733/100000000000000 : ℝ)^51 := by
    have hnat : (5436007859 : ℕ)^67*100000000000000^51 ≤ 44898381725733^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5436007859 10000000000 44898381725733 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5270528287/10000000000 : ℝ), (-994894661/5000000000 : ℝ), (-5436007859/10000000000 : ℝ)] ![(4311145743407/10000000000000 : ℝ), (5995080412853/50000000000000 : ℝ), (44898381725733/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5270528287/10000000000 : ℝ)|^67 ≤ (4311145743407/10000000000000 : ℝ)^51
        have hw : |(5270528287/10000000000 : ℝ)|=(5270528287/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-994894661/5000000000 : ℝ)|^67 ≤ (5995080412853/50000000000000 : ℝ)^51
        have hw : |(-994894661/5000000000 : ℝ)|=(994894661/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5436007859/10000000000 : ℝ)|^67 ≤ (44898381725733/100000000000000 : ℝ)^51
        have hw : |(-5436007859/10000000000 : ℝ)|=(5436007859/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (4850868691/10000000000 : ℝ)*x 0 + (2980490957/5000000000 : ℝ)*x 1 + (227454907/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4850868691/10000000000 : ℝ)^67 ≤ (9664805133323/25000000000000 : ℝ)^51 := by
    have hnat : (4850868691 : ℕ)^67*25000000000000^51 ≤ 9664805133323^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4850868691 10000000000 9664805133323 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2980490957/5000000000 : ℝ)^67 ≤ (50679144155833/100000000000000 : ℝ)^51 := by
    have hnat : (2980490957 : ℕ)^67*100000000000000^51 ≤ 50679144155833^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2980490957 5000000000 50679144155833 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (227454907/1250000000 : ℝ)^67 ≤ (5330817644947/50000000000000 : ℝ)^51 := by
    have hnat : (227454907 : ℕ)^67*50000000000000^51 ≤ 5330817644947^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      227454907 1250000000 5330817644947 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4850868691/10000000000 : ℝ), (2980490957/5000000000 : ℝ), (227454907/1250000000 : ℝ)] ![(9664805133323/25000000000000 : ℝ), (50679144155833/100000000000000 : ℝ), (5330817644947/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4850868691/10000000000 : ℝ)|^67 ≤ (9664805133323/25000000000000 : ℝ)^51
        have hw : |(4850868691/10000000000 : ℝ)|=(4850868691/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2980490957/5000000000 : ℝ)|^67 ≤ (50679144155833/100000000000000 : ℝ)^51
        have hw : |(2980490957/5000000000 : ℝ)|=(2980490957/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(227454907/1250000000 : ℝ)|^67 ≤ (5330817644947/50000000000000 : ℝ)^51
        have hw : |(227454907/1250000000 : ℝ)|=(227454907/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2484517823/5000000000 : ℝ)*x 0 + (5915828953/10000000000 : ℝ)*x 1 + (-861462029/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2484517823/5000000000 : ℝ)^67 ≤ (19950552902853/50000000000000 : ℝ)^51 := by
    have hnat : (2484517823 : ℕ)^67*50000000000000^51 ≤ 19950552902853^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2484517823 5000000000 19950552902853 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5915828953/10000000000 : ℝ)^67 ≤ (50175428907549/100000000000000 : ℝ)^51 := by
    have hnat : (5915828953 : ℕ)^67*100000000000000^51 ≤ 50175428907549^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5915828953 10000000000 50175428907549 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (861462029/5000000000 : ℝ)^67 ≤ (9923465272867/100000000000000 : ℝ)^51 := by
    have hnat : (861462029 : ℕ)^67*100000000000000^51 ≤ 9923465272867^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      861462029 5000000000 9923465272867 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2484517823/5000000000 : ℝ), (5915828953/10000000000 : ℝ), (-861462029/5000000000 : ℝ)] ![(19950552902853/50000000000000 : ℝ), (50175428907549/100000000000000 : ℝ), (9923465272867/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2484517823/5000000000 : ℝ)|^67 ≤ (19950552902853/50000000000000 : ℝ)^51
        have hw : |(2484517823/5000000000 : ℝ)|=(2484517823/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5915828953/10000000000 : ℝ)|^67 ≤ (50175428907549/100000000000000 : ℝ)^51
        have hw : |(5915828953/10000000000 : ℝ)|=(5915828953/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-861462029/5000000000 : ℝ)|^67 ≤ (9923465272867/100000000000000 : ℝ)^51
        have hw : |(-861462029/5000000000 : ℝ)|=(861462029/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1122916137/10000000000 : ℝ)*x 0 + (4448496673/10000000000 : ℝ)*x 1 + (-6764925621/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1122916137/10000000000 : ℝ)^67 ≤ (2827398841243/50000000000000 : ℝ)^51 := by
    have hnat : (1122916137 : ℕ)^67*50000000000000^51 ≤ 2827398841243^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1122916137 10000000000 2827398841243 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4448496673/10000000000 : ℝ)^67 ≤ (8625590069481/25000000000000 : ℝ)^51 := by
    have hnat : (4448496673 : ℕ)^67*25000000000000^51 ≤ 8625590069481^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4448496673 10000000000 8625590069481 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6764925621/10000000000 : ℝ)^67 ≤ (59842842020483/100000000000000 : ℝ)^51 := by
    have hnat : (6764925621 : ℕ)^67*100000000000000^51 ≤ 59842842020483^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6764925621 10000000000 59842842020483 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1122916137/10000000000 : ℝ), (4448496673/10000000000 : ℝ), (-6764925621/10000000000 : ℝ)] ![(2827398841243/50000000000000 : ℝ), (8625590069481/25000000000000 : ℝ), (59842842020483/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1122916137/10000000000 : ℝ)|^67 ≤ (2827398841243/50000000000000 : ℝ)^51
        have hw : |(-1122916137/10000000000 : ℝ)|=(1122916137/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4448496673/10000000000 : ℝ)|^67 ≤ (8625590069481/25000000000000 : ℝ)^51
        have hw : |(4448496673/10000000000 : ℝ)|=(4448496673/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6764925621/10000000000 : ℝ)|^67 ≤ (59842842020483/100000000000000 : ℝ)^51
        have hw : |(-6764925621/10000000000 : ℝ)|=(6764925621/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1225220419/2500000000 : ℝ)*x 0 + (-2435125623/10000000000 : ℝ)*x 1 + (-682774603/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1225220419/2500000000 : ℝ)^67 ≤ (39183691117761/100000000000000 : ℝ)^51 := by
    have hnat : (1225220419 : ℕ)^67*100000000000000^51 ≤ 39183691117761^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1225220419 2500000000 39183691117761 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2435125623/10000000000 : ℝ)^67 ≤ (3908386417643/25000000000000 : ℝ)^51 := by
    have hnat : (2435125623 : ℕ)^67*25000000000000^51 ≤ 3908386417643^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2435125623 10000000000 3908386417643 25000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (682774603/1250000000 : ℝ)^67 ≤ (2259138159699/5000000000000 : ℝ)^51 := by
    have hnat : (682774603 : ℕ)^67*5000000000000^51 ≤ 2259138159699^51*1250000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      682774603 1250000000 2259138159699 5000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1225220419/2500000000 : ℝ), (-2435125623/10000000000 : ℝ), (-682774603/1250000000 : ℝ)] ![(39183691117761/100000000000000 : ℝ), (3908386417643/25000000000000 : ℝ), (2259138159699/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1225220419/2500000000 : ℝ)|^67 ≤ (39183691117761/100000000000000 : ℝ)^51
        have hw : |(1225220419/2500000000 : ℝ)|=(1225220419/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2435125623/10000000000 : ℝ)|^67 ≤ (3908386417643/25000000000000 : ℝ)^51
        have hw : |(-2435125623/10000000000 : ℝ)|=(2435125623/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-682774603/1250000000 : ℝ)|^67 ≤ (2259138159699/5000000000000 : ℝ)^51
        have hw : |(-682774603/1250000000 : ℝ)|=(682774603/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_16 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5996494967/10000000000 : ℝ)*x 0 + (302009083/625000000 : ℝ)*x 1 + (448363349/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5996494967/10000000000 : ℝ)^67 ≤ (10215232252773/20000000000000 : ℝ)^51 := by
    have hnat : (5996494967 : ℕ)^67*20000000000000^51 ≤ 10215232252773^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5996494967 10000000000 10215232252773 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (302009083/625000000 : ℝ)^67 ≤ (19231654771717/50000000000000 : ℝ)^51 := by
    have hnat : (302009083 : ℕ)^67*50000000000000^51 ≤ 19231654771717^51*625000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      302009083 625000000 19231654771717 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (448363349/2500000000 : ℝ)^67 ≤ (10460529177747/100000000000000 : ℝ)^51 := by
    have hnat : (448363349 : ℕ)^67*100000000000000^51 ≤ 10460529177747^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      448363349 2500000000 10460529177747 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5996494967/10000000000 : ℝ), (302009083/625000000 : ℝ), (448363349/2500000000 : ℝ)] ![(10215232252773/20000000000000 : ℝ), (19231654771717/50000000000000 : ℝ), (10460529177747/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5996494967/10000000000 : ℝ)|^67 ≤ (10215232252773/20000000000000 : ℝ)^51
        have hw : |(5996494967/10000000000 : ℝ)|=(5996494967/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(302009083/625000000 : ℝ)|^67 ≤ (19231654771717/50000000000000 : ℝ)^51
        have hw : |(302009083/625000000 : ℝ)|=(302009083/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(448363349/2500000000 : ℝ)|^67 ≤ (10460529177747/100000000000000 : ℝ)^51
        have hw : |(448363349/2500000000 : ℝ)|=(448363349/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5891852689/10000000000 : ℝ)*x 0 + (4920817499/10000000000 : ℝ)*x 1 + (-364880989/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5891852689/10000000000 : ℝ)^67 ≤ (49908444943551/100000000000000 : ℝ)^51 := by
    have hnat : (5891852689 : ℕ)^67*100000000000000^51 ≤ 49908444943551^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5891852689 10000000000 49908444943551 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4920817499/10000000000 : ℝ)^67 ≤ (39393221350143/100000000000000 : ℝ)^51 := by
    have hnat : (4920817499 : ℕ)^67*100000000000000^51 ≤ 39393221350143^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4920817499 10000000000 39393221350143 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (364880989/2000000000 : ℝ)^67 ≤ (10698333689557/100000000000000 : ℝ)^51 := by
    have hnat : (364880989 : ℕ)^67*100000000000000^51 ≤ 10698333689557^51*2000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      364880989 2000000000 10698333689557 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5891852689/10000000000 : ℝ), (4920817499/10000000000 : ℝ), (-364880989/2000000000 : ℝ)] ![(49908444943551/100000000000000 : ℝ), (39393221350143/100000000000000 : ℝ), (10698333689557/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5891852689/10000000000 : ℝ)|^67 ≤ (49908444943551/100000000000000 : ℝ)^51
        have hw : |(5891852689/10000000000 : ℝ)|=(5891852689/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4920817499/10000000000 : ℝ)|^67 ≤ (39393221350143/100000000000000 : ℝ)^51
        have hw : |(4920817499/10000000000 : ℝ)|=(4920817499/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-364880989/2000000000 : ℝ)|^67 ≤ (10698333689557/100000000000000 : ℝ)^51
        have hw : |(-364880989/2000000000 : ℝ)|=(364880989/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-921521491/10000000000 : ℝ)*x 0 + (5138733947/10000000000 : ℝ)*x 1 + (-6250541149/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (921521491/10000000000 : ℝ)^67 ≤ (4361585981361/100000000000000 : ℝ)^51 := by
    have hnat : (921521491 : ℕ)^67*100000000000000^51 ≤ 4361585981361^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      921521491 10000000000 4361585981361 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5138733947/10000000000 : ℝ)^67 ≤ (2606299670067/6250000000000 : ℝ)^51 := by
    have hnat : (5138733947 : ℕ)^67*6250000000000^51 ≤ 2606299670067^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5138733947 10000000000 2606299670067 6250000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6250541149/10000000000 : ℝ)^67 ≤ (10787523855431/20000000000000 : ℝ)^51 := by
    have hnat : (6250541149 : ℕ)^67*20000000000000^51 ≤ 10787523855431^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6250541149 10000000000 10787523855431 20000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-921521491/10000000000 : ℝ), (5138733947/10000000000 : ℝ), (-6250541149/10000000000 : ℝ)] ![(4361585981361/100000000000000 : ℝ), (2606299670067/6250000000000 : ℝ), (10787523855431/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-921521491/10000000000 : ℝ)|^67 ≤ (4361585981361/100000000000000 : ℝ)^51
        have hw : |(-921521491/10000000000 : ℝ)|=(921521491/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5138733947/10000000000 : ℝ)|^67 ≤ (2606299670067/6250000000000 : ℝ)^51
        have hw : |(5138733947/10000000000 : ℝ)|=(5138733947/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-6250541149/10000000000 : ℝ)|^67 ≤ (10787523855431/20000000000000 : ℝ)^51
        have hw : |(-6250541149/10000000000 : ℝ)|=(6250541149/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_22 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6325081533/10000000000 : ℝ)*x 0 + (-2135917977/10000000000 : ℝ)*x 1 + (-2103139751/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6325081533/10000000000 : ℝ)^67 ≤ (27392111196479/50000000000000 : ℝ)^51 := by
    have hnat : (6325081533 : ℕ)^67*50000000000000^51 ≤ 27392111196479^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6325081533 10000000000 27392111196479 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2135917977/10000000000 : ℝ)^67 ≤ (6580034432763/50000000000000 : ℝ)^51 := by
    have hnat : (2135917977 : ℕ)^67*50000000000000^51 ≤ 6580034432763^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2135917977 10000000000 6580034432763 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2103139751/5000000000 : ℝ)^67 ≤ (32055708735789/100000000000000 : ℝ)^51 := by
    have hnat : (2103139751 : ℕ)^67*100000000000000^51 ≤ 32055708735789^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2103139751 5000000000 32055708735789 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6325081533/10000000000 : ℝ), (-2135917977/10000000000 : ℝ), (-2103139751/5000000000 : ℝ)] ![(27392111196479/50000000000000 : ℝ), (6580034432763/50000000000000 : ℝ), (32055708735789/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6325081533/10000000000 : ℝ)|^67 ≤ (27392111196479/50000000000000 : ℝ)^51
        have hw : |(6325081533/10000000000 : ℝ)|=(6325081533/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2135917977/10000000000 : ℝ)|^67 ≤ (6580034432763/50000000000000 : ℝ)^51
        have hw : |(-2135917977/10000000000 : ℝ)|=(2135917977/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2103139751/5000000000 : ℝ)|^67 ≤ (32055708735789/100000000000000 : ℝ)^51
        have hw : |(-2103139751/5000000000 : ℝ)|=(2103139751/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_23 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (97604797/200000000 : ℝ)*x 0 + (2626650691/5000000000 : ℝ)*x 1 + (272313307/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (97604797/200000000 : ℝ)^67 ≤ (19483511112709/50000000000000 : ℝ)^51 := by
    have hnat : (97604797 : ℕ)^67*50000000000000^51 ≤ 19483511112709^51*200000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      97604797 200000000 19483511112709 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2626650691/5000000000 : ℝ)^67 ≤ (21463216826847/50000000000000 : ℝ)^51 := by
    have hnat : (2626650691 : ℕ)^67*50000000000000^51 ≤ 21463216826847^51*5000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2626650691 5000000000 21463216826847 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (272313307/1000000000 : ℝ)^67 ≤ (18106544104251/100000000000000 : ℝ)^51 := by
    have hnat : (272313307 : ℕ)^67*100000000000000^51 ≤ 18106544104251^51*1000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      272313307 1000000000 18106544104251 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(97604797/200000000 : ℝ), (2626650691/5000000000 : ℝ), (272313307/1000000000 : ℝ)] ![(19483511112709/50000000000000 : ℝ), (21463216826847/50000000000000 : ℝ), (18106544104251/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(97604797/200000000 : ℝ)|^67 ≤ (19483511112709/50000000000000 : ℝ)^51
        have hw : |(97604797/200000000 : ℝ)|=(97604797/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2626650691/5000000000 : ℝ)|^67 ≤ (21463216826847/50000000000000 : ℝ)^51
        have hw : |(2626650691/5000000000 : ℝ)|=(2626650691/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(272313307/1000000000 : ℝ)|^67 ≤ (18106544104251/100000000000000 : ℝ)^51
        have hw : |(272313307/1000000000 : ℝ)|=(272313307/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304054_s5_s5_27 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1418798603/2500000000 : ℝ)*x 0 + (1214889103/2500000000 : ℝ)*x 1 + (-2206993081/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1418798603/2500000000 : ℝ)^67 ≤ (47511444183023/100000000000000 : ℝ)^51 := by
    have hnat : (1418798603 : ℕ)^67*100000000000000^51 ≤ 47511444183023^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1418798603 2500000000 47511444183023 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1214889103/2500000000 : ℝ)^67 ≤ (19375102369503/50000000000000 : ℝ)^51 := by
    have hnat : (1214889103 : ℕ)^67*50000000000000^51 ≤ 19375102369503^51*2500000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1214889103 2500000000 19375102369503 50000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2206993081/10000000000 : ℝ)^67 ≤ (13738351058823/100000000000000 : ℝ)^51 := by
    have hnat : (2206993081 : ℕ)^67*100000000000000^51 ≤ 13738351058823^51*10000000000^67 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2206993081 10000000000 13738351058823 100000000000000 67 51 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (67/16 : ℝ)) 67 51 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1418798603/2500000000 : ℝ), (1214889103/2500000000 : ℝ), (-2206993081/10000000000 : ℝ)] ![(47511444183023/100000000000000 : ℝ), (19375102369503/50000000000000 : ℝ), (13738351058823/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1418798603/2500000000 : ℝ)|^67 ≤ (47511444183023/100000000000000 : ℝ)^51
        have hw : |(1418798603/2500000000 : ℝ)|=(1418798603/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1214889103/2500000000 : ℝ)|^67 ≤ (19375102369503/50000000000000 : ℝ)^51
        have hw : |(1214889103/2500000000 : ℝ)|=(1214889103/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2206993081/10000000000 : ℝ)|^67 ≤ (13738351058823/100000000000000 : ℝ)^51
        have hw : |(-2206993081/10000000000 : ℝ)|=(2206993081/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304054_s5 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev4 : (0 : ℝ) ≤ ((48439/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(48439/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(50749/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(50749/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-709/2000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-709/2000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((15347/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15347/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(31979/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(31979/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-20561/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-20561/100000 : ℝ)*X 1 2) := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (76617/100000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (76617/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (76617/100000 : ℝ)*P 1 ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((-1 : ℝ)*(X 0 2+X 2 2)) ∧ ((-1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((-1 : ℝ)*pair X 1 2) ∧ ((-1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base50 : ((-1 : ℝ)*X 0 0+(-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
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
  rcases hprev4 with ⟨ratio_s4_0,ratio_s4_1,ratio_s4_2⟩
  have s5_pow0 : (48439/100000 : ℝ) ^ (33/8 : ℝ) ≤ (201136117368867873/4000000000000000000 : ℝ) := by
    have hpowers : (48439/100000 : ℝ)^33 ≤ (201136117368867873/4000000000000000000 : ℝ)^8 := by
      have hnat : (48439 : ℕ)^33*4000000000000000000^8 ≤ 201136117368867873^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        48439 100000 201136117368867873 4000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (48439/100000 : ℝ)) (X := (201136117368867873/4000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s5_corner0a : (4201136117368867873/4000000000000000000 : ℝ) ≤ (10119644952237679/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (4201136117368867873/4000000000000000000 : ℝ)^8 ≤ (10119644952237679/10000000000000000 : ℝ)^33 := by
      have hnat : (4201136117368867873 : ℕ)^8*10000000000000000^33 ≤ 10119644952237679^33*4000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4201136117368867873 4000000000000000000 10119644952237679 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10119644952237679/10000000000000000 : ℝ)) (X := (4201136117368867873/4000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s5_corner0b : (2201136117368867873/2000000000000000000 : ℝ) ≤ (10235025911953971/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (2201136117368867873/2000000000000000000 : ℝ)^8 ≤ (10235025911953971/10000000000000000 : ℝ)^33 := by
      have hnat : (2201136117368867873 : ℕ)^8*10000000000000000^33 ≤ 10235025911953971^33*2000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2201136117368867873 2000000000000000000 10235025911953971 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10235025911953971/10000000000000000 : ℝ)) (X := (2201136117368867873/2000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s5_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(119644952237679/4843900000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(28845239929073/1210975000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (48439/100000 : ℝ)) (alpha := (119644952237679/4843900000000000 : ℝ)) (beta := (28845239929073/1210975000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow0,s5_corner0a]) (by linarith only [s5_pow0,s5_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (48439/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(119644952237679/4843900000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(28845239929073/1210975000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s5_pow1 : (50749/100000 : ℝ) ^ (33/8 : ℝ) ≤ (243752109753626203/4000000000000000000 : ℝ) := by
    have hpowers : (50749/100000 : ℝ)^33 ≤ (243752109753626203/4000000000000000000 : ℝ)^8 := by
      have hnat : (50749 : ℕ)^33*4000000000000000000^8 ≤ 243752109753626203^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50749 100000 243752109753626203 4000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (50749/100000 : ℝ)) (X := (243752109753626203/4000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s5_corner1a : (4243752109753626203/4000000000000000000 : ℝ) ≤ (2536108860648329/2500000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (4243752109753626203/4000000000000000000 : ℝ)^8 ≤ (2536108860648329/2500000000000000 : ℝ)^33 := by
      have hnat : (4243752109753626203 : ℕ)^8*2500000000000000^33 ≤ 2536108860648329^33*4000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4243752109753626203 4000000000000000000 2536108860648329 2500000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2536108860648329/2500000000000000 : ℝ)) (X := (4243752109753626203/4000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s5_corner1b : (2243752109753626203/2000000000000000000 : ℝ) ≤ (5141358097562337/5000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (2243752109753626203/2000000000000000000 : ℝ)^8 ≤ (5141358097562337/5000000000000000 : ℝ)^33 := by
      have hnat : (2243752109753626203 : ℕ)^8*5000000000000000^33 ≤ 5141358097562337^33*2000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2243752109753626203 2000000000000000000 5141358097562337 5000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5141358097562337/5000000000000000 : ℝ)) (X := (2243752109753626203/2000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s5_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(36108860648329/1268725000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(69140376265679/2537450000000000 : ℝ)*((-1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (50749/100000 : ℝ)) (alpha := (36108860648329/1268725000000000 : ℝ)) (beta := (69140376265679/2537450000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow1,s5_corner1a]) (by linarith only [s5_pow1,s5_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (50749/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(36108860648329/1268725000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(69140376265679/2537450000000000 : ℝ)*((-1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s5_pow2 : (709/2000 : ℝ) ^ (33/8 : ℝ) ≤ (1387289144721686753/100000000000000000000 : ℝ) := by
    have hpowers : (709/2000 : ℝ)^33 ≤ (1387289144721686753/100000000000000000000 : ℝ)^8 := by
      have hnat : (709 : ℕ)^33*100000000000000000000^8 ≤ 1387289144721686753^8*2000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        709 2000 1387289144721686753 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (709/2000 : ℝ)) (X := (1387289144721686753/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s5_corner2a : (101387289144721686753/100000000000000000000 : ℝ) ≤ (10033455946467649/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (101387289144721686753/100000000000000000000 : ℝ)^8 ≤ (10033455946467649/10000000000000000 : ℝ)^33 := by
      have hnat : (101387289144721686753 : ℕ)^8*10000000000000000^33 ≤ 10033455946467649^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        101387289144721686753 100000000000000000000 10033455946467649 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10033455946467649/10000000000000000 : ℝ)) (X := (101387289144721686753/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s5_corner2b : (51387289144721686753/50000000000000000000 : ℝ) ≤ (2013313373285771/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (51387289144721686753/50000000000000000000 : ℝ)^8 ≤ (2013313373285771/2000000000000000 : ℝ)^33 := by
      have hnat : (51387289144721686753 : ℕ)^8*2000000000000000^33 ≤ 2013313373285771^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        51387289144721686753 50000000000000000000 2013313373285771 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2013313373285771/2000000000000000 : ℝ)) (X := (51387289144721686753/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s5_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(33455946467649/3545000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(16555459980603/1772500000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (709/2000 : ℝ)) (alpha := (33455946467649/3545000000000000 : ℝ)) (beta := (16555459980603/1772500000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s5_pow2,s5_corner2a]) (by linarith only [s5_pow2,s5_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (709/2000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s4_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(33455946467649/3545000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(16555459980603/1772500000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s5_0 : ((-1731847851/10000000000 : ℝ)*X 0 0+(56495313/125000000 : ℝ)*X 0 1+(-790589293/1250000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_2 : ((5137775139/10000000000 : ℝ)*X 2 0+(2558958223/5000000000 : ℝ)*X 2 1+(2575776457/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_7 : ((-799716101/5000000000 : ℝ)*X 0 0+(811546117/2000000000 : ℝ)*X 0 1+(-3407416211/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_8 : ((5270528287/10000000000 : ℝ)*X 1 0+(-994894661/5000000000 : ℝ)*X 1 1+(-5436007859/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_9 : ((4850868691/10000000000 : ℝ)*X 2 0+(2980490957/5000000000 : ℝ)*X 2 1+(227454907/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_13 : ((2484517823/5000000000 : ℝ)*X 0 0+(5915828953/10000000000 : ℝ)*X 0 1+(-861462029/5000000000 : ℝ)*X 0 2+(2484517823/5000000000 : ℝ)*X 1 0+(5915828953/10000000000 : ℝ)*X 1 1+(-861462029/5000000000 : ℝ)*X 1 2+(2484517823/5000000000 : ℝ)*X 2 0+(5915828953/10000000000 : ℝ)*X 2 1+(-861462029/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_14 : ((-1122916137/10000000000 : ℝ)*X 0 0+(4448496673/10000000000 : ℝ)*X 0 1+(-6764925621/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_15 : ((1225220419/2500000000 : ℝ)*X 1 0+(-2435125623/10000000000 : ℝ)*X 1 1+(-682774603/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_16 : ((5996494967/10000000000 : ℝ)*X 2 0+(302009083/625000000 : ℝ)*X 2 1+(448363349/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_20 : ((5891852689/10000000000 : ℝ)*X 0 0+(4920817499/10000000000 : ℝ)*X 0 1+(-364880989/2000000000 : ℝ)*X 0 2+(5891852689/10000000000 : ℝ)*X 1 0+(4920817499/10000000000 : ℝ)*X 1 1+(-364880989/2000000000 : ℝ)*X 1 2+(5891852689/10000000000 : ℝ)*X 2 0+(4920817499/10000000000 : ℝ)*X 2 1+(-364880989/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_21 : ((-921521491/10000000000 : ℝ)*X 0 0+(5138733947/10000000000 : ℝ)*X 0 1+(-6250541149/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_22 : ((6325081533/10000000000 : ℝ)*X 1 0+(-2135917977/10000000000 : ℝ)*X 1 1+(-2103139751/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_23 : ((97604797/200000000 : ℝ)*X 2 0+(2626650691/5000000000 : ℝ)*X 2 1+(272313307/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s5_27 : ((1418798603/2500000000 : ℝ)*X 0 0+(1214889103/2500000000 : ℝ)*X 0 1+(-2206993081/10000000000 : ℝ)*X 0 2+(1418798603/2500000000 : ℝ)*X 1 0+(1214889103/2500000000 : ℝ)*X 1 1+(-2206993081/10000000000 : ℝ)*X 1 2+(1418798603/2500000000 : ℝ)*X 2 0+(1214889103/2500000000 : ℝ)*X 2 1+(-2206993081/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304054_s5_s5_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s5_0 : (0 : ℝ) ≤ ((15347/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15347/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (29763127125530052049882851/2248815062500000000000000000000 : ℝ) := by norm_num
    linear_combination (813218979681/1000000000000 : ℝ)*(base39) + (2221229/500000000000 : ℝ)*(base50) + (457615358971/1000000000000 : ℝ)*(base60) + (75979616841/12500000000 : ℝ)*(major_s5_0) + (75979616841/12500000000 : ℝ)*(major_s5_1) + (75979616841/12500000000 : ℝ)*(major_s5_2) + (31830019/1000000000000 : ℝ)*(sp_s5_0) + (1629807965727/200000000000 : ℝ)*(sp_s5_7) + (2037246380601/250000000000 : ℝ)*(sp_s5_8) + (4074536620209/500000000000 : ℝ)*(sp_s5_9) + (4007575127433/1000000000000 : ℝ)*(sp_s5_13) + (43748397/500000000000 : ℝ)*(sp_s5_14) + (173633043/1000000000000 : ℝ)*(sp_s5_15) + (8591503/100000000000 : ℝ)*(sp_s5_23) + (4007575127433/1000000000000 : ℝ)*(f.failure) + (1018644894431/125000000000 : ℝ)*(f.sum) + (1807882017417961/8995260250000000000000000000000 : ℝ)*base62 + (27998110122817/88625000000000000000000000 : ℝ)*base65 + (91726670490591/253745000000000000000000000 : ℝ)*base67 + (14102194623543/88625000000000000000000000 : ℝ)*base69 + (11859218112317469/2146453187500000000000000000000 : ℝ)*base71 + (123149812445463/242195000000000000000000000 : ℝ)*base72 + (13584314897569/31718125000000000000000000 : ℝ)*base75 + (9519692403367/484390000000000000000000000 : ℝ)*base76 + (6083284350529857177/12291154055000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base82 + (2247/12500000000000000 : ℝ)*base87 + (2247/12500000000000000 : ℝ)*base89 + (2247/12500000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s5_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(31979/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(31979/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (569340347112701796641406507/42929063750000000000000000000000 : ℝ) := by norm_num
    linear_combination (753855989911/1000000000000 : ℝ)*(base39) + (44010129177/200000000000 : ℝ)*(base60) + (1524976792983/250000000000 : ℝ)*(major_s5_0) + (1524976792983/250000000000 : ℝ)*(major_s5_1) + (1524976792983/250000000000 : ℝ)*(major_s5_2) + (203823441/1000000000000 : ℝ)*(sp_s5_0) + (10299493/500000000000 : ℝ)*(sp_s5_2) + (17540939/125000000000 : ℝ)*(sp_s5_8) + (8177781494591/1000000000000 : ℝ)*(sp_s5_14) + (8177894203973/1000000000000 : ℝ)*(sp_s5_15) + (8178013932499/1000000000000 : ℝ)*(sp_s5_16) + (4021394440053/1000000000000 : ℝ)*(sp_s5_20) + (49213453/1000000000000 : ℝ)*(sp_s5_21) + (380951537/1000000000000 : ℝ)*(sp_s5_27) + (402177539159/100000000000 : ℝ)*(f.failure) + (1635606906297/200000000000 : ℝ)*(f.sum) + (23595854173051795883/44976301250000000000000000000000 : ℝ)*base63 + (963875122743127/886250000000000000000000000 : ℝ)*base64 + (797352682855851/1268725000000000000000000000 : ℝ)*base67 + (53030476845079/443125000000000000000000000 : ℝ)*base68 + (1117394369926982483/2683066484375000000000000000000 : ℝ)*base70 + (478665163984881/1210975000000000000000000000 : ℝ)*base73 + (392658977006251/634362500000000000000000000 : ℝ)*base74 + (1441699501053291/2421950000000000000000000000 : ℝ)*base76 + (8790922713297491471/30727885137500000000000000000000 : ℝ)*base78 + (481/1250000000000000 : ℝ)*base87 + (481/1250000000000000 : ℝ)*base89 + (481/1250000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s5_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-20561/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-20561/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (177719733857490731402624907/17171625500000000000000000000000 : ℝ) := by norm_num
    linear_combination (131036183159/125000000000 : ℝ)*(base39) + (1255347/500000000000 : ℝ)*(base40) + (1790877/1000000000000 : ℝ)*(base50) + (4700775242531/1000000000000 : ℝ)*(major_s5_0) + (4700775242531/1000000000000 : ℝ)*(major_s5_1) + (4700775242531/1000000000000 : ℝ)*(major_s5_2) + (2860771/200000000000 : ℝ)*(sp_s5_2) + (45266829/1000000000000 : ℝ)*(sp_s5_9) + (8277241/1000000000000 : ℝ)*(sp_s5_13) + (91832473/500000000000 : ℝ)*(sp_s5_20) + (6302243773849/1000000000000 : ℝ)*(sp_s5_21) + (6302243773849/1000000000000 : ℝ)*(sp_s5_22) + (1575546050791/250000000000 : ℝ)*(sp_s5_23) + (774777829787/250000000000 : ℝ)*(sp_s5_27) + (1549651630667/500000000000 : ℝ)*(f.failure) + (6302243773849/1000000000000 : ℝ)*(f.sum) + (49419856380184335669/179905205000000000000000000000000 : ℝ)*base62 + (857683317762307/1772500000000000000000000000 : ℝ)*base64 + (27718018578063/79295312500000000000000000 : ℝ)*base67 + (1846930638048881/3545000000000000000000000000 : ℝ)*base68 + (935877423832478437/21464531875000000000000000000000 : ℝ)*base70 + (73975254117293/302743750000000000000000000 : ℝ)*base72 + (165933411544549/1268725000000000000000000000 : ℝ)*base75 + (1644532621146619/4843900000000000000000000000 : ℝ)*base77 + (3720888451242453851/61455770275000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base84 + (3097/6250000000000000 : ℝ)*base86 + (3097/6250000000000000 : ℝ)*base88 + (3097/6250000000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  exact ⟨ratio_s5_0,ratio_s5_1,ratio_s5_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev4 : (0 : ℝ) ≤ ((48439/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(48439/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(50749/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(50749/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-709/2000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-709/2000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((15347/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(15347/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(31979/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(31979/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-20561/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-20561/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304054_s5 p hpa hpb X hX hprev4

#print axioms solution
