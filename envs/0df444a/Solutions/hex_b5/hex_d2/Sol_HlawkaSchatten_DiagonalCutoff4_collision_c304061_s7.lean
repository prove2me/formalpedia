-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304061_s7
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:47:53.740663+00:00
-- url     : https://prove2.me/submissions/c6983401-8354-4bb7-831a-67fca1a24bca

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
theorem collision_support_c304061_s7_s7_0 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-29159451/125000000 : ℝ)*x 0 + (1144305863/2500000000 : ℝ)*x 1 + (5867699941/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (29159451/125000000 : ℝ)^133 ≤ (14709242431411/100000000000000 : ℝ)^101 := by
    have hnat : (29159451 : ℕ)^133*100000000000000^101 ≤ 14709242431411^101*125000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      29159451 125000000 14709242431411 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1144305863/2500000000 : ℝ)^133 ≤ (35733051977493/100000000000000 : ℝ)^101 := by
    have hnat : (1144305863 : ℕ)^133*100000000000000^101 ≤ 35733051977493^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1144305863 2500000000 35733051977493 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5867699941/10000000000 : ℝ)^133 ≤ (12389426392949/25000000000000 : ℝ)^101 := by
    have hnat : (5867699941 : ℕ)^133*25000000000000^101 ≤ 12389426392949^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5867699941 10000000000 12389426392949 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-29159451/125000000 : ℝ), (1144305863/2500000000 : ℝ), (5867699941/10000000000 : ℝ)] ![(14709242431411/100000000000000 : ℝ), (35733051977493/100000000000000 : ℝ), (12389426392949/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-29159451/125000000 : ℝ)|^133 ≤ (14709242431411/100000000000000 : ℝ)^101
        have hw : |(-29159451/125000000 : ℝ)|=(29159451/125000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1144305863/2500000000 : ℝ)|^133 ≤ (35733051977493/100000000000000 : ℝ)^101
        have hw : |(1144305863/2500000000 : ℝ)|=(1144305863/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5867699941/10000000000 : ℝ)|^133 ≤ (12389426392949/25000000000000 : ℝ)^101
        have hw : |(5867699941/10000000000 : ℝ)|=(5867699941/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4738054873/10000000000 : ℝ)*x 0 + (-2444640733/10000000000 : ℝ)*x 1 + (5632552809/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4738054873/10000000000 : ℝ)^133 ≤ (9348887292123/25000000000000 : ℝ)^101 := by
    have hnat : (4738054873 : ℕ)^133*25000000000000^101 ≤ 9348887292123^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4738054873 10000000000 9348887292123 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2444640733/10000000000 : ℝ)^133 ≤ (15645238439581/100000000000000 : ℝ)^101 := by
    have hnat : (2444640733 : ℕ)^133*100000000000000^101 ≤ 15645238439581^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2444640733 10000000000 15645238439581 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5632552809/10000000000 : ℝ)^133 ≤ (2347960618377/5000000000000 : ℝ)^101 := by
    have hnat : (5632552809 : ℕ)^133*5000000000000^101 ≤ 2347960618377^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5632552809 10000000000 2347960618377 5000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4738054873/10000000000 : ℝ), (-2444640733/10000000000 : ℝ), (5632552809/10000000000 : ℝ)] ![(9348887292123/25000000000000 : ℝ), (15645238439581/100000000000000 : ℝ), (2347960618377/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4738054873/10000000000 : ℝ)|^133 ≤ (9348887292123/25000000000000 : ℝ)^101
        have hw : |(4738054873/10000000000 : ℝ)|=(4738054873/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2444640733/10000000000 : ℝ)|^133 ≤ (15645238439581/100000000000000 : ℝ)^101
        have hw : |(-2444640733/10000000000 : ℝ)|=(2444640733/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5632552809/10000000000 : ℝ)|^133 ≤ (2347960618377/5000000000000 : ℝ)^101
        have hw : |(5632552809/10000000000 : ℝ)|=(5632552809/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_2 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4824859283/10000000000 : ℝ)*x 0 + (6240510627/10000000000 : ℝ)*x 1 + (-1462605661/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4824859283/10000000000 : ℝ)^133 ≤ (38300333985451/100000000000000 : ℝ)^101 := by
    have hnat : (4824859283 : ℕ)^133*100000000000000^101 ≤ 38300333985451^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4824859283 10000000000 38300333985451 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6240510627/10000000000 : ℝ)^133 ≤ (53745161875047/100000000000000 : ℝ)^101 := by
    have hnat : (6240510627 : ℕ)^133*100000000000000^101 ≤ 53745161875047^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6240510627 10000000000 53745161875047 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1462605661/10000000000 : ℝ)^133 ≤ (248578253923/3125000000000 : ℝ)^101 := by
    have hnat : (1462605661 : ℕ)^133*3125000000000^101 ≤ 248578253923^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1462605661 10000000000 248578253923 3125000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4824859283/10000000000 : ℝ), (6240510627/10000000000 : ℝ), (-1462605661/10000000000 : ℝ)] ![(38300333985451/100000000000000 : ℝ), (53745161875047/100000000000000 : ℝ), (248578253923/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4824859283/10000000000 : ℝ)|^133 ≤ (38300333985451/100000000000000 : ℝ)^101
        have hw : |(4824859283/10000000000 : ℝ)|=(4824859283/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(6240510627/10000000000 : ℝ)|^133 ≤ (53745161875047/100000000000000 : ℝ)^101
        have hw : |(6240510627/10000000000 : ℝ)|=(6240510627/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1462605661/10000000000 : ℝ)|^133 ≤ (248578253923/3125000000000 : ℝ)^101
        have hw : |(-1462605661/10000000000 : ℝ)|=(1462605661/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_6 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (2976417507/5000000000 : ℝ)*x 0 + (3151612341/10000000000 : ℝ)*x 1 + (941376601/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2976417507/5000000000 : ℝ)^133 ≤ (50506726678983/100000000000000 : ℝ)^101 := by
    have hnat : (2976417507 : ℕ)^133*100000000000000^101 ≤ 50506726678983^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2976417507 5000000000 50506726678983 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3151612341/10000000000 : ℝ)^133 ≤ (5465024353917/25000000000000 : ℝ)^101 := by
    have hnat : (3151612341 : ℕ)^133*25000000000000^101 ≤ 5465024353917^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3151612341 10000000000 5465024353917 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (941376601/2500000000 : ℝ)^133 ≤ (863536746593/3125000000000 : ℝ)^101 := by
    have hnat : (941376601 : ℕ)^133*3125000000000^101 ≤ 863536746593^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      941376601 2500000000 863536746593 3125000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2976417507/5000000000 : ℝ), (3151612341/10000000000 : ℝ), (941376601/2500000000 : ℝ)] ![(50506726678983/100000000000000 : ℝ), (5465024353917/25000000000000 : ℝ), (863536746593/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2976417507/5000000000 : ℝ)|^133 ≤ (50506726678983/100000000000000 : ℝ)^101
        have hw : |(2976417507/5000000000 : ℝ)|=(2976417507/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3151612341/10000000000 : ℝ)|^133 ≤ (5465024353917/25000000000000 : ℝ)^101
        have hw : |(3151612341/10000000000 : ℝ)|=(3151612341/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(941376601/2500000000 : ℝ)|^133 ≤ (863536746593/3125000000000 : ℝ)^101
        have hw : |(941376601/2500000000 : ℝ)|=(941376601/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-2303253009/10000000000 : ℝ)*x 0 + (3883090687/10000000000 : ℝ)*x 1 + (3252305299/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2303253009/10000000000 : ℝ)^133 ≤ (14464761525149/100000000000000 : ℝ)^101 := by
    have hnat : (2303253009 : ℕ)^133*100000000000000^101 ≤ 14464761525149^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2303253009 10000000000 14464761525149 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3883090687/10000000000 : ℝ)^133 ≤ (28775041570981/100000000000000 : ℝ)^101 := by
    have hnat : (3883090687 : ℕ)^133*100000000000000^101 ≤ 28775041570981^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3883090687 10000000000 28775041570981 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3252305299/5000000000 : ℝ)^133 ≤ (28380098444607/50000000000000 : ℝ)^101 := by
    have hnat : (3252305299 : ℕ)^133*50000000000000^101 ≤ 28380098444607^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3252305299 5000000000 28380098444607 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2303253009/10000000000 : ℝ), (3883090687/10000000000 : ℝ), (3252305299/5000000000 : ℝ)] ![(14464761525149/100000000000000 : ℝ), (28775041570981/100000000000000 : ℝ), (28380098444607/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2303253009/10000000000 : ℝ)|^133 ≤ (14464761525149/100000000000000 : ℝ)^101
        have hw : |(-2303253009/10000000000 : ℝ)|=(2303253009/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3883090687/10000000000 : ℝ)|^133 ≤ (28775041570981/100000000000000 : ℝ)^101
        have hw : |(3883090687/10000000000 : ℝ)|=(3883090687/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3252305299/5000000000 : ℝ)|^133 ≤ (28380098444607/50000000000000 : ℝ)^101
        have hw : |(3252305299/5000000000 : ℝ)|=(3252305299/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_8 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4337904791/10000000000 : ℝ)*x 0 + (-186366427/1000000000 : ℝ)*x 1 + (3208779227/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4337904791/10000000000 : ℝ)^133 ≤ (33293452445539/100000000000000 : ℝ)^101 := by
    have hnat : (4337904791 : ℕ)^133*100000000000000^101 ≤ 33293452445539^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4337904791 10000000000 33293452445539 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (186366427/1000000000 : ℝ)^133 ≤ (10944528151683/100000000000000 : ℝ)^101 := by
    have hnat : (186366427 : ℕ)^133*100000000000000^101 ≤ 10944528151683^101*1000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      186366427 1000000000 10944528151683 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3208779227/5000000000 : ℝ)^133 ≤ (27881009695123/50000000000000 : ℝ)^101 := by
    have hnat : (3208779227 : ℕ)^133*50000000000000^101 ≤ 27881009695123^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3208779227 5000000000 27881009695123 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4337904791/10000000000 : ℝ), (-186366427/1000000000 : ℝ), (3208779227/5000000000 : ℝ)] ![(33293452445539/100000000000000 : ℝ), (10944528151683/100000000000000 : ℝ), (27881009695123/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4337904791/10000000000 : ℝ)|^133 ≤ (33293452445539/100000000000000 : ℝ)^101
        have hw : |(4337904791/10000000000 : ℝ)|=(4337904791/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-186366427/1000000000 : ℝ)|^133 ≤ (10944528151683/100000000000000 : ℝ)^101
        have hw : |(-186366427/1000000000 : ℝ)|=(186366427/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3208779227/5000000000 : ℝ)|^133 ≤ (27881009695123/50000000000000 : ℝ)^101
        have hw : |(3208779227/5000000000 : ℝ)|=(3208779227/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_9 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (885079601/2000000000 : ℝ)*x 0 + (7007690029/10000000000 : ℝ)*x 1 + (-367022057/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (885079601/2000000000 : ℝ)^133 ≤ (34180532028879/100000000000000 : ℝ)^101 := by
    have hnat : (885079601 : ℕ)^133*100000000000000^101 ≤ 34180532028879^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      885079601 2000000000 34180532028879 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (7007690029/10000000000 : ℝ)^133 ≤ (31305317889463/50000000000000 : ℝ)^101 := by
    have hnat : (7007690029 : ℕ)^133*50000000000000^101 ≤ 31305317889463^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7007690029 10000000000 31305317889463 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (367022057/5000000000 : ℝ)^133 ≤ (3208832174049/100000000000000 : ℝ)^101 := by
    have hnat : (367022057 : ℕ)^133*100000000000000^101 ≤ 3208832174049^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      367022057 5000000000 3208832174049 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(885079601/2000000000 : ℝ), (7007690029/10000000000 : ℝ), (-367022057/5000000000 : ℝ)] ![(34180532028879/100000000000000 : ℝ), (31305317889463/50000000000000 : ℝ), (3208832174049/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(885079601/2000000000 : ℝ)|^133 ≤ (34180532028879/100000000000000 : ℝ)^101
        have hw : |(885079601/2000000000 : ℝ)|=(885079601/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(7007690029/10000000000 : ℝ)|^133 ≤ (31305317889463/50000000000000 : ℝ)^101
        have hw : |(7007690029/10000000000 : ℝ)|=(7007690029/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-367022057/5000000000 : ℝ)|^133 ≤ (3208832174049/100000000000000 : ℝ)^101
        have hw : |(-367022057/5000000000 : ℝ)|=(367022057/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_13 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (1463775909/2500000000 : ℝ)*x 0 + (1099750563/2500000000 : ℝ)*x 1 + (2565307759/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1463775909/2500000000 : ℝ)^133 ≤ (9883532028491/20000000000000 : ℝ)^101 := by
    have hnat : (1463775909 : ℕ)^133*20000000000000^101 ≤ 9883532028491^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1463775909 2500000000 9883532028491 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1099750563/2500000000 : ℝ)^133 ≤ (8478079777477/25000000000000 : ℝ)^101 := by
    have hnat : (1099750563 : ℕ)^133*25000000000000^101 ≤ 8478079777477^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1099750563 2500000000 8478079777477 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2565307759/10000000000 : ℝ)^133 ≤ (4167505183267/25000000000000 : ℝ)^101 := by
    have hnat : (2565307759 : ℕ)^133*25000000000000^101 ≤ 4167505183267^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2565307759 10000000000 4167505183267 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1463775909/2500000000 : ℝ), (1099750563/2500000000 : ℝ), (2565307759/10000000000 : ℝ)] ![(9883532028491/20000000000000 : ℝ), (8478079777477/25000000000000 : ℝ), (4167505183267/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1463775909/2500000000 : ℝ)|^133 ≤ (9883532028491/20000000000000 : ℝ)^101
        have hw : |(1463775909/2500000000 : ℝ)|=(1463775909/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1099750563/2500000000 : ℝ)|^133 ≤ (8478079777477/25000000000000 : ℝ)^101
        have hw : |(1099750563/2500000000 : ℝ)|=(1099750563/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2565307759/10000000000 : ℝ)|^133 ≤ (4167505183267/25000000000000 : ℝ)^101
        have hw : |(2565307759/10000000000 : ℝ)|=(2565307759/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_14 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-1397176057/10000000000 : ℝ)*x 0 + (2292858523/5000000000 : ℝ)*x 1 + (1624632481/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1397176057/10000000000 : ℝ)^133 ≤ (299570886283/4000000000000 : ℝ)^101 := by
    have hnat : (1397176057 : ℕ)^133*4000000000000^101 ≤ 299570886283^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1397176057 10000000000 299570886283 4000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2292858523/5000000000 : ℝ)^133 ≤ (35820392815371/100000000000000 : ℝ)^101 := by
    have hnat : (2292858523 : ℕ)^133*100000000000000^101 ≤ 35820392815371^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2292858523 5000000000 35820392815371 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1624632481/2500000000 : ℝ)^133 ≤ (28345167506503/50000000000000 : ℝ)^101 := by
    have hnat : (1624632481 : ℕ)^133*50000000000000^101 ≤ 28345167506503^101*2500000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1624632481 2500000000 28345167506503 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1397176057/10000000000 : ℝ), (2292858523/5000000000 : ℝ), (1624632481/2500000000 : ℝ)] ![(299570886283/4000000000000 : ℝ), (35820392815371/100000000000000 : ℝ), (28345167506503/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1397176057/10000000000 : ℝ)|^133 ≤ (299570886283/4000000000000 : ℝ)^101
        have hw : |(-1397176057/10000000000 : ℝ)|=(1397176057/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2292858523/5000000000 : ℝ)|^133 ≤ (35820392815371/100000000000000 : ℝ)^101
        have hw : |(2292858523/5000000000 : ℝ)|=(2292858523/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1624632481/2500000000 : ℝ)|^133 ≤ (28345167506503/50000000000000 : ℝ)^101
        have hw : |(1624632481/2500000000 : ℝ)|=(1624632481/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_15 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (6710791/16000000 : ℝ)*x 0 + (-1028166803/5000000000 : ℝ)*x 1 + (6411479337/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6710791/16000000 : ℝ)^133 ≤ (31849196267297/100000000000000 : ℝ)^101 := by
    have hnat : (6710791 : ℕ)^133*100000000000000^101 ≤ 31849196267297^101*16000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6710791 16000000 31849196267297 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1028166803/5000000000 : ℝ)^133 ≤ (1557291333503/12500000000000 : ℝ)^101 := by
    have hnat : (1028166803 : ℕ)^133*12500000000000^101 ≤ 1557291333503^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1028166803 5000000000 1557291333503 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (6411479337/10000000000 : ℝ)^133 ≤ (6961559132083/12500000000000 : ℝ)^101 := by
    have hnat : (6411479337 : ℕ)^133*12500000000000^101 ≤ 6961559132083^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6411479337 10000000000 6961559132083 12500000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6710791/16000000 : ℝ), (-1028166803/5000000000 : ℝ), (6411479337/10000000000 : ℝ)] ![(31849196267297/100000000000000 : ℝ), (1557291333503/12500000000000 : ℝ), (6961559132083/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6710791/16000000 : ℝ)|^133 ≤ (31849196267297/100000000000000 : ℝ)^101
        have hw : |(6710791/16000000 : ℝ)|=(6710791/16000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1028166803/5000000000 : ℝ)|^133 ≤ (1557291333503/12500000000000 : ℝ)^101
        have hw : |(-1028166803/5000000000 : ℝ)|=(1028166803/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(6411479337/10000000000 : ℝ)|^133 ≤ (6961559132083/12500000000000 : ℝ)^101
        have hw : |(6411479337/10000000000 : ℝ)|=(6411479337/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_16 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (5817381341/10000000000 : ℝ)*x 0 + (356568693/625000000 : ℝ)*x 1 + (-370062033/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5817381341/10000000000 : ℝ)^133 ≤ (24499417936669/50000000000000 : ℝ)^101 := by
    have hnat : (5817381341 : ℕ)^133*50000000000000^101 ≤ 24499417936669^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5817381341 10000000000 24499417936669 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (356568693/625000000 : ℝ)^133 ≤ (23878643566281/50000000000000 : ℝ)^101 := by
    have hnat : (356568693 : ℕ)^133*50000000000000^101 ≤ 23878643566281^101*625000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      356568693 625000000 23878643566281 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (370062033/5000000000 : ℝ)^133 ≤ (3243876980679/100000000000000 : ℝ)^101 := by
    have hnat : (370062033 : ℕ)^133*100000000000000^101 ≤ 3243876980679^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      370062033 5000000000 3243876980679 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5817381341/10000000000 : ℝ), (356568693/625000000 : ℝ), (-370062033/5000000000 : ℝ)] ![(24499417936669/50000000000000 : ℝ), (23878643566281/50000000000000 : ℝ), (3243876980679/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5817381341/10000000000 : ℝ)|^133 ≤ (24499417936669/50000000000000 : ℝ)^101
        have hw : |(5817381341/10000000000 : ℝ)|=(5817381341/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(356568693/625000000 : ℝ)|^133 ≤ (23878643566281/50000000000000 : ℝ)^101
        have hw : |(356568693/625000000 : ℝ)|=(356568693/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-370062033/5000000000 : ℝ)|^133 ≤ (3243876980679/100000000000000 : ℝ)^101
        have hw : |(-370062033/5000000000 : ℝ)|=(370062033/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_20 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (7135286353/10000000000 : ℝ)*x 0 + (177842231/625000000 : ℝ)*x 1 + (1288835901/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7135286353/10000000000 : ℝ)^133 ≤ (12823231769617/20000000000000 : ℝ)^101 := by
    have hnat : (7135286353 : ℕ)^133*20000000000000^101 ≤ 12823231769617^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7135286353 10000000000 12823231769617 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (177842231/625000000 : ℝ)^133 ≤ (19107939281729/100000000000000 : ℝ)^101 := by
    have hnat : (177842231 : ℕ)^133*100000000000000^101 ≤ 19107939281729^101*625000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      177842231 625000000 19107939281729 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1288835901/5000000000 : ℝ)^133 ≤ (8387950928379/50000000000000 : ℝ)^101 := by
    have hnat : (1288835901 : ℕ)^133*50000000000000^101 ≤ 8387950928379^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1288835901 5000000000 8387950928379 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7135286353/10000000000 : ℝ), (177842231/625000000 : ℝ), (1288835901/5000000000 : ℝ)] ![(12823231769617/20000000000000 : ℝ), (19107939281729/100000000000000 : ℝ), (8387950928379/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7135286353/10000000000 : ℝ)|^133 ≤ (12823231769617/20000000000000 : ℝ)^101
        have hw : |(7135286353/10000000000 : ℝ)|=(7135286353/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(177842231/625000000 : ℝ)|^133 ≤ (19107939281729/100000000000000 : ℝ)^101
        have hw : |(177842231/625000000 : ℝ)|=(177842231/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1288835901/5000000000 : ℝ)|^133 ≤ (8387950928379/50000000000000 : ℝ)^101
        have hw : |(1288835901/5000000000 : ℝ)|=(1288835901/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_21 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (-10677271/78125000 : ℝ)*x 0 + (2636941251/5000000000 : ℝ)*x 1 + (1175438839/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (10677271/78125000 : ℝ)^133 ≤ (1454967112671/20000000000000 : ℝ)^101 := by
    have hnat : (10677271 : ℕ)^133*20000000000000^101 ≤ 1454967112671^101*78125000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      10677271 78125000 1454967112671 20000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2636941251/5000000000 : ℝ)^133 ≤ (10765459741647/25000000000000 : ℝ)^101 := by
    have hnat : (2636941251 : ℕ)^133*25000000000000^101 ≤ 10765459741647^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2636941251 5000000000 10765459741647 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1175438839/2000000000 : ℝ)^133 ≤ (49663325452583/100000000000000 : ℝ)^101 := by
    have hnat : (1175438839 : ℕ)^133*100000000000000^101 ≤ 49663325452583^101*2000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1175438839 2000000000 49663325452583 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-10677271/78125000 : ℝ), (2636941251/5000000000 : ℝ), (1175438839/2000000000 : ℝ)] ![(1454967112671/20000000000000 : ℝ), (10765459741647/25000000000000 : ℝ), (49663325452583/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-10677271/78125000 : ℝ)|^133 ≤ (1454967112671/20000000000000 : ℝ)^101
        have hw : |(-10677271/78125000 : ℝ)|=(10677271/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2636941251/5000000000 : ℝ)|^133 ≤ (10765459741647/25000000000000 : ℝ)^101
        have hw : |(2636941251/5000000000 : ℝ)|=(2636941251/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1175438839/2000000000 : ℝ)|^133 ≤ (49663325452583/100000000000000 : ℝ)^101
        have hw : |(1175438839/2000000000 : ℝ)|=(1175438839/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_22 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (360023233/625000000 : ℝ)*x 0 + (-740955521/5000000000 : ℝ)*x 1 + (664780459/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (360023233/625000000 : ℝ)^133 ≤ (48367500201577/100000000000000 : ℝ)^101 := by
    have hnat : (360023233 : ℕ)^133*100000000000000^101 ≤ 48367500201577^101*625000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      360023233 625000000 48367500201577 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (740955521/5000000000 : ℝ)^133 ≤ (161861034143/2000000000000 : ℝ)^101 := by
    have hnat : (740955521 : ℕ)^133*2000000000000^101 ≤ 161861034143^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      740955521 5000000000 161861034143 2000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (664780459/1250000000 : ℝ)^133 ≤ (21769724035037/50000000000000 : ℝ)^101 := by
    have hnat : (664780459 : ℕ)^133*50000000000000^101 ≤ 21769724035037^101*1250000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      664780459 1250000000 21769724035037 50000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(360023233/625000000 : ℝ), (-740955521/5000000000 : ℝ), (664780459/1250000000 : ℝ)] ![(48367500201577/100000000000000 : ℝ), (161861034143/2000000000000 : ℝ), (21769724035037/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(360023233/625000000 : ℝ)|^133 ≤ (48367500201577/100000000000000 : ℝ)^101
        have hw : |(360023233/625000000 : ℝ)|=(360023233/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-740955521/5000000000 : ℝ)|^133 ≤ (161861034143/2000000000000 : ℝ)^101
        have hw : |(-740955521/5000000000 : ℝ)|=(740955521/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(664780459/1250000000 : ℝ)|^133 ≤ (21769724035037/50000000000000 : ℝ)^101
        have hw : |(664780459/1250000000 : ℝ)|=(664780459/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_23 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (4176747831/10000000000 : ℝ)*x 0 + (694396509/1000000000 : ℝ)*x 1 + (-1249337087/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4176747831/10000000000 : ℝ)^133 ≤ (31674356621119/100000000000000 : ℝ)^101 := by
    have hnat : (4176747831 : ℕ)^133*100000000000000^101 ≤ 31674356621119^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4176747831 10000000000 31674356621119 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (694396509/1000000000 : ℝ)^133 ≤ (15465493551373/25000000000000 : ℝ)^101 := by
    have hnat : (694396509 : ℕ)^133*25000000000000^101 ≤ 15465493551373^101*1000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      694396509 1000000000 15465493551373 25000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1249337087/10000000000 : ℝ)^133 ≤ (6463669169767/100000000000000 : ℝ)^101 := by
    have hnat : (1249337087 : ℕ)^133*100000000000000^101 ≤ 6463669169767^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1249337087 10000000000 6463669169767 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4176747831/10000000000 : ℝ), (694396509/1000000000 : ℝ), (-1249337087/10000000000 : ℝ)] ![(31674356621119/100000000000000 : ℝ), (15465493551373/25000000000000 : ℝ), (6463669169767/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4176747831/10000000000 : ℝ)|^133 ≤ (31674356621119/100000000000000 : ℝ)^101
        have hw : |(4176747831/10000000000 : ℝ)|=(4176747831/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(694396509/1000000000 : ℝ)|^133 ≤ (15465493551373/25000000000000 : ℝ)^101
        have hw : |(694396509/1000000000 : ℝ)|=(694396509/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1249337087/10000000000 : ℝ)|^133 ≤ (6463669169767/100000000000000 : ℝ)^101
        have hw : |(-1249337087/10000000000 : ℝ)|=(1249337087/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c304061_s7_s7_27 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ)) (x : Fin 3 → ℝ) :
    (7348781693/10000000000 : ℝ)*x 0 + (1238384111/5000000000 : ℝ)*x 1 + (265354429/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (7348781693/10000000000 : ℝ)^133 ≤ (66654293443467/100000000000000 : ℝ)^101 := by
    have hnat : (7348781693 : ℕ)^133*100000000000000^101 ≤ 66654293443467^101*10000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      7348781693 10000000000 66654293443467 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1238384111/5000000000 : ℝ)^133 ≤ (15916554015401/100000000000000 : ℝ)^101 := by
    have hnat : (1238384111 : ℕ)^133*100000000000000^101 ≤ 15916554015401^101*5000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1238384111 5000000000 15916554015401 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (265354429/1000000000 : ℝ)^133 ≤ (17429152526887/100000000000000 : ℝ)^101 := by
    have hnat : (265354429 : ℕ)^133*100000000000000^101 ≤ 17429152526887^101*1000000000^133 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      265354429 1000000000 17429152526887 100000000000000 133 101 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (133/32 : ℝ)) 133 101 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(7348781693/10000000000 : ℝ), (1238384111/5000000000 : ℝ), (265354429/1000000000 : ℝ)] ![(66654293443467/100000000000000 : ℝ), (15916554015401/100000000000000 : ℝ), (17429152526887/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(7348781693/10000000000 : ℝ)|^133 ≤ (66654293443467/100000000000000 : ℝ)^101
        have hw : |(7348781693/10000000000 : ℝ)|=(7348781693/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1238384111/5000000000 : ℝ)|^133 ≤ (15916554015401/100000000000000 : ℝ)^101
        have hw : |(1238384111/5000000000 : ℝ)|=(1238384111/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(265354429/1000000000 : ℝ)|^133 ≤ (17429152526887/100000000000000 : ℝ)^101
        have hw : |(265354429/1000000000 : ℝ)|=(265354429/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c304061_s7 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev6 : (0 : ℝ) ≤ ((52199/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(52199/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(58891/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(58891/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(53163/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(53163/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((32811/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(32811/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38137/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38137/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34949/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(34949/100000 : ℝ)*X 1 2) := by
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
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (76617/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (76617/100000 : ℝ)*P 2 ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((-1 : ℝ)*(X 0 1+X 1 1)) ∧ ((-1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((-1 : ℝ)*pair X 2 1) ∧ ((-1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base13 : ((1 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 2).2]
  have base15 : ((1 : ℝ)*X 1 0+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 0).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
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
  rcases hprev6 with ⟨ratio_s6_0,ratio_s6_1,ratio_s6_2⟩
  have s7_pow0 : (52199/100000 : ℝ) ^ (33/8 : ℝ) ≤ (6844732897683055391/100000000000000000000 : ℝ) := by
    have hpowers : (52199/100000 : ℝ)^33 ≤ (6844732897683055391/100000000000000000000 : ℝ)^8 := by
      have hnat : (52199 : ℕ)^33*100000000000000000000^8 ≤ 6844732897683055391^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52199 100000 6844732897683055391 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (52199/100000 : ℝ)) (X := (6844732897683055391/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner0a : (106844732897683055391/100000000000000000000 : ℝ) ≤ (2032359109494149/2000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (106844732897683055391/100000000000000000000 : ℝ)^8 ≤ (2032359109494149/2000000000000000 : ℝ)^33 := by
      have hnat : (106844732897683055391 : ℕ)^8*2000000000000000^33 ≤ 2032359109494149^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        106844732897683055391 100000000000000000000 2032359109494149 2000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2032359109494149/2000000000000000 : ℝ)) (X := (106844732897683055391/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner0b : (56844732897683055391/50000000000000000000 : ℝ) ≤ (2578979810029343/2500000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (56844732897683055391/50000000000000000000 : ℝ)^8 ≤ (2578979810029343/2500000000000000 : ℝ)^33 := by
      have hnat : (56844732897683055391 : ℕ)^8*2500000000000000^33 ≤ 2578979810029343^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        56844732897683055391 50000000000000000000 2578979810029343 2500000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2578979810029343/2500000000000000 : ℝ)) (X := (56844732897683055391/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s7_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(32359109494149/1043980000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(154123692646627/5219900000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (52199/100000 : ℝ)) (alpha := (32359109494149/1043980000000000 : ℝ)) (beta := (154123692646627/5219900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow0,s7_corner0a]) (by linarith only [s7_pow0,s7_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (52199/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(32359109494149/1043980000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(154123692646627/5219900000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s7_pow1 : (58891/100000 : ℝ) ^ (33/8 : ℝ) ≤ (11257756007383396253/100000000000000000000 : ℝ) := by
    have hpowers : (58891/100000 : ℝ)^33 ≤ (11257756007383396253/100000000000000000000 : ℝ)^8 := by
      have hnat : (58891 : ℕ)^33*100000000000000000000^8 ≤ 11257756007383396253^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        58891 100000 11257756007383396253 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (58891/100000 : ℝ)) (X := (11257756007383396253/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner1a : (111257756007383396253/100000000000000000000 : ℝ) ≤ (10261989996743659/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (111257756007383396253/100000000000000000000 : ℝ)^8 ≤ (10261989996743659/10000000000000000 : ℝ)^33 := by
      have hnat : (111257756007383396253 : ℕ)^8*10000000000000000^33 ≤ 10261989996743659^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        111257756007383396253 100000000000000000000 10261989996743659 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10261989996743659/10000000000000000 : ℝ)) (X := (111257756007383396253/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner1b : (61257756007383396253/50000000000000000000 : ℝ) ≤ (262615082149209/250000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (61257756007383396253/50000000000000000000 : ℝ)^8 ≤ (262615082149209/250000000000000 : ℝ)^33 := by
      have hnat : (61257756007383396253 : ℕ)^8*250000000000000^33 ≤ 262615082149209^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        61257756007383396253 50000000000000000000 262615082149209 250000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (262615082149209/250000000000000 : ℝ)) (X := (61257756007383396253/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s7_1 : P 1 ≤ ((1 : ℝ)*(X 0 1+X 2 1))+(261989996743659/5889100000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(242613289224701/5889100000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (58891/100000 : ℝ)) (alpha := (261989996743659/5889100000000000 : ℝ)) (beta := (242613289224701/5889100000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow1,s7_corner1a]) (by linarith only [s7_pow1,s7_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (58891/100000 : ℝ)*((1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_1])
    change lpNorm p (pair X 1) ≤ ((1 : ℝ)*pair X 1 1)+(261989996743659/5889100000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(242613289224701/5889100000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s7_pow2 : (53163/100000 : ℝ) ^ (33/8 : ℝ) ≤ (7381406216041054413/100000000000000000000 : ℝ) := by
    have hpowers : (53163/100000 : ℝ)^33 ≤ (7381406216041054413/100000000000000000000 : ℝ)^8 := by
      have hnat : (53163 : ℕ)^33*100000000000000000000^8 ≤ 7381406216041054413^8*100000^33 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        53163 100000 7381406216041054413 100000000000000000000 33 8 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (53163/100000 : ℝ)) (X := (7381406216041054413/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner2a : (107381406216041054413/100000000000000000000 : ℝ) ≤ (5087072941094053/5000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (107381406216041054413/100000000000000000000 : ℝ)^8 ≤ (5087072941094053/5000000000000000 : ℝ)^33 := by
      have hnat : (107381406216041054413 : ℕ)^8*5000000000000000^33 ≤ 5087072941094053^33*100000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        107381406216041054413 100000000000000000000 5087072941094053 5000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5087072941094053/5000000000000000 : ℝ)) (X := (107381406216041054413/100000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have s7_corner2b : (57381406216041054413/50000000000000000000 : ℝ) ≤ (10339445691958713/10000000000000000 : ℝ) ^ (33/8 : ℝ) := by
    have hpowers : (57381406216041054413/50000000000000000000 : ℝ)^8 ≤ (10339445691958713/10000000000000000 : ℝ)^33 := by
      have hnat : (57381406216041054413 : ℕ)^8*10000000000000000^33 ≤ 10339445691958713^33*50000000000000000000^8 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        57381406216041054413 50000000000000000000 10339445691958713 10000000000000000 8 33 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10339445691958713/10000000000000000 : ℝ)) (X := (57381406216041054413/50000000000000000000 : ℝ)) (by norm_num) 33 8 (by norm_num) hpowers
    exact h
  have major_s7_2 : P 2 ≤ ((1 : ℝ)*(X 0 2+X 1 2))+(87072941094053/2658150000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(165299809770607/5316300000000000 : ℝ)*((-1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (33/8 : ℝ)) (rho := (53163/100000 : ℝ)) (alpha := (87072941094053/2658150000000000 : ℝ)) (beta := (165299809770607/5316300000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s7_pow2,s7_corner2a]) (by linarith only [s7_pow2,s7_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (53163/100000 : ℝ)*((1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s6_2])
    change lpNorm p (pair X 2) ≤ ((1 : ℝ)*pair X 2 2)+(87072941094053/2658150000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(165299809770607/5316300000000000 : ℝ)*((-1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s7_0 : ((-29159451/125000000 : ℝ)*X 0 0+(1144305863/2500000000 : ℝ)*X 0 1+(5867699941/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_1 : ((4738054873/10000000000 : ℝ)*X 1 0+(-2444640733/10000000000 : ℝ)*X 1 1+(5632552809/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_2 : ((4824859283/10000000000 : ℝ)*X 2 0+(6240510627/10000000000 : ℝ)*X 2 1+(-1462605661/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_6 : ((2976417507/5000000000 : ℝ)*X 0 0+(3151612341/10000000000 : ℝ)*X 0 1+(941376601/2500000000 : ℝ)*X 0 2+(2976417507/5000000000 : ℝ)*X 1 0+(3151612341/10000000000 : ℝ)*X 1 1+(941376601/2500000000 : ℝ)*X 1 2+(2976417507/5000000000 : ℝ)*X 2 0+(3151612341/10000000000 : ℝ)*X 2 1+(941376601/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_7 : ((-2303253009/10000000000 : ℝ)*X 0 0+(3883090687/10000000000 : ℝ)*X 0 1+(3252305299/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_8 : ((4337904791/10000000000 : ℝ)*X 1 0+(-186366427/1000000000 : ℝ)*X 1 1+(3208779227/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_9 : ((885079601/2000000000 : ℝ)*X 2 0+(7007690029/10000000000 : ℝ)*X 2 1+(-367022057/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_13 : ((1463775909/2500000000 : ℝ)*X 0 0+(1099750563/2500000000 : ℝ)*X 0 1+(2565307759/10000000000 : ℝ)*X 0 2+(1463775909/2500000000 : ℝ)*X 1 0+(1099750563/2500000000 : ℝ)*X 1 1+(2565307759/10000000000 : ℝ)*X 1 2+(1463775909/2500000000 : ℝ)*X 2 0+(1099750563/2500000000 : ℝ)*X 2 1+(2565307759/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_14 : ((-1397176057/10000000000 : ℝ)*X 0 0+(2292858523/5000000000 : ℝ)*X 0 1+(1624632481/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_15 : ((6710791/16000000 : ℝ)*X 1 0+(-1028166803/5000000000 : ℝ)*X 1 1+(6411479337/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_16 : ((5817381341/10000000000 : ℝ)*X 2 0+(356568693/625000000 : ℝ)*X 2 1+(-370062033/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_20 : ((7135286353/10000000000 : ℝ)*X 0 0+(177842231/625000000 : ℝ)*X 0 1+(1288835901/5000000000 : ℝ)*X 0 2+(7135286353/10000000000 : ℝ)*X 1 0+(177842231/625000000 : ℝ)*X 1 1+(1288835901/5000000000 : ℝ)*X 1 2+(7135286353/10000000000 : ℝ)*X 2 0+(177842231/625000000 : ℝ)*X 2 1+(1288835901/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_21 : ((-10677271/78125000 : ℝ)*X 0 0+(2636941251/5000000000 : ℝ)*X 0 1+(1175438839/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_22 : ((360023233/625000000 : ℝ)*X 1 0+(-740955521/5000000000 : ℝ)*X 1 1+(664780459/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_23 : ((4176747831/10000000000 : ℝ)*X 2 0+(694396509/1000000000 : ℝ)*X 2 1+(-1249337087/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s7_27 : ((7348781693/10000000000 : ℝ)*X 0 0+(1238384111/5000000000 : ℝ)*X 0 1+(265354429/1000000000 : ℝ)*X 0 2+(7348781693/10000000000 : ℝ)*X 1 0+(1238384111/5000000000 : ℝ)*X 1 1+(265354429/1000000000 : ℝ)*X 1 2+(7348781693/10000000000 : ℝ)*X 2 0+(1238384111/5000000000 : ℝ)*X 2 1+(265354429/1000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c304061_s7_s7_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s7_0 : (0 : ℝ) ≤ ((32811/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(32811/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (1031489228961010435413507211/217379342565000000000000000000000 : ℝ) := by norm_num
    linear_combination (79716580127/100000000000 : ℝ)*(base59) + (2518306250863/500000000000 : ℝ)*(major_s7_0) + (2518306250863/500000000000 : ℝ)*(major_s7_1) + (2518306250863/500000000000 : ℝ)*(major_s7_2) + (1836261/200000000000 : ℝ)*(sp_s7_0) + (78329/1000000000000 : ℝ)*(sp_s7_1) + (13730227/1000000000000 : ℝ)*(sp_s7_6) + (3376242655793/500000000000 : ℝ)*(sp_s7_7) + (6752347450907/1000000000000 : ℝ)*(sp_s7_8) + (270098391897/40000000000 : ℝ)*(sp_s7_9) + (33207129047/10000000000 : ℝ)*(sp_s7_13) + (1146963/500000000000 : ℝ)*(sp_s7_14) + (149257581/1000000000000 : ℝ)*(sp_s7_15) + (36989393/1000000000000 : ℝ)*(sp_s7_23) + (3320726634927/1000000000000 : ℝ)*(f.failure) + (6752496786817/1000000000000 : ℝ)*(f.sum) + (345814856730486259/874531350000000000000000000000 : ℝ)*base62 + (38675511781879/664537500000000000000000000 : ℝ)*base64 + (282990806589347/736137500000000000000000000 : ℝ)*base67 + (536743794601273/2658150000000000000000000000 : ℝ)*base69 + (22389262220065076411/34688192962500000000000000000000 : ℝ)*base70 + (965582377298821/2609950000000000000000000000 : ℝ)*base73 + (716306824500413/2944550000000000000000000000 : ℝ)*base74 + (141573365722311/521990000000000000000000000 : ℝ)*base76 + (2216869115842303341/21957509350000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base85 + (5993/12500000000000000 : ℝ)*base87 + (5993/12500000000000000 : ℝ)*base89 + (5993/12500000000000000 : ℝ)*base91 + hcertificate_margin
  have ratio_s7_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38137/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38137/100000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (293502930190651614529/59070000000000000000000000 : ℝ) := by norm_num
    linear_combination (473/20000000000 : ℝ)*(base13) + (129337/250000000000 : ℝ)*(base39) + (213680470009/500000000000 : ℝ)*(base59) + (194287544859/40000000000 : ℝ)*(major_s7_0) + (194287544859/40000000000 : ℝ)*(major_s7_1) + (194287544859/40000000000 : ℝ)*(major_s7_2) + (17918279/1000000000000 : ℝ)*(sp_s7_2) + (233849/40000000000 : ℝ)*(sp_s7_6) + (3612513/125000000000 : ℝ)*(sp_s7_7) + (3255958663811/500000000000 : ℝ)*(sp_s7_14) + (406996640711/62500000000 : ℝ)*(sp_s7_15) + (6511928333097/1000000000000 : ℝ)*(sp_s7_16) + (400293156753/125000000000 : ℝ)*(sp_s7_20) + (19558769/250000000000 : ℝ)*(sp_s7_27) + (1601214667663/500000000000 : ℝ)*(f.failure) + (406996640711/62500000000 : ℝ)*(f.sum) + (14420175658704701/23320836000000000000000000000 : ℝ)*base63 + (8496772674917/354420000000000000000000000 : ℝ)*base64 + (643738376279661/1177820000000000000000000000 : ℝ)*base66 + (1569474820691/35442000000000000000000000 : ℝ)*base69 + (403176898152290491/925018479000000000000000000000 : ℝ)*base71 + (26826284415447/208796000000000000000000000 : ℝ)*base72 + (18681248519963/1177820000000000000000000000 : ℝ)*base74 + (83789483953737/208796000000000000000000000 : ℝ)*base76 + (2302388470586218801/4391501870000000000000000000000 : ℝ)*base79 + (4067/6250000000000000 : ℝ)*base87 + (4067/6250000000000000 : ℝ)*base89 + (4067/6250000000000000 : ℝ)*base91 + (1/1000000000000 : ℝ)*base92 + hcertificate_margin
  have ratio_s7_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34949/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(34949/100000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (123819660286466826690947237/8626164387500000000000000000000 : ℝ) := by norm_num
    linear_combination (2026191/250000000000 : ℝ)*(base15) + (141195807757/500000000000 : ℝ)*(base40) + (109963779849/250000000000 : ℝ)*(base59) + (4463449587741/1000000000000 : ℝ)*(major_s7_0) + (4463449587741/1000000000000 : ℝ)*(major_s7_1) + (4463449587741/1000000000000 : ℝ)*(major_s7_2) + (898037/250000000000 : ℝ)*(sp_s7_1) + (6212619/40000000000 : ℝ)*(sp_s7_2) + (52385577/1000000000000 : ℝ)*(sp_s7_9) + (444996991/1000000000000 : ℝ)*(sp_s7_20) + (5984064080847/1000000000000 : ℝ)*(sp_s7_21) + (1196810476787/200000000000 : ℝ)*(sp_s7_22) + (1495964094949/250000000000 : ℝ)*(sp_s7_23) + (1471192656491/500000000000 : ℝ)*(sp_s7_27) + (735707577493/250000000000 : ℝ)*(f.failure) + (5984064080847/1000000000000 : ℝ)*(f.sum) + (314319338365639711/583020900000000000000000000000 : ℝ)*base62 + (920460925627069/1772100000000000000000000000 : ℝ)*base64 + (1360143506877129/5889100000000000000000000000 : ℝ)*base66 + (330199810210937/443025000000000000000000000 : ℝ)*base68 + (7365527556278174683/46250923950000000000000000000000 : ℝ)*base70 + (2496580277572253/5219900000000000000000000000 : ℝ)*base72 + (6052582653348531/5889100000000000000000000000 : ℝ)*base74 + (88458971589983/208796000000000000000000000 : ℝ)*base76 + (12957803734353694681/21957509350000000000000000000000 : ℝ)*base78 + (1/1000000000000 : ℝ)*base85 + (419/1562500000000000 : ℝ)*base86 + (419/1562500000000000 : ℝ)*base88 + (419/1562500000000000 : ℝ)*base90 + (1/1000000000000 : ℝ)*base93 + hcertificate_margin
  exact ⟨ratio_s7_0,ratio_s7_1,ratio_s7_2⟩

end HlawkaSchatten.DiagonalCutoff4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev6 : (0 : ℝ) ≤ ((52199/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(52199/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(58891/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(58891/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(53163/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(53163/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((32811/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(32811/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(38137/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(38137/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(34949/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(34949/100000 : ℝ)*X 1 2) := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304061_s7 p hpa hpb X hX hprev6

#print axioms solution
