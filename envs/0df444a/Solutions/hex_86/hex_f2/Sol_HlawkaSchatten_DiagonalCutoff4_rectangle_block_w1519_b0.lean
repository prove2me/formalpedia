-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1519_b0
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T23:57:07.714447+00:00
-- url     : https://prove2.me/submissions/0c6cc0f9-a659-423a-b024-68c9dce563da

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
theorem support_rectangle_w1519_s0_0 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1678435081/10000000000 : ℝ)*x 0 + (5907459073/10000000000 : ℝ)*x 1 + (75910937/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1678435081/10000000000 : ℝ)^4535 ≤ (9973423016639/100000000000000 : ℝ)^3511 := by
    have hnat : (1678435081 : ℕ)^4535*100000000000000^3511 ≤ 9973423016639^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1678435081 10000000000 9973423016639 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5907459073/10000000000 : ℝ)^4535 ≤ (50667403013247/100000000000000 : ℝ)^3511 := by
    have hnat : (5907459073 : ℕ)^4535*100000000000000^3511 ≤ 50667403013247^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5907459073 10000000000 50667403013247 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (75910937/156250000 : ℝ)^4535 ≤ (39359173958979/100000000000000 : ℝ)^3511 := by
    have hnat : (75910937 : ℕ)^4535*100000000000000^3511 ≤ 39359173958979^3511*156250000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      75910937 156250000 39359173958979 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1678435081/10000000000 : ℝ), (5907459073/10000000000 : ℝ), (75910937/156250000 : ℝ)] ![(9973423016639/100000000000000 : ℝ), (50667403013247/100000000000000 : ℝ), (39359173958979/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1678435081/10000000000 : ℝ)|^4535 ≤ (9973423016639/100000000000000 : ℝ)^3511
        have hw : |(-1678435081/10000000000 : ℝ)|=(1678435081/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5907459073/10000000000 : ℝ)|^4535 ≤ (50667403013247/100000000000000 : ℝ)^3511
        have hw : |(5907459073/10000000000 : ℝ)|=(5907459073/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(75910937/156250000 : ℝ)|^4535 ≤ (39359173958979/100000000000000 : ℝ)^3511
        have hw : |(75910937/156250000 : ℝ)|=(75910937/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s0_1 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1369114611/2500000000 : ℝ)*x 0 + (-2265980649/10000000000 : ℝ)*x 1 + (971659971/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1369114611/2500000000 : ℝ)^4535 ≤ (1435760592051/3125000000000 : ℝ)^3511 := by
    have hnat : (1369114611 : ℕ)^4535*3125000000000^3511 ≤ 1435760592051^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1369114611 2500000000 1435760592051 3125000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2265980649/10000000000 : ℝ)^4535 ≤ (7348244133847/50000000000000 : ℝ)^3511 := by
    have hnat : (2265980649 : ℕ)^4535*50000000000000^3511 ≤ 7348244133847^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2265980649 10000000000 7348244133847 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (971659971/2000000000 : ℝ)^4535 ≤ (19679586388259/50000000000000 : ℝ)^3511 := by
    have hnat : (971659971 : ℕ)^4535*50000000000000^3511 ≤ 19679586388259^3511*2000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      971659971 2000000000 19679586388259 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1369114611/2500000000 : ℝ), (-2265980649/10000000000 : ℝ), (971659971/2000000000 : ℝ)] ![(1435760592051/3125000000000 : ℝ), (7348244133847/50000000000000 : ℝ), (19679586388259/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1369114611/2500000000 : ℝ)|^4535 ≤ (1435760592051/3125000000000 : ℝ)^3511
        have hw : |(1369114611/2500000000 : ℝ)|=(1369114611/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2265980649/10000000000 : ℝ)|^4535 ≤ (7348244133847/50000000000000 : ℝ)^3511
        have hw : |(-2265980649/10000000000 : ℝ)|=(2265980649/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(971659971/2000000000 : ℝ)|^4535 ≤ (19679586388259/50000000000000 : ℝ)^3511
        have hw : |(971659971/2000000000 : ℝ)|=(971659971/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s0_2 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1369114641/2500000000 : ℝ)*x 0 + (4858299913/10000000000 : ℝ)*x 1 + (-2265980421/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1369114641/2500000000 : ℝ)^4535 ≤ (45944340245981/100000000000000 : ℝ)^3511 := by
    have hnat : (1369114641 : ℕ)^4535*100000000000000^3511 ≤ 45944340245981^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1369114641 2500000000 45944340245981 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4858299913/10000000000 : ℝ)^4535 ≤ (7871834676689/20000000000000 : ℝ)^3511 := by
    have hnat : (4858299913 : ℕ)^4535*20000000000000^3511 ≤ 7871834676689^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4858299913 10000000000 7871834676689 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2265980421/10000000000 : ℝ)^4535 ≤ (1469648635767/10000000000000 : ℝ)^3511 := by
    have hnat : (2265980421 : ℕ)^4535*10000000000000^3511 ≤ 1469648635767^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2265980421 10000000000 1469648635767 10000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1369114641/2500000000 : ℝ), (4858299913/10000000000 : ℝ), (-2265980421/10000000000 : ℝ)] ![(45944340245981/100000000000000 : ℝ), (7871834676689/20000000000000 : ℝ), (1469648635767/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1369114641/2500000000 : ℝ)|^4535 ≤ (45944340245981/100000000000000 : ℝ)^3511
        have hw : |(1369114641/2500000000 : ℝ)|=(1369114641/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4858299913/10000000000 : ℝ)|^4535 ≤ (7871834676689/20000000000000 : ℝ)^3511
        have hw : |(4858299913/10000000000 : ℝ)|=(4858299913/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2265980421/10000000000 : ℝ)|^4535 ≤ (1469648635767/10000000000000 : ℝ)^3511
        have hw : |(-2265980421/10000000000 : ℝ)|=(2265980421/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s0_3 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4143261601/10000000000 : ℝ)*x 0 + (3091348081/10000000000 : ℝ)*x 1 + (5482145751/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4143261601/10000000000 : ℝ)^4535 ≤ (32043387109461/100000000000000 : ℝ)^3511 := by
    have hnat : (4143261601 : ℕ)^4535*100000000000000^3511 ≤ 32043387109461^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4143261601 10000000000 32043387109461 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3091348081/10000000000 : ℝ)^4535 ≤ (21950635562169/100000000000000 : ℝ)^3511 := by
    have hnat : (3091348081 : ℕ)^4535*100000000000000^3511 ≤ 21950635562169^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3091348081 10000000000 21950635562169 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5482145751/10000000000 : ℝ)^4535 ≤ (9201195461663/20000000000000 : ℝ)^3511 := by
    have hnat : (5482145751 : ℕ)^4535*20000000000000^3511 ≤ 9201195461663^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5482145751 10000000000 9201195461663 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4143261601/10000000000 : ℝ), (3091348081/10000000000 : ℝ), (5482145751/10000000000 : ℝ)] ![(32043387109461/100000000000000 : ℝ), (21950635562169/100000000000000 : ℝ), (9201195461663/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4143261601/10000000000 : ℝ)|^4535 ≤ (32043387109461/100000000000000 : ℝ)^3511
        have hw : |(4143261601/10000000000 : ℝ)|=(4143261601/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3091348081/10000000000 : ℝ)|^4535 ≤ (21950635562169/100000000000000 : ℝ)^3511
        have hw : |(3091348081/10000000000 : ℝ)|=(3091348081/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5482145751/10000000000 : ℝ)|^4535 ≤ (9201195461663/20000000000000 : ℝ)^3511
        have hw : |(5482145751/10000000000 : ℝ)|=(5482145751/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s0_4 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1681896009/10000000000 : ℝ)*x 0 + (4885025211/10000000000 : ℝ)*x 1 + (5879777601/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1681896009/10000000000 : ℝ)^4535 ≤ (2499998524441/25000000000000 : ℝ)^3511 := by
    have hnat : (1681896009 : ℕ)^4535*25000000000000^3511 ≤ 2499998524441^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1681896009 10000000000 2499998524441 25000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4885025211/10000000000 : ℝ)^4535 ≤ (19819528817413/50000000000000 : ℝ)^3511 := by
    have hnat : (4885025211 : ℕ)^4535*50000000000000^3511 ≤ 19819528817413^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4885025211 10000000000 19819528817413 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5879777601/10000000000 : ℝ)^4535 ≤ (50360948253723/100000000000000 : ℝ)^3511 := by
    have hnat : (5879777601 : ℕ)^4535*100000000000000^3511 ≤ 50360948253723^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5879777601 10000000000 50360948253723 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1681896009/10000000000 : ℝ), (4885025211/10000000000 : ℝ), (5879777601/10000000000 : ℝ)] ![(2499998524441/25000000000000 : ℝ), (19819528817413/50000000000000 : ℝ), (50360948253723/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1681896009/10000000000 : ℝ)|^4535 ≤ (2499998524441/25000000000000 : ℝ)^3511
        have hw : |(-1681896009/10000000000 : ℝ)|=(1681896009/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4885025211/10000000000 : ℝ)|^4535 ≤ (19819528817413/50000000000000 : ℝ)^3511
        have hw : |(4885025211/10000000000 : ℝ)|=(4885025211/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5879777601/10000000000 : ℝ)|^4535 ≤ (50360948253723/100000000000000 : ℝ)^3511
        have hw : |(5879777601/10000000000 : ℝ)|=(5879777601/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s0_5 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (648723249/1250000000 : ℝ)*x 0 + (-1244503001/10000000000 : ℝ)*x 1 + (2939888823/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (648723249/1250000000 : ℝ)^4535 ≤ (21430950032241/50000000000000 : ℝ)^3511 := by
    have hnat : (648723249 : ℕ)^4535*50000000000000^3511 ≤ 21430950032241^3511*1250000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      648723249 1250000000 21430950032241 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1244503001/10000000000 : ℝ)^4535 ≤ (6777151172401/100000000000000 : ℝ)^3511 := by
    have hnat : (1244503001 : ℕ)^4535*100000000000000^3511 ≤ 6777151172401^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1244503001 10000000000 6777151172401 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2939888823/5000000000 : ℝ)^4535 ≤ (10072189750313/20000000000000 : ℝ)^3511 := by
    have hnat : (2939888823 : ℕ)^4535*20000000000000^3511 ≤ 10072189750313^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2939888823 5000000000 10072189750313 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(648723249/1250000000 : ℝ), (-1244503001/10000000000 : ℝ), (2939888823/5000000000 : ℝ)] ![(21430950032241/50000000000000 : ℝ), (6777151172401/100000000000000 : ℝ), (10072189750313/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(648723249/1250000000 : ℝ)|^4535 ≤ (21430950032241/50000000000000 : ℝ)^3511
        have hw : |(648723249/1250000000 : ℝ)|=(648723249/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1244503001/10000000000 : ℝ)|^4535 ≤ (6777151172401/100000000000000 : ℝ)^3511
        have hw : |(-1244503001/10000000000 : ℝ)|=(1244503001/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2939888823/5000000000 : ℝ)|^4535 ≤ (10072189750313/20000000000000 : ℝ)^3511
        have hw : |(2939888823/5000000000 : ℝ)|=(2939888823/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s0_6 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (162180811/312500000 : ℝ)*x 0 + (5879777791/10000000000 : ℝ)*x 1 + (-622251417/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (162180811/312500000 : ℝ)^4535 ≤ (2678868727361/6250000000000 : ℝ)^3511 := by
    have hnat : (162180811 : ℕ)^4535*6250000000000^3511 ≤ 2678868727361^3511*312500000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      162180811 312500000 2678868727361 6250000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5879777791/10000000000 : ℝ)^4535 ≤ (12590237588931/25000000000000 : ℝ)^3511 := by
    have hnat : (5879777791 : ℕ)^4535*25000000000000^3511 ≤ 12590237588931^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5879777791 10000000000 12590237588931 25000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (622251417/5000000000 : ℝ)^4535 ≤ (1355429999547/20000000000000 : ℝ)^3511 := by
    have hnat : (622251417 : ℕ)^4535*20000000000000^3511 ≤ 1355429999547^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      622251417 5000000000 1355429999547 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(162180811/312500000 : ℝ), (5879777791/10000000000 : ℝ), (-622251417/5000000000 : ℝ)] ![(2678868727361/6250000000000 : ℝ), (12590237588931/25000000000000 : ℝ), (1355429999547/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(162180811/312500000 : ℝ)|^4535 ≤ (2678868727361/6250000000000 : ℝ)^3511
        have hw : |(162180811/312500000 : ℝ)|=(162180811/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5879777791/10000000000 : ℝ)|^4535 ≤ (12590237588931/25000000000000 : ℝ)^3511
        have hw : |(5879777791/10000000000 : ℝ)|=(5879777791/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-622251417/5000000000 : ℝ)|^4535 ≤ (1355429999547/20000000000000 : ℝ)^3511
        have hw : |(-622251417/5000000000 : ℝ)|=(622251417/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s0_7 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (830229639/2000000000 : ℝ)*x 0 + (5421244863/10000000000 : ℝ)*x 1 + (394303523/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (830229639/2000000000 : ℝ)^4535 ≤ (32122191876121/100000000000000 : ℝ)^3511 := by
    have hnat : (830229639 : ℕ)^4535*100000000000000^3511 ≤ 32122191876121^3511*2000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      830229639 2000000000 32122191876121 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5421244863/10000000000 : ℝ)^4535 ≤ (45346913004493/100000000000000 : ℝ)^3511 := by
    have hnat : (5421244863 : ℕ)^4535*100000000000000^3511 ≤ 45346913004493^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5421244863 10000000000 45346913004493 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (394303523/1250000000 : ℝ)^4535 ≤ (11265447549267/50000000000000 : ℝ)^3511 := by
    have hnat : (394303523 : ℕ)^4535*50000000000000^3511 ≤ 11265447549267^3511*1250000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      394303523 1250000000 11265447549267 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(830229639/2000000000 : ℝ), (5421244863/10000000000 : ℝ), (394303523/1250000000 : ℝ)] ![(32122191876121/100000000000000 : ℝ), (45346913004493/100000000000000 : ℝ), (11265447549267/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(830229639/2000000000 : ℝ)|^4535 ≤ (32122191876121/100000000000000 : ℝ)^3511
        have hw : |(830229639/2000000000 : ℝ)|=(830229639/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5421244863/10000000000 : ℝ)|^4535 ≤ (45346913004493/100000000000000 : ℝ)^3511
        have hw : |(5421244863/10000000000 : ℝ)|=(5421244863/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(394303523/1250000000 : ℝ)|^4535 ≤ (11265447549267/50000000000000 : ℝ)^3511
        have hw : |(394303523/1250000000 : ℝ)|=(394303523/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1519_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (32787747/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    (2917/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (12697/50000 : ℝ)*pair X 0 0 := by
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
  have base32 : ((1 : ℝ)*X 0 1+(1 : ℝ)*X 1 1+(1 : ℝ)*X 2 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [(f.column 1).2]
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
  have hpowlo : (0 : ℝ) ^ (4533/1024 : ℝ) ≤ (0 : ℝ) := by
    have hpowers : (0 : ℝ)^4533 ≤ (0 : ℝ)^1024 := by
      have hnat : (0 : ℕ)^4533*1^1024 ≤ 0^1024*1^4533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        0 1 0 1 4533 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (0 : ℝ)) (X := (0 : ℝ)) (by norm_num) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (2/5 : ℝ) ^ (4533/1024 : ℝ) ≤ (432868483238213313/25000000000000000000 : ℝ) := by
    have hpowers : (2/5 : ℝ)^4533 ≤ (432868483238213313/25000000000000000000 : ℝ)^1024 := by
      have hnat : (2 : ℕ)^4533*25000000000000000000^1024 ≤ 432868483238213313^1024*5^4533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 5 432868483238213313 25000000000000000000 4533 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2/5 : ℝ)) (X := (432868483238213313/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (1 : ℝ) ≤ (1 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (1 : ℝ)^1024 ≤ (1 : ℝ)^4533 := by
      have hnat : (1 : ℕ)^1024*1^4533 ≤ 1^4533*1^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (25432868483238213313/25000000000000000000 : ℝ) ≤ (501942717029709/500000000000000 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (25432868483238213313/25000000000000000000 : ℝ)^1024 ≤ (501942717029709/500000000000000 : ℝ)^4533 := by
      have hnat : (25432868483238213313 : ℕ)^1024*500000000000000^4533 ≤ 501942717029709^4533*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25432868483238213313 25000000000000000000 501942717029709 500000000000000 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (501942717029709/500000000000000 : ℝ)) (X := (25432868483238213313/25000000000000000000 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (12932868483238213313/12500000000000000000 : ℝ) ≤ (251942717029709/250000000000000 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (12932868483238213313/12500000000000000000 : ℝ)^1024 ≤ (251942717029709/250000000000000 : ℝ)^4533 := by
      have hnat : (12932868483238213313 : ℕ)^1024*250000000000000^4533 ≤ 251942717029709^4533*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12932868483238213313 12500000000000000000 251942717029709 250000000000000 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (251942717029709/250000000000000 : ℝ)) (X := (12932868483238213313/12500000000000000000 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(0 : ℝ) ≤ ((1 : ℝ)+2*(1942717029709/200000000000000 : ℝ)*(0 : ℝ))^(4533/1024 : ℝ) := by
    rw [show (1 : ℝ)+2*(1942717029709/200000000000000 : ℝ)*(0 : ℝ)=(1 : ℝ) by norm_num, show 1+2*(0 : ℝ)=(1 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(432868483238213313/25000000000000000000 : ℝ)+(0 : ℝ) ≤ ((1 : ℝ)+(1942717029709/200000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ)))^(4533/1024 : ℝ) := by
    rw [show (1 : ℝ)+(1942717029709/200000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ))=(501942717029709/500000000000000 : ℝ) by norm_num, show 1+(432868483238213313/25000000000000000000 : ℝ)+(0 : ℝ)=(25432868483238213313/25000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(432868483238213313/25000000000000000000 : ℝ) ≤ ((1 : ℝ)+2*(1942717029709/200000000000000 : ℝ)*(2/5 : ℝ))^(4533/1024 : ℝ) := by
    rw [show (1 : ℝ)+2*(1942717029709/200000000000000 : ℝ)*(2/5 : ℝ)=(251942717029709/250000000000000 : ℝ) by norm_num, show 1+2*(432868483238213313/25000000000000000000 : ℝ)=(12932868483238213313/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1 : ℝ)*(X 1 0+X 2 0)+(1942717029709/200000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (1942717029709/200000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1 : ℝ)*(X 0 1+X 2 1)+(1942717029709/200000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (1942717029709/200000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1 : ℝ)*(X 0 2+X 1 2)+(1942717029709/200000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (1942717029709/200000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1678435081/10000000000 : ℝ)*X 0 0+(5907459073/10000000000 : ℝ)*X 0 1+(75910937/156250000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1369114611/2500000000 : ℝ)*X 1 0+(-2265980649/10000000000 : ℝ)*X 1 1+(971659971/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1369114641/2500000000 : ℝ)*X 2 0+(4858299913/10000000000 : ℝ)*X 2 1+(-2265980421/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4143261601/10000000000 : ℝ)*X 0 0+(3091348081/10000000000 : ℝ)*X 0 1+(5482145751/10000000000 : ℝ)*X 0 2+(4143261601/10000000000 : ℝ)*X 1 0+(3091348081/10000000000 : ℝ)*X 1 1+(5482145751/10000000000 : ℝ)*X 1 2+(4143261601/10000000000 : ℝ)*X 2 0+(3091348081/10000000000 : ℝ)*X 2 1+(5482145751/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s0_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-1681896009/10000000000 : ℝ)*X 0 0+(4885025211/10000000000 : ℝ)*X 0 1+(5879777601/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s0_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((648723249/1250000000 : ℝ)*X 1 0+(-1244503001/10000000000 : ℝ)*X 1 1+(2939888823/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s0_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((162180811/312500000 : ℝ)*X 2 0+(5879777791/10000000000 : ℝ)*X 2 1+(-622251417/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s0_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((830229639/2000000000 : ℝ)*X 0 0+(5421244863/10000000000 : ℝ)*X 0 1+(394303523/1250000000 : ℝ)*X 0 2+(830229639/2000000000 : ℝ)*X 1 0+(5421244863/10000000000 : ℝ)*X 1 1+(394303523/1250000000 : ℝ)*X 1 2+(830229639/2000000000 : ℝ)*X 2 0+(5421244863/10000000000 : ℝ)*X 2 1+(394303523/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s0_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (722678668814685599211/125000000000000000000000000 : ℝ) := by norm_num
    linear_combination (28808103/100000000000000 : ℝ)*(base1) + (1387819801/100000000000000 : ℝ)*(base19) + (281741051/20000000000000 : ℝ)*(base23) + (73193741/50000000000000 : ℝ)*(upper3) + (43521311/20000000000000 : ℝ)*(upper5) + (34285729194543/5000000000000 : ℝ)*(major0) + (34285729194543/5000000000000 : ℝ)*(major1) + (34285729194543/5000000000000 : ℝ)*(major2) + (953148791266589/100000000000000 : ℝ)*(sp0) + (476576342401287/50000000000000 : ℝ)*(sp1) + (953152663917121/100000000000000 : ℝ)*(sp2) + (418272695319001/100000000000000 : ℝ)*(sp3) + (5310163889/100000000000000 : ℝ)*(sp4) + (2178317923/100000000000000 : ℝ)*(sp7) + (209137451222513/50000000000000 : ℝ)*(f.failure) + (119144259077797/12500000000000 : ℝ)*(f.sum) + (1298404260013/500000000000000000000000000 : ℝ)*base66 + (403412528013/1000000000000000000000000000 : ℝ)*base68 + (577295653987/1000000000000000000000000000 : ℝ)*base69 + (619842764013/1000000000000000000000000000 : ℝ)*base72 + (1477716374013/500000000000000000000000000 : ℝ)*base74 + (4808888324987/1000000000000000000000000000 : ℝ)*base75 + (4851282152013/1000000000000000000000000000 : ℝ)*base78 + (940305425013/1000000000000000000000000000 : ℝ)*base80 + (74312643013/500000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base84 + (1/100000000000000 : ℝ)*base86 + (3051789/1000000000000000000000 : ℝ)*base90 + (3051789/1000000000000000000000 : ℝ)*base92 + (3051789/1000000000000000000000 : ℝ)*base94 + (1/100000000000000 : ℝ)*base95 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (7333029325104128301/1000000000000000000000000 : ℝ) := by norm_num
    linear_combination (409976407/25000000000000 : ℝ)*(base19) + (412503997/25000000000000 : ℝ)*(base23) + (25572261/50000000000000 : ℝ)*(base32) + (245925853/100000000000000 : ℝ)*(upper3) + (197159159/100000000000000 : ℝ)*(upper5) + (361605609911607/50000000000000 : ℝ)*(major0) + (361605609911607/50000000000000 : ℝ)*(major1) + (361605609911607/50000000000000 : ℝ)*(major2) + (212572153/5000000000000 : ℝ)*(sp1) + (571842707/12500000000000 : ℝ)*(sp2) + (1005274946013677/100000000000000 : ℝ)*(sp4) + (1005269054664989/100000000000000 : ℝ)*(sp5) + (1005268721256033/100000000000000 : ℝ)*(sp6) + (220573599026957/50000000000000 : ℝ)*(sp7) + (110286812299609/25000000000000 : ℝ)*(f.failure) + (1005274946013677/100000000000000 : ℝ)*(f.sum) + (5559267752637/5000000000000000000000000000 : ℝ)*base66 + (1172463357637/10000000000000000000000000000 : ℝ)*base68 + (63107472402363/10000000000000000000000000000 : ℝ)*base69 + (10529096647637/10000000000000000000000000000 : ℝ)*base72 + (5139246332637/5000000000000000000000000000 : ℝ)*base74 + (22952039232363/10000000000000000000000000000 : ℝ)*base75 + (22869326632363/10000000000000000000000000000 : ℝ)*base77 + (41781254802363/10000000000000000000000000000 : ℝ)*base79 + (20801595542363/5000000000000000000000000000 : ℝ)*base81 + (1909077/500000000000000000000 : ℝ)*base90 + (1909077/500000000000000000000 : ℝ)*base92 + (1909077/500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1519_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (32787747/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2917/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (12697/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1519_s0 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1519_s1_0 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-366055229/2000000000 : ℝ)*x 0 + (1391476077/2500000000 : ℝ)*x 1 + (5102232919/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (366055229/2000000000 : ℝ)^4535 ≤ (2230776432831/20000000000000 : ℝ)^3511 := by
    have hnat : (366055229 : ℕ)^4535*20000000000000^3511 ≤ 2230776432831^3511*2000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      366055229 2000000000 2230776432831 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1391476077/2500000000 : ℝ)^4535 ≤ (46915895627939/100000000000000 : ℝ)^3511 := by
    have hnat : (1391476077 : ℕ)^4535*100000000000000^3511 ≤ 46915895627939^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1391476077 2500000000 46915895627939 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5102232919/10000000000 : ℝ)^4535 ≤ (41930222186659/100000000000000 : ℝ)^3511 := by
    have hnat : (5102232919 : ℕ)^4535*100000000000000^3511 ≤ 41930222186659^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5102232919 10000000000 41930222186659 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-366055229/2000000000 : ℝ), (1391476077/2500000000 : ℝ), (5102232919/10000000000 : ℝ)] ![(2230776432831/20000000000000 : ℝ), (46915895627939/100000000000000 : ℝ), (41930222186659/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-366055229/2000000000 : ℝ)|^4535 ≤ (2230776432831/20000000000000 : ℝ)^3511
        have hw : |(-366055229/2000000000 : ℝ)|=(366055229/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1391476077/2500000000 : ℝ)|^4535 ≤ (46915895627939/100000000000000 : ℝ)^3511
        have hw : |(1391476077/2500000000 : ℝ)|=(1391476077/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5102232919/10000000000 : ℝ)|^4535 ≤ (41930222186659/100000000000000 : ℝ)^3511
        have hw : |(5102232919/10000000000 : ℝ)|=(5102232919/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s1_1 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1346338431/2500000000 : ℝ)*x 0 + (-259277209/1250000000 : ℝ)*x 1 + (39861193/78125000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1346338431/2500000000 : ℝ)^4535 ≤ (8991902129411/20000000000000 : ℝ)^3511 := by
    have hnat : (1346338431 : ℕ)^4535*20000000000000^3511 ≤ 8991902129411^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1346338431 2500000000 8991902129411 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (259277209/1250000000 : ℝ)^4535 ≤ (2622053885231/20000000000000 : ℝ)^3511 := by
    have hnat : (259277209 : ℕ)^4535*20000000000000^3511 ≤ 2622053885231^3511*1250000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      259277209 1250000000 2622053885231 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (39861193/78125000 : ℝ)^4535 ≤ (41930219904469/100000000000000 : ℝ)^3511 := by
    have hnat : (39861193 : ℕ)^4535*100000000000000^3511 ≤ 41930219904469^3511*78125000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      39861193 78125000 41930219904469 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1346338431/2500000000 : ℝ), (-259277209/1250000000 : ℝ), (39861193/78125000 : ℝ)] ![(8991902129411/20000000000000 : ℝ), (2622053885231/20000000000000 : ℝ), (41930219904469/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1346338431/2500000000 : ℝ)|^4535 ≤ (8991902129411/20000000000000 : ℝ)^3511
        have hw : |(1346338431/2500000000 : ℝ)|=(1346338431/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-259277209/1250000000 : ℝ)|^4535 ≤ (2622053885231/20000000000000 : ℝ)^3511
        have hw : |(-259277209/1250000000 : ℝ)|=(259277209/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(39861193/78125000 : ℝ)|^4535 ≤ (41930219904469/100000000000000 : ℝ)^3511
        have hw : |(39861193/78125000 : ℝ)|=(39861193/78125000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s1_2 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1346338393/2500000000 : ℝ)*x 0 + (318889557/625000000 : ℝ)*x 1 + (-2074217603/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1346338393/2500000000 : ℝ)^4535 ≤ (8991901801597/20000000000000 : ℝ)^3511 := by
    have hnat : (1346338393 : ℕ)^4535*20000000000000^3511 ≤ 8991901801597^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1346338393 2500000000 8991901801597 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (318889557/625000000 : ℝ)^4535 ≤ (8386044422471/20000000000000 : ℝ)^3511 := by
    have hnat : (318889557 : ℕ)^4535*20000000000000^3511 ≤ 8386044422471^3511*625000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      318889557 625000000 8386044422471 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2074217603/10000000000 : ℝ)^4535 ≤ (6555134431419/50000000000000 : ℝ)^3511 := by
    have hnat : (2074217603 : ℕ)^4535*50000000000000^3511 ≤ 6555134431419^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2074217603 10000000000 6555134431419 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1346338393/2500000000 : ℝ), (318889557/625000000 : ℝ), (-2074217603/10000000000 : ℝ)] ![(8991901801597/20000000000000 : ℝ), (8386044422471/20000000000000 : ℝ), (6555134431419/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1346338393/2500000000 : ℝ)|^4535 ≤ (8991901801597/20000000000000 : ℝ)^3511
        have hw : |(1346338393/2500000000 : ℝ)|=(1346338393/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(318889557/625000000 : ℝ)|^4535 ≤ (8386044422471/20000000000000 : ℝ)^3511
        have hw : |(318889557/625000000 : ℝ)|=(318889557/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2074217603/10000000000 : ℝ)|^4535 ≤ (6555134431419/50000000000000 : ℝ)^3511
        have hw : |(-2074217603/10000000000 : ℝ)|=(2074217603/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s1_3 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (132720523/312500000 : ℝ)*x 0 + (3746343627/10000000000 : ℝ)*x 1 + (2401473143/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (132720523/312500000 : ℝ)^4535 ≤ (33084011364733/100000000000000 : ℝ)^3511 := by
    have hnat : (132720523 : ℕ)^4535*100000000000000^3511 ≤ 33084011364733^3511*312500000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      132720523 312500000 33084011364733 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3746343627/10000000000 : ℝ)^4535 ≤ (5627016887081/20000000000000 : ℝ)^3511 := by
    have hnat : (3746343627 : ℕ)^4535*20000000000000^3511 ≤ 5627016887081^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3746343627 10000000000 5627016887081 20000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2401473143/5000000000 : ℝ)^4535 ≤ (38780904188921/100000000000000 : ℝ)^3511 := by
    have hnat : (2401473143 : ℕ)^4535*100000000000000^3511 ≤ 38780904188921^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2401473143 5000000000 38780904188921 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(132720523/312500000 : ℝ), (3746343627/10000000000 : ℝ), (2401473143/5000000000 : ℝ)] ![(33084011364733/100000000000000 : ℝ), (5627016887081/20000000000000 : ℝ), (38780904188921/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(132720523/312500000 : ℝ)|^4535 ≤ (33084011364733/100000000000000 : ℝ)^3511
        have hw : |(132720523/312500000 : ℝ)|=(132720523/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3746343627/10000000000 : ℝ)|^4535 ≤ (5627016887081/20000000000000 : ℝ)^3511
        have hw : |(3746343627/10000000000 : ℝ)|=(3746343627/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2401473143/5000000000 : ℝ)|^4535 ≤ (38780904188921/100000000000000 : ℝ)^3511
        have hw : |(2401473143/5000000000 : ℝ)|=(2401473143/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s1_4 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-366112999/2000000000 : ℝ)*x 0 + (5107367737/10000000000 : ℝ)*x 1 + (556068783/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (366112999/2000000000 : ℝ)^4535 ≤ (11156155890851/100000000000000 : ℝ)^3511 := by
    have hnat : (366112999 : ℕ)^4535*100000000000000^3511 ≤ 11156155890851^3511*2000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      366112999 2000000000 11156155890851 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5107367737/10000000000 : ℝ)^4535 ≤ (2624045965121/6250000000000 : ℝ)^3511 := by
    have hnat : (5107367737 : ℕ)^4535*6250000000000^3511 ≤ 2624045965121^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5107367737 10000000000 2624045965121 6250000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (556068783/1000000000 : ℝ)^4535 ≤ (5857388581453/12500000000000 : ℝ)^3511 := by
    have hnat : (556068783 : ℕ)^4535*12500000000000^3511 ≤ 5857388581453^3511*1000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      556068783 1000000000 5857388581453 12500000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-366112999/2000000000 : ℝ), (5107367737/10000000000 : ℝ), (556068783/1000000000 : ℝ)] ![(11156155890851/100000000000000 : ℝ), (2624045965121/6250000000000 : ℝ), (5857388581453/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-366112999/2000000000 : ℝ)|^4535 ≤ (11156155890851/100000000000000 : ℝ)^3511
        have hw : |(-366112999/2000000000 : ℝ)|=(366112999/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5107367737/10000000000 : ℝ)|^4535 ≤ (2624045965121/6250000000000 : ℝ)^3511
        have hw : |(5107367737/10000000000 : ℝ)|=(5107367737/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(556068783/1000000000 : ℝ)|^4535 ≤ (5857388581453/12500000000000 : ℝ)^3511
        have hw : |(556068783/1000000000 : ℝ)|=(556068783/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s1_5 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5263123447/10000000000 : ℝ)*x 0 + (-1615762531/10000000000 : ℝ)*x 1 + (2780343981/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5263123447/10000000000 : ℝ)^4535 ≤ (43645844597437/100000000000000 : ℝ)^3511 := by
    have hnat : (5263123447 : ℕ)^4535*100000000000000^3511 ≤ 43645844597437^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5263123447 10000000000 43645844597437 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1615762531/10000000000 : ℝ)^4535 ≤ (2373761324909/25000000000000 : ℝ)^3511 := by
    have hnat : (1615762531 : ℕ)^4535*25000000000000^3511 ≤ 2373761324909^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1615762531 10000000000 2373761324909 25000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2780343981/5000000000 : ℝ)^4535 ≤ (4685911008839/10000000000000 : ℝ)^3511 := by
    have hnat : (2780343981 : ℕ)^4535*10000000000000^3511 ≤ 4685911008839^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2780343981 5000000000 4685911008839 10000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5263123447/10000000000 : ℝ), (-1615762531/10000000000 : ℝ), (2780343981/5000000000 : ℝ)] ![(43645844597437/100000000000000 : ℝ), (2373761324909/25000000000000 : ℝ), (4685911008839/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5263123447/10000000000 : ℝ)|^4535 ≤ (43645844597437/100000000000000 : ℝ)^3511
        have hw : |(5263123447/10000000000 : ℝ)|=(5263123447/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1615762531/10000000000 : ℝ)|^4535 ≤ (2373761324909/25000000000000 : ℝ)^3511
        have hw : |(-1615762531/10000000000 : ℝ)|=(1615762531/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2780343981/5000000000 : ℝ)|^4535 ≤ (4685911008839/10000000000000 : ℝ)^3511
        have hw : |(2780343981/5000000000 : ℝ)|=(2780343981/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s1_6 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5263123183/10000000000 : ℝ)*x 0 + (695086013/1250000000 : ℝ)*x 1 + (-1615762699/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5263123183/10000000000 : ℝ)^4535 ≤ (4364584176963/10000000000000 : ℝ)^3511 := by
    have hnat : (5263123183 : ℕ)^4535*10000000000000^3511 ≤ 4364584176963^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5263123183 10000000000 4364584176963 10000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (695086013/1250000000 : ℝ)^4535 ≤ (46859111634001/100000000000000 : ℝ)^3511 := by
    have hnat : (695086013 : ℕ)^4535*100000000000000^3511 ≤ 46859111634001^3511*1250000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      695086013 1250000000 46859111634001 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1615762699/10000000000 : ℝ)^4535 ≤ (9495046574827/100000000000000 : ℝ)^3511 := by
    have hnat : (1615762699 : ℕ)^4535*100000000000000^3511 ≤ 9495046574827^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1615762699 10000000000 9495046574827 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5263123183/10000000000 : ℝ), (695086013/1250000000 : ℝ), (-1615762699/10000000000 : ℝ)] ![(4364584176963/10000000000000 : ℝ), (46859111634001/100000000000000 : ℝ), (9495046574827/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5263123183/10000000000 : ℝ)|^4535 ≤ (4364584176963/10000000000000 : ℝ)^3511
        have hw : |(5263123183/10000000000 : ℝ)|=(5263123183/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(695086013/1250000000 : ℝ)|^4535 ≤ (46859111634001/100000000000000 : ℝ)^3511
        have hw : |(695086013/1250000000 : ℝ)|=(695086013/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1615762699/10000000000 : ℝ)|^4535 ≤ (9495046574827/100000000000000 : ℝ)^3511
        have hw : |(-1615762699/10000000000 : ℝ)|=(1615762699/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s1_7 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2123857971/5000000000 : ℝ)*x 0 + (598905677/1250000000 : ℝ)*x 1 + (1879115039/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2123857971/5000000000 : ℝ)^4535 ≤ (33090644327229/100000000000000 : ℝ)^3511 := by
    have hnat : (2123857971 : ℕ)^4535*100000000000000^3511 ≤ 33090644327229^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2123857971 5000000000 33090644327229 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (598905677/1250000000 : ℝ)^4535 ≤ (38658915261693/100000000000000 : ℝ)^3511 := by
    have hnat : (598905677 : ℕ)^4535*100000000000000^3511 ≤ 38658915261693^3511*1250000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      598905677 1250000000 38658915261693 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1879115039/5000000000 : ℝ)^4535 ≤ (28250440391589/100000000000000 : ℝ)^3511 := by
    have hnat : (1879115039 : ℕ)^4535*100000000000000^3511 ≤ 28250440391589^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1879115039 5000000000 28250440391589 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2123857971/5000000000 : ℝ), (598905677/1250000000 : ℝ), (1879115039/5000000000 : ℝ)] ![(33090644327229/100000000000000 : ℝ), (38658915261693/100000000000000 : ℝ), (28250440391589/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2123857971/5000000000 : ℝ)|^4535 ≤ (33090644327229/100000000000000 : ℝ)^3511
        have hw : |(2123857971/5000000000 : ℝ)|=(2123857971/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(598905677/1250000000 : ℝ)|^4535 ≤ (38658915261693/100000000000000 : ℝ)^3511
        have hw : |(598905677/1250000000 : ℝ)|=(598905677/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1879115039/5000000000 : ℝ)|^4535 ≤ (28250440391589/100000000000000 : ℝ)^3511
        have hw : |(1879115039/5000000000 : ℝ)|=(1879115039/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1519_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (32787747/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (12697/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2917/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (8449/100000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (9129/50000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (12697/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (2917/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (12697/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (2917/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (12697/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (2917/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (12697/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (2917/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (12697/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (2917/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (12697/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (2917/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (2917/100000 : ℝ) ^ (4533/1024 : ℝ) ≤ (16019366773017/100000000000000000000 : ℝ) := by
    have hpowers : (2917/100000 : ℝ)^4533 ≤ (16019366773017/100000000000000000000 : ℝ)^1024 := by
      have hnat : (2917 : ℕ)^4533*100000000000000000000^1024 ≤ 16019366773017^1024*100000^4533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2917 100000 16019366773017 100000000000000000000 4533 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2917/100000 : ℝ)) (X := (16019366773017/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (12697/50000 : ℝ) ^ (4533/1024 : ℝ) ≤ (28960017963915547/12500000000000000000 : ℝ) := by
    have hpowers : (12697/50000 : ℝ)^4533 ≤ (28960017963915547/12500000000000000000 : ℝ)^1024 := by
      have hnat : (12697 : ℕ)^4533*12500000000000000000^1024 ≤ 28960017963915547^1024*50000^4533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12697 50000 28960017963915547 12500000000000000000 4533 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (12697/50000 : ℝ)) (X := (28960017963915547/12500000000000000000 : ℝ)) (by norm_num) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (50000016019366773017/50000000000000000000 : ℝ) ≤ (500000036187579/500000000000000 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (50000016019366773017/50000000000000000000 : ℝ)^1024 ≤ (500000036187579/500000000000000 : ℝ)^4533 := by
      have hnat : (50000016019366773017 : ℕ)^1024*500000000000000^4533 ≤ 500000036187579^4533*50000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50000016019366773017 50000000000000000000 500000036187579 500000000000000 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (500000036187579/500000000000000 : ℝ)) (X := (50000016019366773017/50000000000000000000 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (100231696163078097393/100000000000000000000 : ℝ) ≤ (2001045860995153/2000000000000000 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (100231696163078097393/100000000000000000000 : ℝ)^1024 ≤ (2001045860995153/2000000000000000 : ℝ)^4533 := by
      have hnat : (100231696163078097393 : ℕ)^1024*2000000000000000^4533 ≤ 2001045860995153^4533*100000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100231696163078097393 100000000000000000000 2001045860995153 2000000000000000 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2001045860995153/2000000000000000 : ℝ)) (X := (100231696163078097393/100000000000000000000 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (6278960017963915547/6250000000000000000 : ℝ) ≤ (200209157723999/200000000000000 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (6278960017963915547/6250000000000000000 : ℝ)^1024 ≤ (200209157723999/200000000000000 : ℝ)^4533 := by
      have hnat : (6278960017963915547 : ℕ)^1024*200000000000000^4533 ≤ 200209157723999^4533*6250000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        6278960017963915547 6250000000000000000 200209157723999 200000000000000 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (200209157723999/200000000000000 : ℝ)) (X := (6278960017963915547/6250000000000000000 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(16019366773017/100000000000000000000 : ℝ) ≤ ((22473951272490236837/22477000000000000000 : ℝ)+2*(1045716244837/449540000000000 : ℝ)*(2917/100000 : ℝ))^(4533/1024 : ℝ) := by
    rw [show (22473951272490236837/22477000000000000000 : ℝ)+2*(1045716244837/449540000000000 : ℝ)*(2917/100000 : ℝ)=(500000036187579/500000000000000 : ℝ) by norm_num, show 1+2*(16019366773017/100000000000000000000 : ℝ)=(50000016019366773017/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(28960017963915547/12500000000000000000 : ℝ)+(16019366773017/100000000000000000000 : ℝ) ≤ ((22473951272490236837/22477000000000000000 : ℝ)+(1045716244837/449540000000000 : ℝ)*((12697/50000 : ℝ)+(2917/100000 : ℝ)))^(4533/1024 : ℝ) := by
    rw [show (22473951272490236837/22477000000000000000 : ℝ)+(1045716244837/449540000000000 : ℝ)*((12697/50000 : ℝ)+(2917/100000 : ℝ))=(2001045860995153/2000000000000000 : ℝ) by norm_num, show 1+(28960017963915547/12500000000000000000 : ℝ)+(16019366773017/100000000000000000000 : ℝ)=(100231696163078097393/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(28960017963915547/12500000000000000000 : ℝ) ≤ ((22473951272490236837/22477000000000000000 : ℝ)+2*(1045716244837/449540000000000 : ℝ)*(12697/50000 : ℝ))^(4533/1024 : ℝ) := by
    rw [show (22473951272490236837/22477000000000000000 : ℝ)+2*(1045716244837/449540000000000 : ℝ)*(12697/50000 : ℝ)=(200209157723999/200000000000000 : ℝ) by norm_num, show 1+2*(28960017963915547/12500000000000000000 : ℝ)=(6278960017963915547/6250000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (22473951272490236837/22477000000000000000 : ℝ)*(X 1 0+X 2 0)+(1045716244837/449540000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (2917/100000 : ℝ)) (hi := (12697/50000 : ℝ)) (c := (22473951272490236837/22477000000000000000 : ℝ)) (alpha := (1045716244837/449540000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (22473951272490236837/22477000000000000000 : ℝ)*(X 0 1+X 2 1)+(1045716244837/449540000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (2917/100000 : ℝ)) (hi := (12697/50000 : ℝ)) (c := (22473951272490236837/22477000000000000000 : ℝ)) (alpha := (1045716244837/449540000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (22473951272490236837/22477000000000000000 : ℝ)*(X 0 2+X 1 2)+(1045716244837/449540000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (2917/100000 : ℝ)) (hi := (12697/50000 : ℝ)) (c := (22473951272490236837/22477000000000000000 : ℝ)) (alpha := (1045716244837/449540000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-366055229/2000000000 : ℝ)*X 0 0+(1391476077/2500000000 : ℝ)*X 0 1+(5102232919/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((1346338431/2500000000 : ℝ)*X 1 0+(-259277209/1250000000 : ℝ)*X 1 1+(39861193/78125000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((1346338393/2500000000 : ℝ)*X 2 0+(318889557/625000000 : ℝ)*X 2 1+(-2074217603/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((132720523/312500000 : ℝ)*X 0 0+(3746343627/10000000000 : ℝ)*X 0 1+(2401473143/5000000000 : ℝ)*X 0 2+(132720523/312500000 : ℝ)*X 1 0+(3746343627/10000000000 : ℝ)*X 1 1+(2401473143/5000000000 : ℝ)*X 1 2+(132720523/312500000 : ℝ)*X 2 0+(3746343627/10000000000 : ℝ)*X 2 1+(2401473143/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s1_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-366112999/2000000000 : ℝ)*X 0 0+(5107367737/10000000000 : ℝ)*X 0 1+(556068783/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s1_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((5263123447/10000000000 : ℝ)*X 1 0+(-1615762531/10000000000 : ℝ)*X 1 1+(2780343981/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s1_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((5263123183/10000000000 : ℝ)*X 2 0+(695086013/1250000000 : ℝ)*X 2 1+(-1615762699/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s1_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((2123857971/5000000000 : ℝ)*X 0 0+(598905677/1250000000 : ℝ)*X 0 1+(1879115039/5000000000 : ℝ)*X 0 2+(2123857971/5000000000 : ℝ)*X 1 0+(598905677/1250000000 : ℝ)*X 1 1+(1879115039/5000000000 : ℝ)*X 1 2+(2123857971/5000000000 : ℝ)*X 2 0+(598905677/1250000000 : ℝ)*X 2 1+(1879115039/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s1_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (456892903026884561867563971/80275000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1276637909/100000000000000 : ℝ)*(base19) + (1135421823/100000000000000 : ℝ)*(base23) + (111600161/100000000000000 : ℝ)*(upper3) + (43267727/100000000000000 : ℝ)*(upper4) + (74435433/100000000000000 : ℝ)*(upper5) + (775789772300973/50000000000000 : ℝ)*(major0) + (775789772300973/50000000000000 : ℝ)*(major1) + (775789772300973/50000000000000 : ℝ)*(major2) + (1078355030055177/50000000000000 : ℝ)*(sp0) + (539179744089769/25000000000000 : ℝ)*(sp1) + (2156719117575161/100000000000000 : ℝ)*(sp2) + (118304243502183/12500000000000 : ℝ)*(sp3) + (1019288663/10000000000000 : ℝ)*(sp4) + (2349234779/50000000000000 : ℝ)*(sp7) + (473219323243511/50000000000000 : ℝ)*(f.failure) + (269590031624623/12500000000000 : ℝ)*(f.sum) + (6160800520559/11238500000000000000000000000 : ℝ)*base66 + (6049492149593292401/1123850000000000000000000000000000 : ℝ)*base67 + (6321743625307692401/1123850000000000000000000000000000 : ℝ)*base69 + (3860078563275807599/1123850000000000000000000000000000 : ℝ)*base72 + (73661229861717/11238500000000000000000000000 : ℝ)*base73 + (2053372322372607599/1123850000000000000000000000000000 : ℝ)*base76 + (3588769940202392401/1123850000000000000000000000000000 : ℝ)*base77 + (606419696456792401/1123850000000000000000000000000000 : ℝ)*base79 + (108307149228637/22477000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base85 + (1940283/1000000000000000000000 : ℝ)*base90 + (1940283/1000000000000000000000 : ℝ)*base92 + (1940283/1000000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (2782733987051007217089122811/280962500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1906697437/100000000000000 : ℝ)*(base19) + (49066433/2500000000000 : ℝ)*(base23) + (64748037/25000000000000 : ℝ)*(upper3) + (75701941/100000000000000 : ℝ)*(lower4) + (34646779/20000000000000 : ℝ)*(upper5) + (793496233406801/50000000000000 : ℝ)*(major0) + (793496233406801/50000000000000 : ℝ)*(major1) + (793496233406801/50000000000000 : ℝ)*(major2) + (13448832783/100000000000000 : ℝ)*(sp1) + (2885907181/20000000000000 : ℝ)*(sp2) + (551486160551559/25000000000000 : ℝ)*(sp4) + (137870580417251/6250000000000 : ℝ)*(sp5) + (220592825001301/10000000000000 : ℝ)*(sp6) + (38721598451119/4000000000000 : ℝ)*(sp7) + (38721598451119/4000000000000 : ℝ)*(f.failure) + (551486160551559/25000000000000 : ℝ)*(f.sum) + (5358782269091/5619250000000000000000000000 : ℝ)*base65 + (6204454807209821563/1123850000000000000000000000000000 : ℝ)*base68 + (8710662107652121563/1123850000000000000000000000000000 : ℝ)*base70 + (6372513045803521563/1123850000000000000000000000000000 : ℝ)*base72 + (21325043131891/11238500000000000000000000000 : ℝ)*base74 + (2349611255896521563/1123850000000000000000000000000000 : ℝ)*base76 + (1193961095240621563/1123850000000000000000000000000000 : ℝ)*base78 + (895658096328378437/1123850000000000000000000000000000 : ℝ)*base79 + (67596576195691/22477000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base88 + (38893/80000000000000000000 : ℝ)*base89 + (38893/80000000000000000000 : ℝ)*base91 + (38893/80000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1519_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (32787747/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (12697/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2917/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (8449/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (9129/50000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1519_s1 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1519_s2_0 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-1854000881/10000000000 : ℝ)*x 0 + (1363929101/2500000000 : ℝ)*x 1 + (1299260489/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1854000881/10000000000 : ℝ)^4535 ≤ (11340982664147/100000000000000 : ℝ)^3511 := by
    have hnat : (1854000881 : ℕ)^4535*100000000000000^3511 ≤ 11340982664147^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1854000881 10000000000 11340982664147 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1363929101/2500000000 : ℝ)^4535 ≤ (22859848723107/50000000000000 : ℝ)^3511 := by
    have hnat : (1363929101 : ℕ)^4535*50000000000000^3511 ≤ 22859848723107^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1363929101 2500000000 22859848723107 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1299260489/2500000000 : ℝ)^4535 ≤ (21469659933479/50000000000000 : ℝ)^3511 := by
    have hnat : (1299260489 : ℕ)^4535*50000000000000^3511 ≤ 21469659933479^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1299260489 2500000000 21469659933479 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1854000881/10000000000 : ℝ), (1363929101/2500000000 : ℝ), (1299260489/2500000000 : ℝ)] ![(11340982664147/100000000000000 : ℝ), (22859848723107/50000000000000 : ℝ), (21469659933479/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1854000881/10000000000 : ℝ)|^4535 ≤ (11340982664147/100000000000000 : ℝ)^3511
        have hw : |(-1854000881/10000000000 : ℝ)|=(1854000881/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1363929101/2500000000 : ℝ)|^4535 ≤ (22859848723107/50000000000000 : ℝ)^3511
        have hw : |(1363929101/2500000000 : ℝ)|=(1363929101/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1299260489/2500000000 : ℝ)|^4535 ≤ (21469659933479/50000000000000 : ℝ)^3511
        have hw : |(1299260489/2500000000 : ℝ)|=(1299260489/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s2_1 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5357295311/10000000000 : ℝ)*x 0 + (-1987107093/10000000000 : ℝ)*x 1 + (259852127/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5357295311/10000000000 : ℝ)^4535 ≤ (44657177053681/100000000000000 : ℝ)^3511 := by
    have hnat : (5357295311 : ℕ)^4535*100000000000000^3511 ≤ 44657177053681^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5357295311 10000000000 44657177053681 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1987107093/10000000000 : ℝ)^4535 ≤ (12403496831231/100000000000000 : ℝ)^3511 := by
    have hnat : (1987107093 : ℕ)^4535*100000000000000^3511 ≤ 12403496831231^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1987107093 10000000000 12403496831231 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (259852127/500000000 : ℝ)^4535 ≤ (214696630497/500000000000 : ℝ)^3511 := by
    have hnat : (259852127 : ℕ)^4535*500000000000^3511 ≤ 214696630497^3511*500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      259852127 500000000 214696630497 500000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5357295311/10000000000 : ℝ), (-1987107093/10000000000 : ℝ), (259852127/500000000 : ℝ)] ![(44657177053681/100000000000000 : ℝ), (12403496831231/100000000000000 : ℝ), (214696630497/500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5357295311/10000000000 : ℝ)|^4535 ≤ (44657177053681/100000000000000 : ℝ)^3511
        have hw : |(5357295311/10000000000 : ℝ)|=(5357295311/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1987107093/10000000000 : ℝ)|^4535 ≤ (12403496831231/100000000000000 : ℝ)^3511
        have hw : |(-1987107093/10000000000 : ℝ)|=(1987107093/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(259852127/500000000 : ℝ)|^4535 ≤ (214696630497/500000000000 : ℝ)^3511
        have hw : |(259852127/500000000 : ℝ)|=(259852127/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s2_2 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5357296121/10000000000 : ℝ)*x 0 + (2598521017/5000000000 : ℝ)*x 1 + (-993553341/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5357296121/10000000000 : ℝ)^4535 ≤ (446571857749/1000000000000 : ℝ)^3511 := by
    have hnat : (5357296121 : ℕ)^4535*1000000000000^3511 ≤ 446571857749^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5357296121 10000000000 446571857749 1000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2598521017/5000000000 : ℝ)^4535 ≤ (42939320699373/100000000000000 : ℝ)^3511 := by
    have hnat : (2598521017 : ℕ)^4535*100000000000000^3511 ≤ 42939320699373^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2598521017 5000000000 42939320699373 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (993553341/5000000000 : ℝ)^4535 ≤ (12403493517547/100000000000000 : ℝ)^3511 := by
    have hnat : (993553341 : ℕ)^4535*100000000000000^3511 ≤ 12403493517547^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      993553341 5000000000 12403493517547 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5357296121/10000000000 : ℝ), (2598521017/5000000000 : ℝ), (-993553341/5000000000 : ℝ)] ![(446571857749/1000000000000 : ℝ), (42939320699373/100000000000000 : ℝ), (12403493517547/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5357296121/10000000000 : ℝ)|^4535 ≤ (446571857749/1000000000000 : ℝ)^3511
        have hw : |(5357296121/10000000000 : ℝ)|=(5357296121/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2598521017/5000000000 : ℝ)|^4535 ≤ (42939320699373/100000000000000 : ℝ)^3511
        have hw : |(2598521017/5000000000 : ℝ)|=(2598521017/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-993553341/5000000000 : ℝ)|^4535 ≤ (12403493517547/100000000000000 : ℝ)^3511
        have hw : |(-993553341/5000000000 : ℝ)|=(993553341/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s2_3 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (533013713/1250000000 : ℝ)*x 0 + (3977968867/10000000000 : ℝ)*x 1 + (2283715413/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (533013713/1250000000 : ℝ)^4535 ≤ (8313923909677/25000000000000 : ℝ)^3511 := by
    have hnat : (533013713 : ℕ)^4535*25000000000000^3511 ≤ 8313923909677^3511*1250000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      533013713 1250000000 8313923909677 25000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3977968867/10000000000 : ℝ)^4535 ≤ (30401898167499/100000000000000 : ℝ)^3511 := by
    have hnat : (3977968867 : ℕ)^4535*100000000000000^3511 ≤ 30401898167499^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3977968867 10000000000 30401898167499 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2283715413/5000000000 : ℝ)^4535 ≤ (3634240617809/10000000000000 : ℝ)^3511 := by
    have hnat : (2283715413 : ℕ)^4535*10000000000000^3511 ≤ 3634240617809^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2283715413 5000000000 3634240617809 10000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(533013713/1250000000 : ℝ), (3977968867/10000000000 : ℝ), (2283715413/5000000000 : ℝ)] ![(8313923909677/25000000000000 : ℝ), (30401898167499/100000000000000 : ℝ), (3634240617809/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(533013713/1250000000 : ℝ)|^4535 ≤ (8313923909677/25000000000000 : ℝ)^3511
        have hw : |(533013713/1250000000 : ℝ)|=(533013713/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3977968867/10000000000 : ℝ)|^4535 ≤ (30401898167499/100000000000000 : ℝ)^3511
        have hw : |(3977968867/10000000000 : ℝ)|=(3977968867/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2283715413/5000000000 : ℝ)|^4535 ≤ (3634240617809/10000000000000 : ℝ)^3511
        have hw : |(2283715413/5000000000 : ℝ)|=(2283715413/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s2_4 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-927025517/5000000000 : ℝ)*x 0 + (1039729663/2000000000 : ℝ)*x 1 + (1363523973/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (927025517/5000000000 : ℝ)^4535 ≤ (5670689464631/50000000000000 : ℝ)^3511 := by
    have hnat : (927025517 : ℕ)^4535*50000000000000^3511 ≤ 5670689464631^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      927025517 5000000000 5670689464631 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1039729663/2000000000 : ℝ)^4535 ≤ (21478231843209/50000000000000 : ℝ)^3511 := by
    have hnat : (1039729663 : ℕ)^4535*50000000000000^3511 ≤ 21478231843209^3511*2000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1039729663 2000000000 21478231843209 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1363523973/2500000000 : ℝ)^4535 ≤ (22851078685309/50000000000000 : ℝ)^3511 := by
    have hnat : (1363523973 : ℕ)^4535*50000000000000^3511 ≤ 22851078685309^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1363523973 2500000000 22851078685309 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-927025517/5000000000 : ℝ), (1039729663/2000000000 : ℝ), (1363523973/2500000000 : ℝ)] ![(5670689464631/50000000000000 : ℝ), (21478231843209/50000000000000 : ℝ), (22851078685309/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-927025517/5000000000 : ℝ)|^4535 ≤ (5670689464631/50000000000000 : ℝ)^3511
        have hw : |(-927025517/5000000000 : ℝ)|=(927025517/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1039729663/2000000000 : ℝ)|^4535 ≤ (21478231843209/50000000000000 : ℝ)^3511
        have hw : |(1039729663/2000000000 : ℝ)|=(1039729663/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1363523973/2500000000 : ℝ)|^4535 ≤ (22851078685309/50000000000000 : ℝ)^3511
        have hw : |(1363523973/2500000000 : ℝ)|=(1363523973/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s2_5 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (264465199/500000000 : ℝ)*x 0 + (-1730053883/10000000000 : ℝ)*x 1 + (340880973/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (264465199/500000000 : ℝ)^4535 ≤ (21963238832289/50000000000000 : ℝ)^3511 := by
    have hnat : (264465199 : ℕ)^4535*50000000000000^3511 ≤ 21963238832289^3511*500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      264465199 500000000 21963238832289 50000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1730053883/10000000000 : ℝ)^4535 ≤ (10371368465953/100000000000000 : ℝ)^3511 := by
    have hnat : (1730053883 : ℕ)^4535*100000000000000^3511 ≤ 10371368465953^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1730053883 10000000000 10371368465953 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (340880973/625000000 : ℝ)^4535 ≤ (45702153863863/100000000000000 : ℝ)^3511 := by
    have hnat : (340880973 : ℕ)^4535*100000000000000^3511 ≤ 45702153863863^3511*625000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      340880973 625000000 45702153863863 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(264465199/500000000 : ℝ), (-1730053883/10000000000 : ℝ), (340880973/625000000 : ℝ)] ![(21963238832289/50000000000000 : ℝ), (10371368465953/100000000000000 : ℝ), (45702153863863/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(264465199/500000000 : ℝ)|^4535 ≤ (21963238832289/50000000000000 : ℝ)^3511
        have hw : |(264465199/500000000 : ℝ)|=(264465199/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1730053883/10000000000 : ℝ)|^4535 ≤ (10371368465953/100000000000000 : ℝ)^3511
        have hw : |(-1730053883/10000000000 : ℝ)|=(1730053883/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(340880973/625000000 : ℝ)|^4535 ≤ (45702153863863/100000000000000 : ℝ)^3511
        have hw : |(340880973/625000000 : ℝ)|=(340880973/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s2_6 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2644652179/5000000000 : ℝ)*x 0 + (5454095547/10000000000 : ℝ)*x 1 + (-432513347/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2644652179/5000000000 : ℝ)^4535 ≤ (43926481719347/100000000000000 : ℝ)^3511 := by
    have hnat : (2644652179 : ℕ)^4535*100000000000000^3511 ≤ 43926481719347^3511*5000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2644652179 5000000000 43926481719347 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5454095547/10000000000 : ℝ)^4535 ≤ (45702153636573/100000000000000 : ℝ)^3511 := by
    have hnat : (5454095547 : ℕ)^4535*100000000000000^3511 ≤ 45702153636573^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5454095547 10000000000 45702153636573 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (432513347/2500000000 : ℝ)^4535 ≤ (1296420579131/12500000000000 : ℝ)^3511 := by
    have hnat : (432513347 : ℕ)^4535*12500000000000^3511 ≤ 1296420579131^3511*2500000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      432513347 2500000000 1296420579131 12500000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2644652179/5000000000 : ℝ), (5454095547/10000000000 : ℝ), (-432513347/2500000000 : ℝ)] ![(43926481719347/100000000000000 : ℝ), (45702153636573/100000000000000 : ℝ), (1296420579131/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2644652179/5000000000 : ℝ)|^4535 ≤ (43926481719347/100000000000000 : ℝ)^3511
        have hw : |(2644652179/5000000000 : ℝ)|=(2644652179/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5454095547/10000000000 : ℝ)|^4535 ≤ (45702153636573/100000000000000 : ℝ)^3511
        have hw : |(5454095547/10000000000 : ℝ)|=(5454095547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-432513347/2500000000 : ℝ)|^4535 ≤ (1296420579131/12500000000000 : ℝ)^3511
        have hw : |(-432513347/2500000000 : ℝ)|=(432513347/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1519_s2_7 (p : ℝ) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (533028067/1250000000 : ℝ)*x 0 + (4563769029/10000000000 : ℝ)*x 1 + (3981663123/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (533028067/1250000000 : ℝ)^4535 ≤ (33256852413361/100000000000000 : ℝ)^3511 := by
    have hnat : (533028067 : ℕ)^4535*100000000000000^3511 ≤ 33256852413361^3511*1250000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      533028067 1250000000 33256852413361 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4563769029/10000000000 : ℝ)^4535 ≤ (36304776401609/100000000000000 : ℝ)^3511 := by
    have hnat : (4563769029 : ℕ)^4535*100000000000000^3511 ≤ 36304776401609^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4563769029 10000000000 36304776401609 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3981663123/10000000000 : ℝ)^4535 ≤ (30438371174303/100000000000000 : ℝ)^3511 := by
    have hnat : (3981663123 : ℕ)^4535*100000000000000^3511 ≤ 30438371174303^3511*10000000000^4535 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3981663123 10000000000 30438371174303 100000000000000 4535 3511 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4535/1024 : ℝ)) 4535 3511 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(533028067/1250000000 : ℝ), (4563769029/10000000000 : ℝ), (3981663123/10000000000 : ℝ)] ![(33256852413361/100000000000000 : ℝ), (36304776401609/100000000000000 : ℝ), (30438371174303/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(533028067/1250000000 : ℝ)|^4535 ≤ (33256852413361/100000000000000 : ℝ)^3511
        have hw : |(533028067/1250000000 : ℝ)|=(533028067/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4563769029/10000000000 : ℝ)|^4535 ≤ (36304776401609/100000000000000 : ℝ)^3511
        have hw : |(4563769029/10000000000 : ℝ)|=(4563769029/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3981663123/10000000000 : ℝ)|^4535 ≤ (30438371174303/100000000000000 : ℝ)^3511
        have hw : |(3981663123/10000000000 : ℝ)|=(3981663123/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1519_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (32787747/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (9129/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8449/100000 : ℝ)*pair X i i ≤ pair X i h) :
    (5247/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (1597/10000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (9129/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (8449/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (9129/50000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (8449/100000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (9129/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (8449/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (9129/50000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (8449/100000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (9129/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (8449/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (9129/50000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (8449/100000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (8449/100000 : ℝ) ^ (4533/1024 : ℝ) ≤ (887558579745363/50000000000000000000 : ℝ) := by
    have hpowers : (8449/100000 : ℝ)^4533 ≤ (887558579745363/50000000000000000000 : ℝ)^1024 := by
      have hnat : (8449 : ℕ)^4533*50000000000000000000^1024 ≤ 887558579745363^1024*100000^4533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8449 100000 887558579745363 50000000000000000000 4533 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8449/100000 : ℝ)) (X := (887558579745363/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hpowhi : (9129/50000 : ℝ) ^ (4533/1024 : ℝ) ≤ (13445352849909681/25000000000000000000 : ℝ) := by
    have hpowers : (9129/50000 : ℝ)^4533 ≤ (13445352849909681/25000000000000000000 : ℝ)^1024 := by
      have hnat : (9129 : ℕ)^4533*25000000000000000000^1024 ≤ 13445352849909681^1024*50000^4533 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        9129 50000 13445352849909681 25000000000000000000 4533 1024 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (9129/50000 : ℝ)) (X := (13445352849909681/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner00 : (25000887558579745363/25000000000000000000 : ℝ) ≤ (200001603966463/200000000000000 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (25000887558579745363/25000000000000000000 : ℝ)^1024 ≤ (200001603966463/200000000000000 : ℝ)^4533 := by
      have hnat : (25000887558579745363 : ℕ)^1024*200000000000000^4533 ≤ 200001603966463^4533*25000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25000887558579745363 25000000000000000000 200001603966463 200000000000000 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (200001603966463/200000000000000 : ℝ)) (X := (25000887558579745363/25000000000000000000 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner10 : (2001111130571182589/2000000000000000000 : ℝ) ≤ (2000250949288003/2000000000000000 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (2001111130571182589/2000000000000000000 : ℝ)^1024 ≤ (2000250949288003/2000000000000000 : ℝ)^4533 := by
      have hnat : (2001111130571182589 : ℕ)^1024*2000000000000000^4533 ≤ 2000250949288003^4533*2000000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2001111130571182589 2000000000000000000 2000250949288003 2000000000000000 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2000250949288003/2000000000000000 : ℝ)) (X := (2001111130571182589/2000000000000000000 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have hcorner11 : (12513445352849909681/12500000000000000000 : ℝ) ≤ (125030366181961/125000000000000 : ℝ) ^ (4533/1024 : ℝ) := by
    have hpowers : (12513445352849909681/12500000000000000000 : ℝ)^1024 ≤ (125030366181961/125000000000000 : ℝ)^4533 := by
      have hnat : (12513445352849909681 : ℕ)^1024*125000000000000^4533 ≤ 125030366181961^4533*12500000000000000000^1024 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12513445352849909681 12500000000000000000 125030366181961 125000000000000 1024 4533 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (125030366181961/125000000000000 : ℝ)) (X := (12513445352849909681/12500000000000000000 : ℝ)) (by norm_num) 4533 1024 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(887558579745363/50000000000000000000 : ℝ) ≤ ((288443938680214687/288500000000000000 : ℝ)+2*(234909623373/196180000000000 : ℝ)*(8449/100000 : ℝ))^(4533/1024 : ℝ) := by
    rw [show (288443938680214687/288500000000000000 : ℝ)+2*(234909623373/196180000000000 : ℝ)*(8449/100000 : ℝ)=(200001603966463/200000000000000 : ℝ) by norm_num, show 1+2*(887558579745363/50000000000000000000 : ℝ)=(25000887558579745363/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(13445352849909681/25000000000000000000 : ℝ)+(887558579745363/50000000000000000000 : ℝ) ≤ ((288443938680214687/288500000000000000 : ℝ)+(234909623373/196180000000000 : ℝ)*((9129/50000 : ℝ)+(8449/100000 : ℝ)))^(4533/1024 : ℝ) := by
    rw [show (288443938680214687/288500000000000000 : ℝ)+(234909623373/196180000000000 : ℝ)*((9129/50000 : ℝ)+(8449/100000 : ℝ))=(2000250949288003/2000000000000000 : ℝ) by norm_num, show 1+(13445352849909681/25000000000000000000 : ℝ)+(887558579745363/50000000000000000000 : ℝ)=(2001111130571182589/2000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(13445352849909681/25000000000000000000 : ℝ) ≤ ((288443938680214687/288500000000000000 : ℝ)+2*(234909623373/196180000000000 : ℝ)*(9129/50000 : ℝ))^(4533/1024 : ℝ) := by
    rw [show (288443938680214687/288500000000000000 : ℝ)+2*(234909623373/196180000000000 : ℝ)*(9129/50000 : ℝ)=(125030366181961/125000000000000 : ℝ) by norm_num, show 1+2*(13445352849909681/25000000000000000000 : ℝ)=(12513445352849909681/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (288443938680214687/288500000000000000 : ℝ)*(X 1 0+X 2 0)+(234909623373/196180000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (8449/100000 : ℝ)) (hi := (9129/50000 : ℝ)) (c := (288443938680214687/288500000000000000 : ℝ)) (alpha := (234909623373/196180000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (288443938680214687/288500000000000000 : ℝ)*(X 0 1+X 2 1)+(234909623373/196180000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (8449/100000 : ℝ)) (hi := (9129/50000 : ℝ)) (c := (288443938680214687/288500000000000000 : ℝ)) (alpha := (234909623373/196180000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (288443938680214687/288500000000000000 : ℝ)*(X 0 2+X 1 2)+(234909623373/196180000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (4533/1024 : ℝ)) (lo := (8449/100000 : ℝ)) (hi := (9129/50000 : ℝ)) (c := (288443938680214687/288500000000000000 : ℝ)) (alpha := (234909623373/196180000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-1854000881/10000000000 : ℝ)*X 0 0+(1363929101/2500000000 : ℝ)*X 0 1+(1299260489/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5357295311/10000000000 : ℝ)*X 1 0+(-1987107093/10000000000 : ℝ)*X 1 1+(259852127/500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5357296121/10000000000 : ℝ)*X 2 0+(2598521017/5000000000 : ℝ)*X 2 1+(-993553341/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((533013713/1250000000 : ℝ)*X 0 0+(3977968867/10000000000 : ℝ)*X 0 1+(2283715413/5000000000 : ℝ)*X 0 2+(533013713/1250000000 : ℝ)*X 1 0+(3977968867/10000000000 : ℝ)*X 1 1+(2283715413/5000000000 : ℝ)*X 1 2+(533013713/1250000000 : ℝ)*X 2 0+(3977968867/10000000000 : ℝ)*X 2 1+(2283715413/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s2_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-927025517/5000000000 : ℝ)*X 0 0+(1039729663/2000000000 : ℝ)*X 0 1+(1363523973/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s2_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((264465199/500000000 : ℝ)*X 1 0+(-1730053883/10000000000 : ℝ)*X 1 1+(340880973/625000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s2_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((2644652179/5000000000 : ℝ)*X 2 0+(5454095547/10000000000 : ℝ)*X 2 1+(-432513347/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s2_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((533028067/1250000000 : ℝ)*X 0 0+(4563769029/10000000000 : ℝ)*X 0 1+(3981663123/10000000000 : ℝ)*X 0 2+(533028067/1250000000 : ℝ)*X 1 0+(4563769029/10000000000 : ℝ)*X 1 1+(3981663123/10000000000 : ℝ)*X 1 2+(533028067/1250000000 : ℝ)*X 2 0+(4563769029/10000000000 : ℝ)*X 2 1+(3981663123/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1519_s2_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (254408194455879176425780983/49045000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (14981007/1250000000000 : ℝ)*(base19) + (288598201/20000000000000 : ℝ)*(base23) + (38646611/50000000000000 : ℝ)*(upper3) + (36429399/20000000000000 : ℝ)*(upper4) + (276156049/100000000000000 : ℝ)*(upper5) + (556239416846847/20000000000000 : ℝ)*(major0) + (556239416846847/20000000000000 : ℝ)*(major1) + (556239416846847/20000000000000 : ℝ)*(major2) + (154635207781423/4000000000000 : ℝ)*(sp0) + (3865907165277119/100000000000000 : ℝ)*(sp1) + (1932953460383337/50000000000000 : ℝ)*(sp2) + (339294765410561/20000000000000 : ℝ)*(sp3) + (3521152763/12500000000000 : ℝ)*(sp4) + (472189999/4000000000000 : ℝ)*(sp7) + (84824281590139/5000000000000 : ℝ)*(f.failure) + (1932954181878839/50000000000000 : ℝ)*(f.sum) + (14438882478213/4904500000000000000000000000 : ℝ)*base66 + (132231951322687113/98090000000000000000000000000000 : ℝ)*base67 + (6142449893917113/98090000000000000000000000000000 : ℝ)*base69 + (184688319555377113/98090000000000000000000000000000 : ℝ)*base71 + (4673450275371/1226125000000000000000000000 : ℝ)*base73 + (510319086806637113/98090000000000000000000000000000 : ℝ)*base75 + (642574151716327113/98090000000000000000000000000000 : ℝ)*base77 + (252397316127647113/98090000000000000000000000000000 : ℝ)*base79 + (11100161141657/2452250000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base83 + (1/100000000000000 : ℝ)*base85 + (1/100000000000000 : ℝ)*base87 + (226833/100000000000000000000 : ℝ)*base89 + (226833/100000000000000000000 : ℝ)*base91 + (226833/100000000000000000000 : ℝ)*base93 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (202837224169155739373859849/122612500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (114633999/50000000000000 : ℝ)*(base19) + (1619573/195312500000 : ℝ)*(base23) + (113107581/100000000000000 : ℝ)*(upper2) + (28408807/20000000000000 : ℝ)*(upper5) + (1408151331630423/50000000000000 : ℝ)*(major0) + (1408151331630423/50000000000000 : ℝ)*(major1) + (1408151331630423/50000000000000 : ℝ)*(major2) + (1175919/50000000000 : ℝ)*(sp0) + (368031981/25000000000000 : ℝ)*(sp1) + (9745201697/100000000000000 : ℝ)*(sp2) + (3914703447362187/100000000000000 : ℝ)*(sp4) + (489338012225533/12500000000000 : ℝ)*(sp5) + (3914695224777113/100000000000000 : ℝ)*(sp6) + (1717899472178339/100000000000000 : ℝ)*(sp7) + (1717899472178339/100000000000000 : ℝ)*(f.failure) + (3914705799200187/100000000000000 : ℝ)*(f.sum) + (5010052101089/2452250000000000000000000000 : ℝ)*base66 + (370958419870540783/245225000000000000000000000000000 : ℝ)*base68 + (308371302067665783/245225000000000000000000000000000 : ℝ)*base70 + (2152607656652759217/245225000000000000000000000000000 : ℝ)*base71 + (256021758609/78472000000000000000000000 : ℝ)*base74 + (158579985823034217/245225000000000000000000000000000 : ℝ)*base75 + (731101916778684217/245225000000000000000000000000000 : ℝ)*base77 + (1001043427763559217/245225000000000000000000000000000 : ℝ)*base79 + (22554727437133/9809000000000000000000000000 : ℝ)*base82 + (1/100000000000000 : ℝ)*base86 + (1/100000000000000 : ℝ)*base88 + (1987767/2000000000000000000000 : ℝ)*base90 + (1987767/2000000000000000000000 : ℝ)*base92 + (1987767/2000000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1519_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (32787747/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (9129/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8449/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5247/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1597/10000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1519_s2 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1519_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (32787747/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5247/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1597/10000 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1519_s0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1519_s1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1519_s2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (4533/1024 : ℝ) ≤ p) (hpb : p ≤ (4535/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (32787747/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5247/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1597/10000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1519_b0 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
