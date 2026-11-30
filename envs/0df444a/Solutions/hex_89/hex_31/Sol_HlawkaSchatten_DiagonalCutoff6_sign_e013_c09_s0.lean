-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff6.sign_e013_c09_s0
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-27T19:41:45.739262+00:00
-- url     : https://prove2.me/submissions/6ef69c66-7559-492f-ad68-afeb832d0d47

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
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
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 20000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
theorem support_e013_c09_s0_0 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (-58614071/500000000 : ℝ)*x 0 + (5800437963/10000000000 : ℝ)*x 1 + (425962061/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(-58614071/500000000 : ℝ), (5800437963/10000000000 : ℝ), (425962061/1000000000 : ℝ)] ![(4315254763009/50000000000000 : ℝ), (53662323125769/100000000000000 : ℝ), (37707167331797/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_1 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (2816145611/5000000000 : ℝ)*x 0 + (-172577103/1250000000 : ℝ)*x 1 + (532452537/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(2816145611/5000000000 : ℝ), (-172577103/1250000000 : ℝ), (532452537/1250000000 : ℝ)] ![(51888209915363/100000000000000 : ℝ), (5202312954757/50000000000000 : ℝ), (37707164155109/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_2 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (2816145549/5000000000 : ℝ)*x 0 + (851924097/2000000000 : ℝ)*x 1 + (-276123351/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(2816145549/5000000000 : ℝ), (851924097/2000000000 : ℝ), (-276123351/2000000000 : ℝ)] ![(25944104304901/50000000000000 : ℝ), (4713395758399/12500000000000 : ℝ), (1040462531523/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_7 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (-1251940163/10000000000 : ℝ)*x 0 + (3533774869/5000000000 : ℝ)*x 1 + (1404985253/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(-1251940163/10000000000 : ℝ), (3533774869/5000000000 : ℝ), (1404985253/5000000000 : ℝ)] ![(1860788165001/20000000000000 : ℝ), (1681418665121/2500000000000 : ℝ), (1171965627861/5000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_8 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (5363450463/10000000000 : ℝ)*x 0 + (-3230893869/10000000000 : ℝ)*x 1 + (2809970553/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(5363450463/10000000000 : ℝ), (-3230893869/10000000000 : ℝ), (2809970553/10000000000 : ℝ)] ![(49067446293869/100000000000000 : ℝ), (13746620339107/50000000000000 : ℝ), (23439313005277/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_9 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (5363450677/10000000000 : ℝ)*x 0 + (1404985103/5000000000 : ℝ)*x 1 + (-161544699/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(5363450677/10000000000 : ℝ), (1404985103/5000000000 : ℝ), (-161544699/500000000 : ℝ)] ![(49067448531327/100000000000000 : ℝ), (5859827424321/25000000000000 : ℝ), (27493241757703/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_13 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (2661339/2500000000 : ℝ)*x 0 + (478540313/10000000000 : ℝ)*x 1 + (1944943497/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(2661339/2500000000 : ℝ), (478540313/10000000000 : ℝ), (1944943497/2000000000 : ℝ)] ![(40037669303/100000000000000 : ℝ), (3099812762987/100000000000000 : ℝ), (48430074780919/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_14 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (-495327107/2000000000 : ℝ)*x 0 + (1418830203/2000000000 : ℝ)*x 1 + (1582901429/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(-495327107/2000000000 : ℝ), (1418830203/2000000000 : ℝ), (1582901429/10000000000 : ℝ)] ![(5072370639181/25000000000000 : ℝ), (675461329483/1000000000000 : ℝ), (6082192240391/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_15 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (247097379/625000000 : ℝ)*x 0 + (-433266147/5000000000 : ℝ)*x 1 + (6326823907/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(247097379/625000000 : ℝ), (-433266147/5000000000 : ℝ), (6326823907/10000000000 : ℝ)] ![(4328376285647/12500000000000 : ℝ), (6109978996747/100000000000000 : ℝ), (1851969084319/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_16 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (1253653093/2500000000 : ℝ)*x 0 + (1432998039/2500000000 : ℝ)*x 1 + (-271702459/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1253653093/2500000000 : ℝ), (1432998039/2500000000 : ℝ), (-271702459/10000000000 : ℝ)] ![(45437469287961/100000000000000 : ℝ), (26469626822631/50000000000000 : ℝ), (811638528021/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_20 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (38336647/5000000000 : ℝ)*x 0 + (1243643319/10000000000 : ℝ)*x 1 + (4576682219/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(38336647/5000000000 : ℝ), (1243643319/10000000000 : ℝ), (4576682219/5000000000 : ℝ)] ![(382340606461/100000000000000 : ℝ), (9233506847021/100000000000000 : ℝ), (90384152524999/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_21 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (-4051955179/10000000000 : ℝ)*x 0 + (4795175283/10000000000 : ℝ)*x 1 + (1287553843/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(-4051955179/10000000000 : ℝ), (4795175283/10000000000 : ℝ), (1287553843/5000000000 : ℝ)] ![(35613669422737/100000000000000 : ℝ), (10793073552267/25000000000000 : ℝ), (21214036351003/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_22 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (3396670049/5000000000 : ℝ)*x 0 + (-1411442553/10000000000 : ℝ)*x 1 + (1488932371/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(3396670049/5000000000 : ℝ), (-1411442553/10000000000 : ℝ), (1488932371/5000000000 : ℝ)] ![(12856574218953/20000000000000 : ℝ), (10670543040277/100000000000000 : ℝ), (5009317168153/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_23 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (3510021377/10000000000 : ℝ)*x 0 + (207139221/500000000 : ℝ)*x 1 + (-3815478711/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(3510021377/10000000000 : ℝ), (207139221/500000000 : ℝ), (-3815478711/10000000000 : ℝ)] ![(30224144232861/100000000000000 : ℝ), (3652748832627/10000000000000 : ℝ), (33248367432929/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_27 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (263/625000000 : ℝ)*x 0 + (453172557/2000000000 : ℝ)*x 1 + (8376493227/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(263/625000000 : ℝ), (453172557/2000000000 : ℝ), (8376493227/10000000000 : ℝ)] ![(5166893/100000000000000 : ℝ), (18328381743147/100000000000000 : ℝ), (81671613080207/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_28 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (-1434194053/10000000000 : ℝ)*x 0 + (1908291359/5000000000 : ℝ)*x 1 + (6009021421/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(-1434194053/10000000000 : ℝ), (1908291359/5000000000 : ℝ), (6009021421/10000000000 : ℝ)] ![(2716835496133/25000000000000 : ℝ), (2078710150169/6250000000000 : ℝ), (6984161948629/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_29 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (933759529/1250000000 : ℝ)*x 0 + (-257075733/1000000000 : ℝ)*x 1 + (199465239/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(933759529/1250000000 : ℝ), (-257075733/1000000000 : ℝ), (199465239/2000000000 : ℝ)] ![(71652048313237/100000000000000 : ℝ), (21173082737883/100000000000000 : ℝ), (7174868943093/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_30 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (7470079961/10000000000 : ℝ)*x 0 + (1283806957/5000000000 : ℝ)*x 1 + (-62557419/625000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(7470079961/10000000000 : ℝ), (1283806957/5000000000 : ℝ), (-62557419/625000000 : ℝ)] ![(2866083567643/4000000000000 : ℝ), (4228699448139/20000000000000 : ℝ), (3602206773479/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_34 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (2022051/10000000000 : ℝ)*x 0 + (2596679597/10000000000 : ℝ)*x 1 + (8098084007/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(2022051/10000000000 : ℝ), (2596679597/10000000000 : ℝ), (8098084007/10000000000 : ℝ)] ![(5998575373/100000000000000 : ℝ), (21417256913681/100000000000000 : ℝ), (19644186124143/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_35 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (-59542369/156250000 : ℝ)*x 0 + (900402393/2000000000 : ℝ)*x 1 + (628388493/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(-59542369/156250000 : ℝ), (900402393/2000000000 : ℝ), (628388493/2000000000 : ℝ)] ![(8300224111227/25000000000000 : ℝ), (20084605823909/50000000000000 : ℝ), (26629891896989/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_36 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (543339153/2000000000 : ℝ)*x 0 + (-1966921387/5000000000 : ℝ)*x 1 + (2390089281/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(543339153/2000000000 : ℝ), (-1966921387/5000000000 : ℝ), (2390089281/5000000000 : ℝ)] ![(22552241880659/100000000000000 : ℝ), (34429737557603/100000000000000 : ℝ), (21509010274131/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_37 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (7057448679/10000000000 : ℝ)*x 0 + (1561803159/5000000000 : ℝ)*x 1 + (-902509249/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(7057448679/10000000000 : ℝ), (1561803159/5000000000 : ℝ), (-902509249/10000000000 : ℝ)] ![(67146901304519/100000000000000 : ℝ), (26452354508457/100000000000000 : ℝ), (6400744180753/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_41 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (1833/10000000000 : ℝ)*x 0 + (900402393/2000000000 : ℝ)*x 1 + (6379830227/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1833/10000000000 : ℝ), (900402393/2000000000 : ℝ), (6379830227/10000000000 : ℝ)] ![(249843/12500000000000 : ℝ), (20084605823909/50000000000000 : ℝ), (59830786348013/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_42 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (-1356064189/10000000000 : ℝ)*x 0 + (7255063773/10000000000 : ℝ)*x 1 + (1249906703/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(-1356064189/10000000000 : ℝ), (7255063773/10000000000 : ℝ), (1249906703/5000000000 : ℝ)] ![(5096714268651/50000000000000 : ℝ), (69299936904187/100000000000000 : ℝ), (20506634542027/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_43 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (1485754423/2000000000 : ℝ)*x 0 + (-373354279/5000000000 : ℝ)*x 1 + (2831662463/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1485754423/2000000000 : ℝ), (-373354279/5000000000 : ℝ), (2831662463/10000000000 : ℝ)] ![(14239889144421/20000000000000 : ℝ), (5154335914111/100000000000000 : ℝ), (23646218359499/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_44 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (3714391847/5000000000 : ℝ)*x 0 + (663738563/5000000000 : ℝ)*x 1 + (-2322426717/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(3714391847/5000000000 : ℝ), (663738563/5000000000 : ℝ), (-2322426717/10000000000 : ℝ)] ![(7119957255229/10000000000000 : ℝ), (397928630477/4000000000000 : ℝ), (18852211672013/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_e013_c09_s0_48 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ)) (x : Fin 3 → ℝ) :
    (7137/31250000 : ℝ)*x 0 + (5326311/8000000 : ℝ)*x 1 + (52584631/125000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8 : ℝ)) 8 7 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(7137/31250000 : ℝ), (5326311/8000000 : ℝ), (52584631/125000000 : ℝ)] ![(275762399/4000000000000 : ℝ), (31410069719153/50000000000000 : ℝ), (2323310405793/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem sign_e013_c09_s0 (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (307391/100000 : ℝ) (35727/25000 : ℝ) (43391/50000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : (X 0 0+X 1 0) ≤ 0)
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (8527/20000 : ℝ)*pair X i i := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f (by norm_num)
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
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
  have base7 : ((1 : ℝ)*T) ≤ (35727/25000 : ℝ) := by
    linarith only [f.Tcap]
  have base16 : ((-1 : ℝ)*X 1 1+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 1).1]
  have base23 : ((1 : ℝ)*X 2 1+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 1).2]
  have base34 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1, f.sum]
  have base43 : ((1 : ℝ)*X 1 1+(1 : ℝ)*X 2 1) ≤ (0 : ℝ) := by
    linarith only [sign0]
  have base57 : ((-1 : ℝ)*N 2+(1 : ℝ)*P 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have base59 : ((1 : ℝ)*X 0 0+(1 : ℝ)*X 1 0) ≤ (0 : ℝ) := by
    linarith only [sign4]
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
  have hpow : (1 : ℝ) ^ (31/4 : ℝ) ≤ (1 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 31 4 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hcorner1 : (2 : ℝ) ≤ (109355991/100000000 : ℝ) ^ (31/4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (109355991/100000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 31 4 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hcorner2 : (3 : ℝ) ≤ (59355991/50000000 : ℝ) ^ (31/4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (59355991/50000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 31 4 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have major0 : P 0 ≤ (X 1 0+X 2 0)+(9355991/100000000 : ℝ)*(-(X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    clear * - p hpa X P hratio hmain hpow hcorner1 hcorner2 sign0 sign1
    have hh := signed_majorant (p := p) (a := (31/4 : ℝ)) (rho := (1 : ℝ)) (alpha := (9355991/100000000 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hpow,hcorner1]) (by linarith only [hpow,hcorner2])
      (hmain 0) (hratio 0 1 (by decide)) (hratio 0 2 (by decide))
    change lpNorm p (pair X 0) ≤ _
    rw [lpNorm_eq3 p _ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
    simp only [pair0,pair1,pair2,Pi.add_apply] at hh ⊢
    simpa only [abs_of_nonpos sign0, abs_of_nonneg sign1] using hh
  have major1 : P 1 ≤ (X 0 1+X 2 1)+(9355991/100000000 : ℝ)*(-(X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    clear * - p hpa X P hratio hmain hpow hcorner1 hcorner2 sign2 sign3
    have hh := signed_majorant (p := p) (a := (31/4 : ℝ)) (rho := (1 : ℝ)) (alpha := (9355991/100000000 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hpow,hcorner1]) (by linarith only [hpow,hcorner2])
      (hmain 1) (hratio 1 0 (by decide)) (hratio 1 2 (by decide))
    change lpNorm p (pair X 1) ≤ _
    rw [lpNorm_eq3 p _ (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)]
    simp only [pair0,pair1,pair2,Pi.add_apply] at hh ⊢
    simpa only [abs_of_nonpos sign2, abs_of_nonneg sign3] using hh
  have major2 : P 2 ≤ (X 0 2+X 1 2)+(9355991/100000000 : ℝ)*(-(X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    clear * - p hpa X P hratio hmain hpow hcorner1 hcorner2 sign4 sign5
    have hh := signed_majorant (p := p) (a := (31/4 : ℝ)) (rho := (1 : ℝ)) (alpha := (9355991/100000000 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [hpow,hcorner1]) (by linarith only [hpow,hcorner2])
      (hmain 2) (hratio 2 0 (by decide)) (hratio 2 1 (by decide))
    change lpNorm p (pair X 2) ≤ _
    rw [lpNorm_eq3 p _ (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)]
    simp only [pair0,pair1,pair2,Pi.add_apply] at hh ⊢
    simpa only [abs_of_nonpos sign4, abs_of_nonneg sign5] using hh
  have sp0 : ((-58614071/500000000 : ℝ)*X 0 0+(5800437963/10000000000 : ℝ)*X 0 1+(425962061/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2816145611/5000000000 : ℝ)*X 1 0+(-172577103/1250000000 : ℝ)*X 1 1+(532452537/1250000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2816145549/5000000000 : ℝ)*X 2 0+(851924097/2000000000 : ℝ)*X 2 1+(-276123351/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((-1251940163/10000000000 : ℝ)*X 0 0+(3533774869/5000000000 : ℝ)*X 0 1+(1404985253/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp8 : ((5363450463/10000000000 : ℝ)*X 1 0+(-3230893869/10000000000 : ℝ)*X 1 1+(2809970553/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp9 : ((5363450677/10000000000 : ℝ)*X 2 0+(1404985103/5000000000 : ℝ)*X 2 1+(-161544699/500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp13 : ((2661339/2500000000 : ℝ)*X 0 0+(478540313/10000000000 : ℝ)*X 0 1+(1944943497/2000000000 : ℝ)*X 0 2+(2661339/2500000000 : ℝ)*X 1 0+(478540313/10000000000 : ℝ)*X 1 1+(1944943497/2000000000 : ℝ)*X 1 2+(2661339/2500000000 : ℝ)*X 2 0+(478540313/10000000000 : ℝ)*X 2 1+(1944943497/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp14 : ((-495327107/2000000000 : ℝ)*X 0 0+(1418830203/2000000000 : ℝ)*X 0 1+(1582901429/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp15 : ((247097379/625000000 : ℝ)*X 1 0+(-433266147/5000000000 : ℝ)*X 1 1+(6326823907/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp16 : ((1253653093/2500000000 : ℝ)*X 2 0+(1432998039/2500000000 : ℝ)*X 2 1+(-271702459/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp20 : ((38336647/5000000000 : ℝ)*X 0 0+(1243643319/10000000000 : ℝ)*X 0 1+(4576682219/5000000000 : ℝ)*X 0 2+(38336647/5000000000 : ℝ)*X 1 0+(1243643319/10000000000 : ℝ)*X 1 1+(4576682219/5000000000 : ℝ)*X 1 2+(38336647/5000000000 : ℝ)*X 2 0+(1243643319/10000000000 : ℝ)*X 2 1+(4576682219/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_20 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp21 : ((-4051955179/10000000000 : ℝ)*X 0 0+(4795175283/10000000000 : ℝ)*X 0 1+(1287553843/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_21 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp22 : ((3396670049/5000000000 : ℝ)*X 1 0+(-1411442553/10000000000 : ℝ)*X 1 1+(1488932371/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_22 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp23 : ((3510021377/10000000000 : ℝ)*X 2 0+(207139221/500000000 : ℝ)*X 2 1+(-3815478711/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_23 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp27 : ((263/625000000 : ℝ)*X 0 0+(453172557/2000000000 : ℝ)*X 0 1+(8376493227/10000000000 : ℝ)*X 0 2+(263/625000000 : ℝ)*X 1 0+(453172557/2000000000 : ℝ)*X 1 1+(8376493227/10000000000 : ℝ)*X 1 2+(263/625000000 : ℝ)*X 2 0+(453172557/2000000000 : ℝ)*X 2 1+(8376493227/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_27 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp28 : ((-1434194053/10000000000 : ℝ)*X 0 0+(1908291359/5000000000 : ℝ)*X 0 1+(6009021421/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_28 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp29 : ((933759529/1250000000 : ℝ)*X 1 0+(-257075733/1000000000 : ℝ)*X 1 1+(199465239/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_29 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp30 : ((7470079961/10000000000 : ℝ)*X 2 0+(1283806957/5000000000 : ℝ)*X 2 1+(-62557419/625000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_30 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp34 : ((2022051/10000000000 : ℝ)*X 0 0+(2596679597/10000000000 : ℝ)*X 0 1+(8098084007/10000000000 : ℝ)*X 0 2+(2022051/10000000000 : ℝ)*X 1 0+(2596679597/10000000000 : ℝ)*X 1 1+(8098084007/10000000000 : ℝ)*X 1 2+(2022051/10000000000 : ℝ)*X 2 0+(2596679597/10000000000 : ℝ)*X 2 1+(8098084007/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_34 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp35 : ((-59542369/156250000 : ℝ)*X 0 0+(900402393/2000000000 : ℝ)*X 0 1+(628388493/2000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_35 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp36 : ((543339153/2000000000 : ℝ)*X 1 0+(-1966921387/5000000000 : ℝ)*X 1 1+(2390089281/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_36 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp37 : ((7057448679/10000000000 : ℝ)*X 2 0+(1561803159/5000000000 : ℝ)*X 2 1+(-902509249/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_37 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp41 : ((1833/10000000000 : ℝ)*X 0 0+(900402393/2000000000 : ℝ)*X 0 1+(6379830227/10000000000 : ℝ)*X 0 2+(1833/10000000000 : ℝ)*X 1 0+(900402393/2000000000 : ℝ)*X 1 1+(6379830227/10000000000 : ℝ)*X 1 2+(1833/10000000000 : ℝ)*X 2 0+(900402393/2000000000 : ℝ)*X 2 1+(6379830227/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_41 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp42 : ((-1356064189/10000000000 : ℝ)*X 0 0+(7255063773/10000000000 : ℝ)*X 0 1+(1249906703/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_42 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp43 : ((1485754423/2000000000 : ℝ)*X 1 0+(-373354279/5000000000 : ℝ)*X 1 1+(2831662463/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_43 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp44 : ((3714391847/5000000000 : ℝ)*X 2 0+(663738563/5000000000 : ℝ)*X 2 1+(-2322426717/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_44 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp48 : ((7137/31250000 : ℝ)*X 0 0+(5326311/8000000 : ℝ)*X 0 1+(52584631/125000000 : ℝ)*X 0 2+(7137/31250000 : ℝ)*X 1 0+(5326311/8000000 : ℝ)*X 1 1+(52584631/125000000 : ℝ)*X 1 2+(7137/31250000 : ℝ)*X 2 0+(5326311/8000000 : ℝ)*X 2 1+(52584631/125000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_e013_c09_s0_48 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have r0 : (0 : ℝ) ≤ ((8527/20000 : ℝ)*X 1 0+(1 : ℝ)*X 1 1+(8527/20000 : ℝ)*X 2 0+(1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (2788431656878144509033/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (189714021647/1000000000000 : ℝ)*(base1) + (1008088085491/1000000000000 : ℝ)*(base7) + (229608950261/100000000000 : ℝ)*(major0) + (229608950261/100000000000 : ℝ)*(major1) + (229608950261/100000000000 : ℝ)*(major2) + (3967358317/25000000000 : ℝ)*(sp0) + (11294060051/500000000000 : ℝ)*(sp2) + (3303077582413/1000000000000 : ℝ)*(sp7) + (1442358556591/500000000000 : ℝ)*(sp8) + (2693058298771/1000000000000 : ℝ)*(sp9) + (1153063429/800000000 : ℝ)*(sp13) + (124005327061/1000000000000 : ℝ)*(sp20) + (556411474573/1000000000000 : ℝ)*(sp23) + (48417597533/125000000000 : ℝ)*(sp36) + (373480274733/500000000000 : ℝ)*(f.failure) + (1636028946723/500000000000 : ℝ)*(f.sum) + (88258597/2000000000000000000000 : ℝ)*base65 + (3295589343/10000000000000000000000 : ℝ)*base68 + (1768366373/5000000000000000000000 : ℝ)*base70 + (3237/30517578125000000 : ℝ)*base72 + (360611643/2000000000000000000000 : ℝ)*base74 + (1105758491/5000000000000000000000 : ℝ)*base76 + (97315959/5000000000000000000000 : ℝ)*base78 + (250852333/2000000000000000000000 : ℝ)*base80 + (139844519/400000000000000000000 : ℝ)*base82 + (48397/50000000000000000 : ℝ)*base90 + (48397/50000000000000000 : ℝ)*base92 + (48397/50000000000000000 : ℝ)*base94 + (1/1000000000000 : ℝ)*base95 + hcertificate_margin
  have out0 : |(X 1 1+X 2 1)| ≤ (8527/20000 : ℝ)*(X 1 0+X 2 0) := by
    rw [abs_of_nonpos sign0]
    linarith only [r0]
  have r1 : (0 : ℝ) ≤ ((8527/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 2+(8527/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (62967881415328547853/400000000000000000000 : ℝ) := by norm_num
    linear_combination (494068166753/500000000000 : ℝ)*(base7) + (2739464781/200000000000 : ℝ)*(base23) + (9782706783/125000000000 : ℝ)*(base34) + (511187861/500000000000 : ℝ)*(base43) + (164021263433/1000000000000 : ℝ)*(base59) + (1617132322273/1000000000000 : ℝ)*(major0) + (1538870668009/1000000000000 : ℝ)*(major1) + (1617132322273/1000000000000 : ℝ)*(major2) + (206612735107/125000000000 : ℝ)*(sp14) + (1092499807257/500000000000 : ℝ)*(sp15) + (99872312373/50000000000 : ℝ)*(sp16) + (1514219505191/1000000000000 : ℝ)*(sp20) + (23898597221/250000000000 : ℝ)*(sp23) + (226918039697/500000000000 : ℝ)*(sp42) + (105216634337/200000000000 : ℝ)*(f.failure) + (1092499807257/500000000000 : ℝ)*(f.sum) + (184753009/1250000000000000000000 : ℝ)*base65 + (2506877031/10000000000000000000000 : ℝ)*base68 + (2494152473/5000000000000000000000 : ℝ)*base70 + (5779287/200000000000000000000 : ℝ)*base72 + (3659146187/10000000000000000000000 : ℝ)*base73 + (1171607389/2500000000000000000000 : ℝ)*base76 + (177995279/5000000000000000000000 : ℝ)*base77 + (9786965731/10000000000000000000000 : ℝ)*base79 + (1473149397/5000000000000000000000 : ℝ)*base82 + (1/1000000000000 : ℝ)*base88 + (24767/20000000000000000 : ℝ)*base89 + (24767/20000000000000000 : ℝ)*base91 + (24767/20000000000000000 : ℝ)*base93 + hcertificate_margin
  have out1 : |(X 1 2+X 2 2)| ≤ (8527/20000 : ℝ)*(X 1 0+X 2 0) := by
    rw [abs_of_nonneg sign1]
    linarith only [r1]
  have r2 : (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(8527/20000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(8527/20000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (887748003310820183721/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (432786370487/1000000000000 : ℝ)*(base1) + (1616338972709/1000000000000 : ℝ)*(base7) + (19124088693/1000000000000 : ℝ)*(base57) + (73313846841/31250000000 : ℝ)*(major0) + (73313846841/31250000000 : ℝ)*(major1) + (116345950511/50000000000 : ℝ)*(major2) + (2111786111/500000000000 : ℝ)*(sp1) + (188083219971/1000000000000 : ℝ)*(sp9) + (3307246604083/1000000000000 : ℝ)*(sp21) + (48099353497/15625000000 : ℝ)*(sp22) + (2922116674113/1000000000000 : ℝ)*(sp23) + (1927639895421/1000000000000 : ℝ)*(sp27) + (254863749181/1000000000000 : ℝ)*(sp35) + (46741786747/1000000000000 : ℝ)*(sp43) + (190802845473/250000000000 : ℝ)*(f.failure) + (3129323982777/1000000000000 : ℝ)*(f.sum) + (211866083/2000000000000000000000 : ℝ)*base66 + (3122436639/10000000000000000000000 : ℝ)*base68 + (185821253/1000000000000000000000 : ℝ)*base69 + (5230381941/10000000000000000000000 : ℝ)*base72 + (107060893/10000000000000000000000 : ℝ)*base73 + (328648131/2500000000000000000000 : ℝ)*base75 + (158155921/625000000000000000000 : ℝ)*base78 + (3621890171/10000000000000000000000 : ℝ)*base80 + (710618061/2500000000000000000000 : ℝ)*base82 + (9057/25000000000000000 : ℝ)*base90 + (9057/25000000000000000 : ℝ)*base92 + (34057/25000000000000000 : ℝ)*base94 + hcertificate_margin
  have out2 : |(X 0 0+X 2 0)| ≤ (8527/20000 : ℝ)*(X 0 1+X 2 1) := by
    rw [abs_of_nonpos sign2]
    linarith only [r2]
  have r3 : (0 : ℝ) ≤ ((8527/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(8527/20000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (19617383780158977/1000000000000000000000 : ℝ) := by norm_num
    linear_combination (140496751877/1000000000000 : ℝ)*(base1) + (72960950293/50000000000 : ℝ)*(base7) + (410803/1000000000000 : ℝ)*(base43) + (301192770161/200000000000 : ℝ)*(major0) + (301192770161/200000000000 : ℝ)*(major1) + (301192770161/200000000000 : ℝ)*(major2) + (909493/250000000000 : ℝ)*(sp9) + (105943679/1000000000000 : ℝ)*(sp27) + (983693172501/500000000000 : ℝ)*(sp28) + (182685587853/100000000000 : ℝ)*(sp29) + (11417955317/6250000000 : ℝ)*(sp30) + (904267157011/500000000000 : ℝ)*(sp34) + (8428649/250000000000 : ℝ)*(sp43) + (6552217/500000000000 : ℝ)*(sp44) + (489918003717/1000000000000 : ℝ)*(f.failure) + (2923023349/1600000000 : ℝ)*(f.sum) + (15422281/1250000000000000000000 : ℝ)*base66 + (599419017/2000000000000000000000 : ℝ)*base68 + (6083020629/10000000000000000000000 : ℝ)*base70 + (3385582677/5000000000000000000000 : ℝ)*base72 + (2920657681/10000000000000000000000 : ℝ)*base74 + (1964847217/2000000000000000000000 : ℝ)*base76 + (3563402007/5000000000000000000000 : ℝ)*base78 + (1478825529/2000000000000000000000 : ℝ)*base80 + (5561618669/10000000000000000000000 : ℝ)*base82 + (1/1000000000000 : ℝ)*base85 + (1/1000000000000 : ℝ)*base87 + (72347/100000000000000000 : ℝ)*base89 + (72347/100000000000000000 : ℝ)*base91 + (72347/100000000000000000 : ℝ)*base93 + (1/1000000000000 : ℝ)*base95 + hcertificate_margin
  have out3 : |(X 0 2+X 2 2)| ≤ (8527/20000 : ℝ)*(X 0 1+X 2 1) := by
    rw [abs_of_nonneg sign3]
    linarith only [r3]
  have r4 : (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(8527/20000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(8527/20000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (19619617830072125361/100000000000000000000 : ℝ) := by norm_num
    linear_combination (211467690361/200000000000 : ℝ)*(base1) + (1453998353323/1000000000000 : ℝ)*(base7) + (496482001/25000000000 : ℝ)*(base16) + (224755581931/500000000000 : ℝ)*(base43) + (1964315976467/1000000000000 : ℝ)*(major0) + (1964315976467/1000000000000 : ℝ)*(major1) + (1964315976467/1000000000000 : ℝ)*(major2) + (92667265711/250000000000 : ℝ)*(sp8) + (378374649/12500000000 : ℝ)*(sp16) + (3588916562071/1000000000000 : ℝ)*(sp35) + (2141049767381/1000000000000 : ℝ)*(sp36) + (1250654069173/500000000000 : ℝ)*(sp37) + (729109932223/1000000000000 : ℝ)*(sp41) + (76644607567/250000000000 : ℝ)*(sp48) + (159757115243/250000000000 : ℝ)*(f.failure) + (1265789055133/500000000000 : ℝ)*(f.sum) + (1762923457/10000000000000000000000 : ℝ)*base65 + (442253301/1000000000000000000000 : ℝ)*base68 + (182153661/625000000000000000000 : ℝ)*base70 + (317356023/1250000000000000000000 : ℝ)*base71 + (1095734973/2000000000000000000000 : ℝ)*base74 + (55853517/2000000000000000000000 : ℝ)*base75 + (886952753/10000000000000000000000 : ℝ)*base78 + (572042443/10000000000000000000000 : ℝ)*base80 + (1323320427/10000000000000000000000 : ℝ)*base82 + (1/1000000000000 : ℝ)*base86 + (13987/25000000000000000 : ℝ)*base90 + (13987/25000000000000000 : ℝ)*base92 + (13987/25000000000000000 : ℝ)*base94 + (1/1000000000000 : ℝ)*base95 + hcertificate_margin
  have out4 : |(X 0 0+X 1 0)| ≤ (8527/20000 : ℝ)*(X 0 2+X 1 2) := by
    rw [abs_of_nonpos sign4]
    linarith only [r4]
  have r5 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 1+(8527/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 1+(8527/20000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (23731405549481887929/10000000000000000000000 : ℝ) := by norm_num
    linear_combination (248067109919/1000000000000 : ℝ)*(base1) + (365266704579/250000000000 : ℝ)*(base7) + (4047237/15625000000 : ℝ)*(base43) + (306476228819/200000000000 : ℝ)*(major0) + (306476228819/200000000000 : ℝ)*(major1) + (306476228819/200000000000 : ℝ)*(major2) + (2039534113/1000000000000 : ℝ)*(sp7) + (948401447/1000000000000 : ℝ)*(sp9) + (1278122609/500000000000 : ℝ)*(sp22) + (7574491583/1000000000000 : ℝ)*(sp30) + (2115492987821/1000000000000 : ℝ)*(sp42) + (933454583399/500000000000 : ℝ)*(sp43) + (930471259493/500000000000 : ℝ)*(sp44) + (1711511748143/1000000000000 : ℝ)*(sp48) + (249256019873/500000000000 : ℝ)*(f.failure) + (116841588251/62500000000 : ℝ)*(f.sum) + (209753883/2500000000000000000000 : ℝ)*base66 + (6496702223/10000000000000000000000 : ℝ)*base67 + (910924089/2500000000000000000000 : ℝ)*base69 + (121193623/5000000000000000000000 : ℝ)*base71 + (202268103/2500000000000000000000 : ℝ)*base74 + (199428863/1000000000000000000000 : ℝ)*base75 + (237582107/5000000000000000000000 : ℝ)*base77 + (48509393/1000000000000000000000 : ℝ)*base80 + (1077208407/5000000000000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base84 + (31343/50000000000000000 : ℝ)*base89 + (31343/50000000000000000 : ℝ)*base91 + (31343/50000000000000000 : ℝ)*base93 + hcertificate_margin
  have out5 : |(X 0 1+X 1 1)| ≤ (8527/20000 : ℝ)*(X 0 2+X 1 2) := by
    rw [abs_of_nonneg sign5]
    linarith only [r5]
  intro i h hij
  fin_cases i <;> fin_cases h <;> try contradiction
  · change |pair X 0 1| ≤ (8527/20000 : ℝ)*pair X 0 0
    simpa only [pair0,pair1,pair2,Pi.add_apply] using out0
  · change |pair X 0 2| ≤ (8527/20000 : ℝ)*pair X 0 0
    simpa only [pair0,pair1,pair2,Pi.add_apply] using out1
  · change |pair X 1 0| ≤ (8527/20000 : ℝ)*pair X 1 1
    simpa only [pair0,pair1,pair2,Pi.add_apply] using out2
  · change |pair X 1 2| ≤ (8527/20000 : ℝ)*pair X 1 1
    simpa only [pair0,pair1,pair2,Pi.add_apply] using out3
  · change |pair X 2 0| ≤ (8527/20000 : ℝ)*pair X 2 2
    simpa only [pair0,pair1,pair2,Pi.add_apply] using out4
  · change |pair X 2 1| ≤ (8527/20000 : ℝ)*pair X 2 2
    simpa only [pair0,pair1,pair2,Pi.add_apply] using out5

end HlawkaSchatten.DiagonalCutoff6


open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem solution (p : ℝ) (hpa : (31/4 : ℝ) ≤ p) (hpb : p ≤ (8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (307391/100000 : ℝ) (35727/25000 : ℝ) (43391/50000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : (X 0 0+X 2 0) ≤ 0)
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : (X 0 0+X 1 0) ≤ 0)
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (8527/20000 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff6.sign_e013_c09_s0 p hpa hpb X hX sign0 sign1 sign2 sign3 sign4 sign5 hratio

#print axioms solution
