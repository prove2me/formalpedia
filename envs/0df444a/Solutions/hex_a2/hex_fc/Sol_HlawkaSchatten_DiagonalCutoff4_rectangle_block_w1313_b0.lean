-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1313_b0
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T20:40:30.495039+00:00
-- url     : https://prove2.me/submissions/8aad5a94-2455-42c4-ba04-6abde144a2cb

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
theorem support_rectangle_w1313_s0_0 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-456603733/2500000000 : ℝ)*x 0 + (150238411/250000000 : ℝ)*x 1 + (2401971433/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (456603733/2500000000 : ℝ)^4273 ≤ (2137493799713/20000000000000 : ℝ)^3249 := by
    have hnat : (456603733 : ℕ)^4273*20000000000000^3249 ≤ 2137493799713^3249*2500000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      456603733 2500000000 2137493799713 20000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (150238411/250000000 : ℝ)^4273 ≤ (51184376809941/100000000000000 : ℝ)^3249 := by
    have hnat : (150238411 : ℕ)^4273*100000000000000^3249 ≤ 51184376809941^3249*250000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      150238411 250000000 51184376809941 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2401971433/5000000000 : ℝ)^4273 ≤ (38128154182013/100000000000000 : ℝ)^3249 := by
    have hnat : (2401971433 : ℕ)^4273*100000000000000^3249 ≤ 38128154182013^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2401971433 5000000000 38128154182013 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-456603733/2500000000 : ℝ), (150238411/250000000 : ℝ), (2401971433/5000000000 : ℝ)] ![(2137493799713/20000000000000 : ℝ), (51184376809941/100000000000000 : ℝ), (38128154182013/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-456603733/2500000000 : ℝ)|^4273 ≤ (2137493799713/20000000000000 : ℝ)^3249
        have hw : |(-456603733/2500000000 : ℝ)|=(456603733/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(150238411/250000000 : ℝ)|^4273 ≤ (51184376809941/100000000000000 : ℝ)^3249
        have hw : |(150238411/250000000 : ℝ)|=(150238411/250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2401971433/5000000000 : ℝ)|^4273 ≤ (38128154182013/100000000000000 : ℝ)^3249
        have hw : |(2401971433/5000000000 : ℝ)|=(2401971433/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s0_1 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2752531499/5000000000 : ℝ)*x 0 + (-251312633/1000000000 : ℝ)*x 1 + (4803942827/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2752531499/5000000000 : ℝ)^4273 ≤ (11402428114263/25000000000000 : ℝ)^3249 := by
    have hnat : (2752531499 : ℕ)^4273*25000000000000^3249 ≤ 11402428114263^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2752531499 5000000000 11402428114263 25000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (251312633/1000000000 : ℝ)^4273 ≤ (4065533437447/25000000000000 : ℝ)^3249 := by
    have hnat : (251312633 : ℕ)^4273*25000000000000^3249 ≤ 4065533437447^3249*1000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      251312633 1000000000 4065533437447 25000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4803942827/10000000000 : ℝ)^4273 ≤ (19064076887459/50000000000000 : ℝ)^3249 := by
    have hnat : (4803942827 : ℕ)^4273*50000000000000^3249 ≤ 19064076887459^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4803942827 10000000000 19064076887459 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2752531499/5000000000 : ℝ), (-251312633/1000000000 : ℝ), (4803942827/10000000000 : ℝ)] ![(11402428114263/25000000000000 : ℝ), (4065533437447/25000000000000 : ℝ), (19064076887459/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2752531499/5000000000 : ℝ)|^4273 ≤ (11402428114263/25000000000000 : ℝ)^3249
        have hw : |(2752531499/5000000000 : ℝ)|=(2752531499/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-251312633/1000000000 : ℝ)|^4273 ≤ (4065533437447/25000000000000 : ℝ)^3249
        have hw : |(-251312633/1000000000 : ℝ)|=(251312633/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4803942827/10000000000 : ℝ)|^4273 ≤ (19064076887459/50000000000000 : ℝ)^3249
        have hw : |(4803942827/10000000000 : ℝ)|=(4803942827/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s0_2 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5505062283/10000000000 : ℝ)*x 0 + (4803943379/10000000000 : ℝ)*x 1 + (-314140821/1250000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5505062283/10000000000 : ℝ)^4273 ≤ (45609704666213/100000000000000 : ℝ)^3249 := by
    have hnat : (5505062283 : ℕ)^4273*100000000000000^3249 ≤ 45609704666213^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5505062283 10000000000 45609704666213 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4803943379/10000000000 : ℝ)^4273 ≤ (19064079768439/50000000000000 : ℝ)^3249 := by
    have hnat : (4803943379 : ℕ)^4273*50000000000000^3249 ≤ 19064079768439^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4803943379 10000000000 19064079768439 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (314140821/1250000000 : ℝ)^4273 ≤ (16262135775247/100000000000000 : ℝ)^3249 := by
    have hnat : (314140821 : ℕ)^4273*100000000000000^3249 ≤ 16262135775247^3249*1250000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      314140821 1250000000 16262135775247 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5505062283/10000000000 : ℝ), (4803943379/10000000000 : ℝ), (-314140821/1250000000 : ℝ)] ![(45609704666213/100000000000000 : ℝ), (19064079768439/50000000000000 : ℝ), (16262135775247/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5505062283/10000000000 : ℝ)|^4273 ≤ (45609704666213/100000000000000 : ℝ)^3249
        have hw : |(5505062283/10000000000 : ℝ)|=(5505062283/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4803943379/10000000000 : ℝ)|^4273 ≤ (19064079768439/50000000000000 : ℝ)^3249
        have hw : |(4803943379/10000000000 : ℝ)|=(4803943379/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-314140821/1250000000 : ℝ)|^4273 ≤ (16262135775247/100000000000000 : ℝ)^3249
        have hw : |(-314140821/1250000000 : ℝ)|=(314140821/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s0_3 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4183121193/10000000000 : ℝ)*x 0 + (1554066613/5000000000 : ℝ)*x 1 + (5605810041/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4183121193/10000000000 : ℝ)^4273 ≤ (15891952976581/50000000000000 : ℝ)^3249 := by
    have hnat : (4183121193 : ℕ)^4273*50000000000000^3249 ≤ 15891952976581^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4183121193 10000000000 15891952976581 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1554066613/5000000000 : ℝ)^4273 ≤ (2150546086721/10000000000000 : ℝ)^3249 := by
    have hnat : (1554066613 : ℕ)^4273*10000000000000^3249 ≤ 2150546086721^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1554066613 5000000000 2150546086721 10000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5605810041/10000000000 : ℝ)^4273 ≤ (46710633166507/100000000000000 : ℝ)^3249 := by
    have hnat : (5605810041 : ℕ)^4273*100000000000000^3249 ≤ 46710633166507^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5605810041 10000000000 46710633166507 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4183121193/10000000000 : ℝ), (1554066613/5000000000 : ℝ), (5605810041/10000000000 : ℝ)] ![(15891952976581/50000000000000 : ℝ), (2150546086721/10000000000000 : ℝ), (46710633166507/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4183121193/10000000000 : ℝ)|^4273 ≤ (15891952976581/50000000000000 : ℝ)^3249
        have hw : |(4183121193/10000000000 : ℝ)|=(4183121193/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1554066613/5000000000 : ℝ)|^4273 ≤ (2150546086721/10000000000000 : ℝ)^3249
        have hw : |(1554066613/5000000000 : ℝ)|=(1554066613/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5605810041/10000000000 : ℝ)|^4273 ≤ (46710633166507/100000000000000 : ℝ)^3249
        have hw : |(5605810041/10000000000 : ℝ)|=(5605810041/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s0_4 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-915512887/5000000000 : ℝ)*x 0 + (4835022639/10000000000 : ℝ)*x 1 + (5977348631/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (915512887/5000000000 : ℝ)^4273 ≤ (1072296761967/10000000000000 : ℝ)^3249 := by
    have hnat : (915512887 : ℕ)^4273*10000000000000^3249 ≤ 1072296761967^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      915512887 5000000000 1072296761967 10000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4835022639/10000000000 : ℝ)^4273 ≤ (19226452729189/50000000000000 : ℝ)^3249 := by
    have hnat : (4835022639 : ℕ)^4273*50000000000000^3249 ≤ 19226452729189^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4835022639 10000000000 19226452729189 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5977348631/10000000000 : ℝ)^4273 ≤ (12706031726993/25000000000000 : ℝ)^3249 := by
    have hnat : (5977348631 : ℕ)^4273*25000000000000^3249 ≤ 12706031726993^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5977348631 10000000000 12706031726993 25000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-915512887/5000000000 : ℝ), (4835022639/10000000000 : ℝ), (5977348631/10000000000 : ℝ)] ![(1072296761967/10000000000000 : ℝ), (19226452729189/50000000000000 : ℝ), (12706031726993/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-915512887/5000000000 : ℝ)|^4273 ≤ (1072296761967/10000000000000 : ℝ)^3249
        have hw : |(-915512887/5000000000 : ℝ)|=(915512887/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4835022639/10000000000 : ℝ)|^4273 ≤ (19226452729189/50000000000000 : ℝ)^3249
        have hw : |(4835022639/10000000000 : ℝ)|=(4835022639/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5977348631/10000000000 : ℝ)|^4273 ≤ (12706031726993/25000000000000 : ℝ)^3249
        have hw : |(5977348631/10000000000 : ℝ)|=(5977348631/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s0_5 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2588347763/5000000000 : ℝ)*x 0 + (-669860693/5000000000 : ℝ)*x 1 + (5977348533/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2588347763/5000000000 : ℝ)^4273 ≤ (2629114432977/6250000000000 : ℝ)^3249 := by
    have hnat : (2588347763 : ℕ)^4273*6250000000000^3249 ≤ 2629114432977^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2588347763 5000000000 2629114432977 6250000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (669860693/5000000000 : ℝ)^4273 ≤ (3555021625339/50000000000000 : ℝ)^3249 := by
    have hnat : (669860693 : ℕ)^4273*50000000000000^3249 ≤ 3555021625339^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      669860693 5000000000 3555021625339 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5977348533/10000000000 : ℝ)^4273 ≤ (50824125812073/100000000000000 : ℝ)^3249 := by
    have hnat : (5977348533 : ℕ)^4273*100000000000000^3249 ≤ 50824125812073^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5977348533 10000000000 50824125812073 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2588347763/5000000000 : ℝ), (-669860693/5000000000 : ℝ), (5977348533/10000000000 : ℝ)] ![(2629114432977/6250000000000 : ℝ), (3555021625339/50000000000000 : ℝ), (50824125812073/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2588347763/5000000000 : ℝ)|^4273 ≤ (2629114432977/6250000000000 : ℝ)^3249
        have hw : |(2588347763/5000000000 : ℝ)|=(2588347763/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-669860693/5000000000 : ℝ)|^4273 ≤ (3555021625339/50000000000000 : ℝ)^3249
        have hw : |(-669860693/5000000000 : ℝ)|=(669860693/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5977348533/10000000000 : ℝ)|^4273 ≤ (50824125812073/100000000000000 : ℝ)^3249
        have hw : |(5977348533/10000000000 : ℝ)|=(5977348533/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s0_6 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (20221467/39062500 : ℝ)*x 0 + (5977348587/10000000000 : ℝ)*x 1 + (-669860629/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (20221467/39062500 : ℝ)^4273 ≤ (42065831205497/100000000000000 : ℝ)^3249 := by
    have hnat : (20221467 : ℕ)^4273*100000000000000^3249 ≤ 42065831205497^3249*39062500^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      20221467 39062500 42065831205497 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5977348587/10000000000 : ℝ)^4273 ≤ (794126975249/1562500000000 : ℝ)^3249 := by
    have hnat : (5977348587 : ℕ)^4273*1562500000000^3249 ≤ 794126975249^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5977348587 10000000000 794126975249 1562500000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (669860629/5000000000 : ℝ)^4273 ≤ (7110042357267/100000000000000 : ℝ)^3249 := by
    have hnat : (669860629 : ℕ)^4273*100000000000000^3249 ≤ 7110042357267^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      669860629 5000000000 7110042357267 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(20221467/39062500 : ℝ), (5977348587/10000000000 : ℝ), (-669860629/5000000000 : ℝ)] ![(42065831205497/100000000000000 : ℝ), (794126975249/1562500000000 : ℝ), (7110042357267/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(20221467/39062500 : ℝ)|^4273 ≤ (42065831205497/100000000000000 : ℝ)^3249
        have hw : |(20221467/39062500 : ℝ)|=(20221467/39062500 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5977348587/10000000000 : ℝ)|^4273 ≤ (794126975249/1562500000000 : ℝ)^3249
        have hw : |(5977348587/10000000000 : ℝ)|=(5977348587/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-669860629/5000000000 : ℝ)|^4273 ≤ (7110042357267/100000000000000 : ℝ)^3249
        have hw : |(-669860629/5000000000 : ℝ)|=(669860629/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s0_7 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (524084113/1250000000 : ℝ)*x 0 + (2770710669/5000000000 : ℝ)*x 1 + (1587408707/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (524084113/1250000000 : ℝ)^4273 ≤ (15939694617671/50000000000000 : ℝ)^3249 := by
    have hnat : (524084113 : ℕ)^4273*50000000000000^3249 ≤ 15939694617671^3249*1250000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      524084113 1250000000 15939694617671 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2770710669/5000000000 : ℝ)^4273 ≤ (5750786848761/12500000000000 : ℝ)^3249 := by
    have hnat : (2770710669 : ℕ)^4273*12500000000000^3249 ≤ 5750786848761^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2770710669 5000000000 5750786848761 12500000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1587408707/5000000000 : ℝ)^4273 ≤ (5528578989249/25000000000000 : ℝ)^3249 := by
    have hnat : (1587408707 : ℕ)^4273*25000000000000^3249 ≤ 5528578989249^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1587408707 5000000000 5528578989249 25000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(524084113/1250000000 : ℝ), (2770710669/5000000000 : ℝ), (1587408707/5000000000 : ℝ)] ![(15939694617671/50000000000000 : ℝ), (5750786848761/12500000000000 : ℝ), (5528578989249/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(524084113/1250000000 : ℝ)|^4273 ≤ (15939694617671/50000000000000 : ℝ)^3249
        have hw : |(524084113/1250000000 : ℝ)|=(524084113/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2770710669/5000000000 : ℝ)|^4273 ≤ (5750786848761/12500000000000 : ℝ)^3249
        have hw : |(2770710669/5000000000 : ℝ)|=(2770710669/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1587408707/5000000000 : ℝ)|^4273 ≤ (5528578989249/25000000000000 : ℝ)^3249
        have hw : |(1587408707/5000000000 : ℝ)|=(1587408707/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1313_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7679353/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    (597/50000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (27081/100000 : ℝ)*pair X 0 0 := by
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
  have hpowlo : (0 : ℝ) ^ (267/64 : ℝ) ≤ (0 : ℝ) := by
    have hpowers : (0 : ℝ)^267 ≤ (0 : ℝ)^64 := by
      have hnat : (0 : ℕ)^267*1^64 ≤ 0^64*1^267 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        0 1 0 1 267 64 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (0 : ℝ)) (X := (0 : ℝ)) (by norm_num) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hpowhi : (2/5 : ℝ) ^ (267/64 : ℝ) ≤ (2186976046479984837/100000000000000000000 : ℝ) := by
    have hpowers : (2/5 : ℝ)^267 ≤ (2186976046479984837/100000000000000000000 : ℝ)^64 := by
      have hnat : (2 : ℕ)^267*100000000000000000000^64 ≤ 2186976046479984837^64*5^267 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 5 2186976046479984837 100000000000000000000 267 64 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (2/5 : ℝ)) (X := (2186976046479984837/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner00 : (1 : ℝ) ≤ (1 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (1 : ℝ)^64 ≤ (1 : ℝ)^267 := by
      have hnat : (1 : ℕ)^64*1^267 ≤ 1^267*1^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner10 : (102186976046479984837/100000000000000000000 : ℝ) ≤ (10051991582991181/10000000000000000 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (102186976046479984837/100000000000000000000 : ℝ)^64 ≤ (10051991582991181/10000000000000000 : ℝ)^267 := by
      have hnat : (102186976046479984837 : ℕ)^64*10000000000000000^267 ≤ 10051991582991181^267*100000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        102186976046479984837 100000000000000000000 10051991582991181 10000000000000000 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10051991582991181/10000000000000000 : ℝ)) (X := (102186976046479984837/100000000000000000000 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner11 : (52186976046479984837/50000000000000000000 : ℝ) ≤ (5051991582991181/5000000000000000 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (52186976046479984837/50000000000000000000 : ℝ)^64 ≤ (5051991582991181/5000000000000000 : ℝ)^267 := by
      have hnat : (52186976046479984837 : ℕ)^64*5000000000000000^267 ≤ 5051991582991181^267*50000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        52186976046479984837 50000000000000000000 5051991582991181 5000000000000000 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5051991582991181/5000000000000000 : ℝ)) (X := (52186976046479984837/50000000000000000000 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(0 : ℝ) ≤ ((1 : ℝ)+2*(51991582991181/4000000000000000 : ℝ)*(0 : ℝ))^(267/64 : ℝ) := by
    rw [show (1 : ℝ)+2*(51991582991181/4000000000000000 : ℝ)*(0 : ℝ)=(1 : ℝ) by norm_num, show 1+2*(0 : ℝ)=(1 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(2186976046479984837/100000000000000000000 : ℝ)+(0 : ℝ) ≤ ((1 : ℝ)+(51991582991181/4000000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ)))^(267/64 : ℝ) := by
    rw [show (1 : ℝ)+(51991582991181/4000000000000000 : ℝ)*((2/5 : ℝ)+(0 : ℝ))=(10051991582991181/10000000000000000 : ℝ) by norm_num, show 1+(2186976046479984837/100000000000000000000 : ℝ)+(0 : ℝ)=(102186976046479984837/100000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(2186976046479984837/100000000000000000000 : ℝ) ≤ ((1 : ℝ)+2*(51991582991181/4000000000000000 : ℝ)*(2/5 : ℝ))^(267/64 : ℝ) := by
    rw [show (1 : ℝ)+2*(51991582991181/4000000000000000 : ℝ)*(2/5 : ℝ)=(5051991582991181/5000000000000000 : ℝ) by norm_num, show 1+2*(2186976046479984837/100000000000000000000 : ℝ)=(52186976046479984837/50000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (1 : ℝ)*(X 1 0+X 2 0)+(51991582991181/4000000000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (51991582991181/4000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (1 : ℝ)*(X 0 1+X 2 1)+(51991582991181/4000000000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (51991582991181/4000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (1 : ℝ)*(X 0 2+X 1 2)+(51991582991181/4000000000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (0 : ℝ)) (hi := (2/5 : ℝ)) (c := (1 : ℝ)) (alpha := (51991582991181/4000000000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-456603733/2500000000 : ℝ)*X 0 0+(150238411/250000000 : ℝ)*X 0 1+(2401971433/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2752531499/5000000000 : ℝ)*X 1 0+(-251312633/1000000000 : ℝ)*X 1 1+(4803942827/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((5505062283/10000000000 : ℝ)*X 2 0+(4803943379/10000000000 : ℝ)*X 2 1+(-314140821/1250000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((4183121193/10000000000 : ℝ)*X 0 0+(1554066613/5000000000 : ℝ)*X 0 1+(5605810041/10000000000 : ℝ)*X 0 2+(4183121193/10000000000 : ℝ)*X 1 0+(1554066613/5000000000 : ℝ)*X 1 1+(5605810041/10000000000 : ℝ)*X 1 2+(4183121193/10000000000 : ℝ)*X 2 0+(1554066613/5000000000 : ℝ)*X 2 1+(5605810041/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s0_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-915512887/5000000000 : ℝ)*X 0 0+(4835022639/10000000000 : ℝ)*X 0 1+(5977348631/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s0_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((2588347763/5000000000 : ℝ)*X 1 0+(-669860693/5000000000 : ℝ)*X 1 1+(5977348533/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s0_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((20221467/39062500 : ℝ)*X 2 0+(5977348587/10000000000 : ℝ)*X 2 1+(-669860629/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s0_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((524084113/1250000000 : ℝ)*X 0 0+(2770710669/5000000000 : ℝ)*X 0 1+(1587408707/5000000000 : ℝ)*X 0 2+(524084113/1250000000 : ℝ)*X 1 0+(2770710669/5000000000 : ℝ)*X 1 1+(1587408707/5000000000 : ℝ)*X 1 2+(524084113/1250000000 : ℝ)*X 2 0+(2770710669/5000000000 : ℝ)*X 2 1+(1587408707/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s0_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (69241508722946282202189/10000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (97813791/100000000000000 : ℝ)*(base1) + (439228973/25000000000000 : ℝ)*(base19) + (1649183143/100000000000000 : ℝ)*(base23) + (233614123/100000000000000 : ℝ)*(upper3) + (138601461/100000000000000 : ℝ)*(upper5) + (153731941885077/25000000000000 : ℝ)*(major0) + (153731941885077/25000000000000 : ℝ)*(major1) + (153731941885077/25000000000000 : ℝ)*(major2) + (20736817817623/2500000000000 : ℝ)*(sp0) + (51842263687251/6250000000000 : ℝ)*(sp1) + (165895265345753/20000000000000 : ℝ)*(sp2) + (50046809267189/12500000000000 : ℝ)*(sp3) + (5361020779/100000000000000 : ℝ)*(sp4) + (2756412367/100000000000000 : ℝ)*(sp7) + (40037732836367/10000000000000 : ℝ)*(f.failure) + (207369493977977/25000000000000 : ℝ)*(f.sum) + (49387796605937/50000000000000000000000000000 : ℝ)*base65 + (807035272605937/100000000000000000000000000000 : ℝ)*base67 + (333689286605937/100000000000000000000000000000 : ℝ)*base69 + (134720251305937/100000000000000000000000000000 : ℝ)*base71 + (315993432605937/50000000000000000000000000000 : ℝ)*base73 + (324741990305937/100000000000000000000000000000 : ℝ)*base75 + (476554798605937/100000000000000000000000000000 : ℝ)*base77 + (95854362794063/100000000000000000000000000000 : ℝ)*base80 + (162831986005937/50000000000000000000000000000 : ℝ)*base81 + (569449/50000000000000000000 : ℝ)*base90 + (569449/50000000000000000000 : ℝ)*base92 + (569449/50000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (79225226177121706979763/25000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (380372773/50000000000000 : ℝ)*(base19) + (77427787/10000000000000 : ℝ)*(base23) + (10951771/100000000000000 : ℝ)*(base32) + (100634121/100000000000000 : ℝ)*(upper3) + (8294867/10000000000000 : ℝ)*(upper5) + (81122081098459/12500000000000 : ℝ)*(major0) + (81122081098459/12500000000000 : ℝ)*(major1) + (81122081098459/12500000000000 : ℝ)*(major2) + (1677240103/100000000000000 : ℝ)*(sp1) + (18212663/1000000000000 : ℝ)*(sp2) + (109425844443841/12500000000000 : ℝ)*(sp4) + (875404317565079/100000000000000 : ℝ)*(sp5) + (437702080003279/50000000000000 : ℝ)*(sp6) + (211273212719603/50000000000000 : ℝ)*(sp7) + (422546436390977/100000000000000 : ℝ)*(f.failure) + (109425844443841/12500000000000 : ℝ)*(f.sum) + (22437879109921/25000000000000000000000000000 : ℝ)*base66 + (518051309921/50000000000000000000000000000 : ℝ)*base68 + (373188057090079/50000000000000000000000000000 : ℝ)*base69 + (208856411090079/50000000000000000000000000000 : ℝ)*base71 + (48009763909921/25000000000000000000000000000 : ℝ)*base74 + (3467211090079/50000000000000000000000000000 : ℝ)*base75 + (55944032690079/50000000000000000000000000000 : ℝ)*base77 + (206485445990079/50000000000000000000000000000 : ℝ)*base79 + (129085766690079/25000000000000000000000000000 : ℝ)*base81 + (1602119/500000000000000000000 : ℝ)*base90 + (1602119/500000000000000000000 : ℝ)*base92 + (1602119/500000000000000000000 : ℝ)*base94 + hcertificate_margin
theorem rectangle_w1313_s0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7679353/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (597/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (27081/100000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1313_s0 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1313_s1_0 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-125963973/625000000 : ℝ)*x 0 + (1131078127/2000000000 : ℝ)*x 1 + (2518535367/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (125963973/625000000 : ℝ)^4273 ≤ (3041310531753/25000000000000 : ℝ)^3249 := by
    have hnat : (125963973 : ℕ)^4273*25000000000000^3249 ≤ 3041310531753^3249*625000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      125963973 625000000 3041310531753 25000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1131078127/2000000000 : ℝ)^4273 ≤ (23627364848671/50000000000000 : ℝ)^3249 := by
    have hnat : (1131078127 : ℕ)^4273*50000000000000^3249 ≤ 23627364848671^3249*2000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1131078127 2000000000 23627364848671 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2518535367/5000000000 : ℝ)^4273 ≤ (20290014078421/50000000000000 : ℝ)^3249 := by
    have hnat : (2518535367 : ℕ)^4273*50000000000000^3249 ≤ 20290014078421^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2518535367 5000000000 20290014078421 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-125963973/625000000 : ℝ), (1131078127/2000000000 : ℝ), (2518535367/5000000000 : ℝ)] ![(3041310531753/25000000000000 : ℝ), (23627364848671/50000000000000 : ℝ), (20290014078421/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-125963973/625000000 : ℝ)|^4273 ≤ (3041310531753/25000000000000 : ℝ)^3249
        have hw : |(-125963973/625000000 : ℝ)|=(125963973/625000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1131078127/2000000000 : ℝ)|^4273 ≤ (23627364848671/50000000000000 : ℝ)^3249
        have hw : |(1131078127/2000000000 : ℝ)|=(1131078127/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2518535367/5000000000 : ℝ)|^4273 ≤ (20290014078421/50000000000000 : ℝ)^3249
        have hw : |(2518535367/5000000000 : ℝ)|=(2518535367/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s1_1 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2704379783/5000000000 : ℝ)*x 0 + (-586552009/2500000000 : ℝ)*x 1 + (503707071/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2704379783/5000000000 : ℝ)^4273 ≤ (44563267821463/100000000000000 : ℝ)^3249 := by
    have hnat : (2704379783 : ℕ)^4273*100000000000000^3249 ≤ 44563267821463^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2704379783 5000000000 44563267821463 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (586552009/2500000000 : ℝ)^4273 ≤ (2971340850373/20000000000000 : ℝ)^3249 := by
    have hnat : (586552009 : ℕ)^4273*20000000000000^3249 ≤ 2971340850373^3249*2500000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      586552009 2500000000 2971340850373 20000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (503707071/1000000000 : ℝ)^4273 ≤ (5072503487819/12500000000000 : ℝ)^3249 := by
    have hnat : (503707071 : ℕ)^4273*12500000000000^3249 ≤ 5072503487819^3249*1000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      503707071 1000000000 5072503487819 12500000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2704379783/5000000000 : ℝ), (-586552009/2500000000 : ℝ), (503707071/1000000000 : ℝ)] ![(44563267821463/100000000000000 : ℝ), (2971340850373/20000000000000 : ℝ), (5072503487819/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2704379783/5000000000 : ℝ)|^4273 ≤ (44563267821463/100000000000000 : ℝ)^3249
        have hw : |(2704379783/5000000000 : ℝ)|=(2704379783/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-586552009/2500000000 : ℝ)|^4273 ≤ (2971340850373/20000000000000 : ℝ)^3249
        have hw : |(-586552009/2500000000 : ℝ)|=(586552009/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(503707071/1000000000 : ℝ)|^4273 ≤ (5072503487819/12500000000000 : ℝ)^3249
        have hw : |(503707071/1000000000 : ℝ)|=(503707071/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s1_2 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2704379807/5000000000 : ℝ)*x 0 + (251853523/500000000 : ℝ)*x 1 + (-586552073/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2704379807/5000000000 : ℝ)^4273 ≤ (44563268341583/100000000000000 : ℝ)^3249 := by
    have hnat : (2704379807 : ℕ)^4273*100000000000000^3249 ≤ 44563268341583^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2704379807 5000000000 44563268341583 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (251853523/500000000 : ℝ)^4273 ≤ (40580025253701/100000000000000 : ℝ)^3249 := by
    have hnat : (251853523 : ℕ)^4273*100000000000000^3249 ≤ 40580025253701^3249*500000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      251853523 500000000 40580025253701 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (586552073/2500000000 : ℝ)^4273 ≤ (594268255353/4000000000000 : ℝ)^3249 := by
    have hnat : (586552073 : ℕ)^4273*4000000000000^3249 ≤ 594268255353^3249*2500000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      586552073 2500000000 594268255353 4000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2704379807/5000000000 : ℝ), (251853523/500000000 : ℝ), (-586552073/2500000000 : ℝ)] ![(44563268341583/100000000000000 : ℝ), (40580025253701/100000000000000 : ℝ), (594268255353/4000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2704379807/5000000000 : ℝ)|^4273 ≤ (44563268341583/100000000000000 : ℝ)^3249
        have hw : |(2704379807/5000000000 : ℝ)|=(2704379807/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(251853523/500000000 : ℝ)|^4273 ≤ (40580025253701/100000000000000 : ℝ)^3249
        have hw : |(251853523/500000000 : ℝ)|=(251853523/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-586552073/2500000000 : ℝ)|^4273 ≤ (594268255353/4000000000000 : ℝ)^3249
        have hw : |(-586552073/2500000000 : ℝ)|=(586552073/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s1_3 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2148725173/5000000000 : ℝ)*x 0 + (3701750459/10000000000 : ℝ)*x 1 + (4982749563/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2148725173/5000000000 : ℝ)^4273 ≤ (32931272007861/100000000000000 : ℝ)^3249 := by
    have hnat : (2148725173 : ℕ)^4273*100000000000000^3249 ≤ 32931272007861^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2148725173 5000000000 32931272007861 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3701750459/10000000000 : ℝ)^4273 ≤ (3382909244311/12500000000000 : ℝ)^3249 := by
    have hnat : (3701750459 : ℕ)^4273*12500000000000^3249 ≤ 3382909244311^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3701750459 10000000000 3382909244311 12500000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4982749563/10000000000 : ℝ)^4273 ≤ (5000681751987/12500000000000 : ℝ)^3249 := by
    have hnat : (4982749563 : ℕ)^4273*12500000000000^3249 ≤ 5000681751987^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4982749563 10000000000 5000681751987 12500000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2148725173/5000000000 : ℝ), (3701750459/10000000000 : ℝ), (4982749563/10000000000 : ℝ)] ![(32931272007861/100000000000000 : ℝ), (3382909244311/12500000000000 : ℝ), (5000681751987/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2148725173/5000000000 : ℝ)|^4273 ≤ (32931272007861/100000000000000 : ℝ)^3249
        have hw : |(2148725173/5000000000 : ℝ)|=(2148725173/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3701750459/10000000000 : ℝ)|^4273 ≤ (3382909244311/12500000000000 : ℝ)^3249
        have hw : |(3701750459/10000000000 : ℝ)|=(3701750459/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4982749563/10000000000 : ℝ)|^4273 ≤ (5000681751987/12500000000000 : ℝ)^3249
        have hw : |(4982749563/10000000000 : ℝ)|=(4982749563/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s1_4 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-2016016279/10000000000 : ℝ)*x 0 + (5045003383/10000000000 : ℝ)*x 1 + (2823655171/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2016016279/10000000000 : ℝ)^4273 ≤ (2433989514439/20000000000000 : ℝ)^3249 := by
    have hnat : (2016016279 : ℕ)^4273*20000000000000^3249 ≤ 2433989514439^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2016016279 10000000000 2433989514439 20000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5045003383/10000000000 : ℝ)^4273 ≤ (20332049310361/50000000000000 : ℝ)^3249 := by
    have hnat : (5045003383 : ℕ)^4273*50000000000000^3249 ≤ 20332049310361^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5045003383 10000000000 20332049310361 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2823655171/5000000000 : ℝ)^4273 ≤ (5895744223277/12500000000000 : ℝ)^3249 := by
    have hnat : (2823655171 : ℕ)^4273*12500000000000^3249 ≤ 5895744223277^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2823655171 5000000000 5895744223277 12500000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2016016279/10000000000 : ℝ), (5045003383/10000000000 : ℝ), (2823655171/5000000000 : ℝ)] ![(2433989514439/20000000000000 : ℝ), (20332049310361/50000000000000 : ℝ), (5895744223277/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2016016279/10000000000 : ℝ)|^4273 ≤ (2433989514439/20000000000000 : ℝ)^3249
        have hw : |(-2016016279/10000000000 : ℝ)|=(2016016279/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5045003383/10000000000 : ℝ)|^4273 ≤ (20332049310361/50000000000000 : ℝ)^3249
        have hw : |(5045003383/10000000000 : ℝ)|=(5045003383/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2823655171/5000000000 : ℝ)|^4273 ≤ (5895744223277/12500000000000 : ℝ)^3249
        have hw : |(2823655171/5000000000 : ℝ)|=(2823655171/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s1_5 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (656088887/1250000000 : ℝ)*x 0 + (-1735968547/10000000000 : ℝ)*x 1 + (1129462009/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (656088887/1250000000 : ℝ)^4273 ≤ (42837150733087/100000000000000 : ℝ)^3249 := by
    have hnat : (656088887 : ℕ)^4273*100000000000000^3249 ≤ 42837150733087^3249*1250000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      656088887 1250000000 42837150733087 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1735968547/10000000000 : ℝ)^4273 ≤ (124961233993/1250000000000 : ℝ)^3249 := by
    have hnat : (1735968547 : ℕ)^4273*1250000000000^3249 ≤ 124961233993^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1735968547 10000000000 124961233993 1250000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1129462009/2000000000 : ℝ)^4273 ≤ (5895743815487/12500000000000 : ℝ)^3249 := by
    have hnat : (1129462009 : ℕ)^4273*12500000000000^3249 ≤ 5895743815487^3249*2000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1129462009 2000000000 5895743815487 12500000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(656088887/1250000000 : ℝ), (-1735968547/10000000000 : ℝ), (1129462009/2000000000 : ℝ)] ![(42837150733087/100000000000000 : ℝ), (124961233993/1250000000000 : ℝ), (5895743815487/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(656088887/1250000000 : ℝ)|^4273 ≤ (42837150733087/100000000000000 : ℝ)^3249
        have hw : |(656088887/1250000000 : ℝ)|=(656088887/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1735968547/10000000000 : ℝ)|^4273 ≤ (124961233993/1250000000000 : ℝ)^3249
        have hw : |(-1735968547/10000000000 : ℝ)|=(1735968547/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1129462009/2000000000 : ℝ)|^4273 ≤ (5895743815487/12500000000000 : ℝ)^3249
        have hw : |(1129462009/2000000000 : ℝ)|=(1129462009/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s1_6 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1049742203/2000000000 : ℝ)*x 0 + (2823654947/5000000000 : ℝ)*x 1 + (-1735968881/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1049742203/2000000000 : ℝ)^4273 ≤ (21418574931827/50000000000000 : ℝ)^3249 := by
    have hnat : (1049742203 : ℕ)^4273*50000000000000^3249 ≤ 21418574931827^3249*2000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1049742203 2000000000 21418574931827 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2823654947/5000000000 : ℝ)^4273 ≤ (1886637954611/4000000000000 : ℝ)^3249 := by
    have hnat : (2823654947 : ℕ)^4273*4000000000000^3249 ≤ 1886637954611^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2823654947 5000000000 1886637954611 4000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1735968881/10000000000 : ℝ)^4273 ≤ (1249612656131/12500000000000 : ℝ)^3249 := by
    have hnat : (1735968881 : ℕ)^4273*12500000000000^3249 ≤ 1249612656131^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1735968881 10000000000 1249612656131 12500000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1049742203/2000000000 : ℝ), (2823654947/5000000000 : ℝ), (-1735968881/10000000000 : ℝ)] ![(21418574931827/50000000000000 : ℝ), (1886637954611/4000000000000 : ℝ), (1249612656131/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1049742203/2000000000 : ℝ)|^4273 ≤ (21418574931827/50000000000000 : ℝ)^3249
        have hw : |(1049742203/2000000000 : ℝ)|=(1049742203/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2823654947/5000000000 : ℝ)|^4273 ≤ (1886637954611/4000000000000 : ℝ)^3249
        have hw : |(2823654947/5000000000 : ℝ)|=(2823654947/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1735968881/10000000000 : ℝ)|^4273 ≤ (1249612656131/12500000000000 : ℝ)^3249
        have hw : |(-1735968881/10000000000 : ℝ)|=(1735968881/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s1_7 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4298677673/10000000000 : ℝ)*x 0 + (155197327/312500000 : ℝ)*x 1 + (3718491507/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4298677673/10000000000 : ℝ)^4273 ≤ (1647182087509/5000000000000 : ℝ)^3249 := by
    have hnat : (4298677673 : ℕ)^4273*5000000000000^3249 ≤ 1647182087509^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4298677673 10000000000 1647182087509 5000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (155197327/312500000 : ℝ)^4273 ≤ (39832001868421/100000000000000 : ℝ)^3249 := by
    have hnat : (155197327 : ℕ)^4273*100000000000000^3249 ≤ 39832001868421^3249*312500000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      155197327 312500000 39832001868421 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3718491507/10000000000 : ℝ)^4273 ≤ (27224356358663/100000000000000 : ℝ)^3249 := by
    have hnat : (3718491507 : ℕ)^4273*100000000000000^3249 ≤ 27224356358663^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3718491507 10000000000 27224356358663 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4298677673/10000000000 : ℝ), (155197327/312500000 : ℝ), (3718491507/10000000000 : ℝ)] ![(1647182087509/5000000000000 : ℝ), (39832001868421/100000000000000 : ℝ), (27224356358663/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4298677673/10000000000 : ℝ)|^4273 ≤ (1647182087509/5000000000000 : ℝ)^3249
        have hw : |(4298677673/10000000000 : ℝ)|=(4298677673/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(155197327/312500000 : ℝ)|^4273 ≤ (39832001868421/100000000000000 : ℝ)^3249
        have hw : |(155197327/312500000 : ℝ)|=(155197327/312500000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(3718491507/10000000000 : ℝ)|^4273 ≤ (27224356358663/100000000000000 : ℝ)^3249
        have hw : |(3718491507/10000000000 : ℝ)|=(3718491507/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1313_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7679353/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (27081/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (597/50000 : ℝ)*pair X i i ≤ pair X i h) :
    (1323/20000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (4921/25000 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (27081/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (597/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (27081/100000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (597/50000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (27081/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (597/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (27081/100000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (597/50000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (27081/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (597/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (27081/100000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (597/50000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (597/50000 : ℝ) ^ (267/64 : ℝ) ≤ (474758151453/50000000000000000000 : ℝ) := by
    have hpowers : (597/50000 : ℝ)^267 ≤ (474758151453/50000000000000000000 : ℝ)^64 := by
      have hnat : (597 : ℕ)^267*50000000000000000000^64 ≤ 474758151453^64*50000^267 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        597 50000 474758151453 50000000000000000000 267 64 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (597/50000 : ℝ)) (X := (474758151453/50000000000000000000 : ℝ)) (by norm_num) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hpowhi : (27081/100000 : ℝ) ^ (267/64 : ℝ) ≤ (42968286343610309/10000000000000000000 : ℝ) := by
    have hpowers : (27081/100000 : ℝ)^267 ≤ (42968286343610309/10000000000000000000 : ℝ)^64 := by
      have hnat : (27081 : ℕ)^267*10000000000000000000^64 ≤ 42968286343610309^64*100000^267 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        27081 100000 42968286343610309 10000000000000000000 267 64 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (27081/100000 : ℝ)) (X := (42968286343610309/10000000000000000000 : ℝ)) (by norm_num) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner00 : (25000000474758151453/25000000000000000000 : ℝ) ≤ (10000000045519883/10000000000000000 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (25000000474758151453/25000000000000000000 : ℝ)^64 ≤ (10000000045519883/10000000000000000 : ℝ)^267 := by
      have hnat : (25000000474758151453 : ℕ)^64*10000000000000000^267 ≤ 10000000045519883^267*25000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25000000474758151453 25000000000000000000 10000000045519883 10000000000000000 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000000045519883/10000000000000000 : ℝ)) (X := (25000000474758151453/25000000000000000000 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner10 : (25107420953238101499/25000000000000000000 : ℝ) ≤ (5005141377841049/5000000000000000 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (25107420953238101499/25000000000000000000 : ℝ)^64 ≤ (5005141377841049/5000000000000000 : ℝ)^267 := by
      have hnat : (25107420953238101499 : ℕ)^64*5000000000000000^267 ≤ 5005141377841049^267*25000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25107420953238101499 25000000000000000000 5005141377841049 5000000000000000 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5005141377841049/5000000000000000 : ℝ)) (X := (25107420953238101499/25000000000000000000 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner11 : (5042968286343610309/5000000000000000000 : ℝ) ≤ (10020565465844313/10000000000000000 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (5042968286343610309/5000000000000000000 : ℝ)^64 ≤ (10020565465844313/10000000000000000 : ℝ)^267 := by
      have hnat : (5042968286343610309 : ℕ)^64*10000000000000000^267 ≤ 10020565465844313^267*5000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        5042968286343610309 5000000000000000000 10020565465844313 10000000000000000 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10020565465844313/10000000000000000 : ℝ)) (X := (5042968286343610309/5000000000000000000 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(474758151453/50000000000000000000 : ℝ) ≤ ((86281815355501947267/86290000000000000000 : ℝ)+2*(2056542032443/517740000000000 : ℝ)*(597/50000 : ℝ))^(267/64 : ℝ) := by
    rw [show (86281815355501947267/86290000000000000000 : ℝ)+2*(2056542032443/517740000000000 : ℝ)*(597/50000 : ℝ)=(10000000045519883/10000000000000000 : ℝ) by norm_num, show 1+2*(474758151453/50000000000000000000 : ℝ)=(25000000474758151453/25000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(42968286343610309/10000000000000000000 : ℝ)+(474758151453/50000000000000000000 : ℝ) ≤ ((86281815355501947267/86290000000000000000 : ℝ)+(2056542032443/517740000000000 : ℝ)*((27081/100000 : ℝ)+(597/50000 : ℝ)))^(267/64 : ℝ) := by
    rw [show (86281815355501947267/86290000000000000000 : ℝ)+(2056542032443/517740000000000 : ℝ)*((27081/100000 : ℝ)+(597/50000 : ℝ))=(5005141377841049/5000000000000000 : ℝ) by norm_num, show 1+(42968286343610309/10000000000000000000 : ℝ)+(474758151453/50000000000000000000 : ℝ)=(25107420953238101499/25000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(42968286343610309/10000000000000000000 : ℝ) ≤ ((86281815355501947267/86290000000000000000 : ℝ)+2*(2056542032443/517740000000000 : ℝ)*(27081/100000 : ℝ))^(267/64 : ℝ) := by
    rw [show (86281815355501947267/86290000000000000000 : ℝ)+2*(2056542032443/517740000000000 : ℝ)*(27081/100000 : ℝ)=(10020565465844313/10000000000000000 : ℝ) by norm_num, show 1+2*(42968286343610309/10000000000000000000 : ℝ)=(5042968286343610309/5000000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (86281815355501947267/86290000000000000000 : ℝ)*(X 1 0+X 2 0)+(2056542032443/517740000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (597/50000 : ℝ)) (hi := (27081/100000 : ℝ)) (c := (86281815355501947267/86290000000000000000 : ℝ)) (alpha := (2056542032443/517740000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (86281815355501947267/86290000000000000000 : ℝ)*(X 0 1+X 2 1)+(2056542032443/517740000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (597/50000 : ℝ)) (hi := (27081/100000 : ℝ)) (c := (86281815355501947267/86290000000000000000 : ℝ)) (alpha := (2056542032443/517740000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (86281815355501947267/86290000000000000000 : ℝ)*(X 0 2+X 1 2)+(2056542032443/517740000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (597/50000 : ℝ)) (hi := (27081/100000 : ℝ)) (c := (86281815355501947267/86290000000000000000 : ℝ)) (alpha := (2056542032443/517740000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-125963973/625000000 : ℝ)*X 0 0+(1131078127/2000000000 : ℝ)*X 0 1+(2518535367/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((2704379783/5000000000 : ℝ)*X 1 0+(-586552009/2500000000 : ℝ)*X 1 1+(503707071/1000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((2704379807/5000000000 : ℝ)*X 2 0+(251853523/500000000 : ℝ)*X 2 1+(-586552073/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2148725173/5000000000 : ℝ)*X 0 0+(3701750459/10000000000 : ℝ)*X 0 1+(4982749563/10000000000 : ℝ)*X 0 2+(2148725173/5000000000 : ℝ)*X 1 0+(3701750459/10000000000 : ℝ)*X 1 1+(4982749563/10000000000 : ℝ)*X 1 2+(2148725173/5000000000 : ℝ)*X 2 0+(3701750459/10000000000 : ℝ)*X 2 1+(4982749563/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s1_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-2016016279/10000000000 : ℝ)*X 0 0+(5045003383/10000000000 : ℝ)*X 0 1+(2823655171/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s1_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((656088887/1250000000 : ℝ)*X 1 0+(-1735968547/10000000000 : ℝ)*X 1 1+(1129462009/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s1_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1049742203/2000000000 : ℝ)*X 2 0+(2823654947/5000000000 : ℝ)*X 2 1+(-1735968881/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s1_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4298677673/10000000000 : ℝ)*X 0 0+(155197327/312500000 : ℝ)*X 0 1+(3718491507/10000000000 : ℝ)*X 0 2+(4298677673/10000000000 : ℝ)*X 1 0+(155197327/312500000 : ℝ)*X 1 1+(3718491507/10000000000 : ℝ)*X 1 2+(4298677673/10000000000 : ℝ)*X 2 0+(155197327/312500000 : ℝ)*X 2 1+(3718491507/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s1_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (4990180196685496248063418103/1078625000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (5823571/10000000000000 : ℝ)*(base1) + (28498733/4000000000000 : ℝ)*(base19) + (726820969/100000000000000 : ℝ)*(base23) + (148774991/100000000000000 : ℝ)*(upper3) + (25467179/50000000000000 : ℝ)*(upper5) + (299742071907703/25000000000000 : ℝ)*(major0) + (299742071907703/25000000000000 : ℝ)*(major1) + (299742071907703/25000000000000 : ℝ)*(major2) + (1617289589770347/100000000000000 : ℝ)*(sp0) + (323458326224347/20000000000000 : ℝ)*(sp1) + (1617291616769091/100000000000000 : ℝ)*(sp2) + (390321043307187/50000000000000 : ℝ)*(sp3) + (2812055423/100000000000000 : ℝ)*(sp4) + (193260723/10000000000000 : ℝ)*(sp7) + (156128815491463/20000000000000 : ℝ)*(f.failure) + (80864617179503/5000000000000 : ℝ)*(f.sum) + (93487317176869/25887000000000000000000000000 : ℝ)*base65 + (12127882573110793103/6471750000000000000000000000000000 : ℝ)*base67 + (1161563502902206897/6471750000000000000000000000000000 : ℝ)*base70 + (11685875902031206897/6471750000000000000000000000000000 : ℝ)*base72 + (54321691539677/12943500000000000000000000000 : ℝ)*base73 + (17813845364172706897/6471750000000000000000000000000000 : ℝ)*base76 + (7260017781126793103/6471750000000000000000000000000000 : ℝ)*base77 + (16827733322844706897/6471750000000000000000000000000000 : ℝ)*base80 + (28279800511129/6471750000000000000000000000 : ℝ)*base81 + (863439/100000000000000000000 : ℝ)*base89 + (863439/100000000000000000000 : ℝ)*base91 + (863439/100000000000000000000 : ℝ)*base93 + (1/100000000000000 : ℝ)*base96 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (5693301938059271676342299543/539312500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (43188733/100000000000000 : ℝ)*(base1) + (2042419433/100000000000000 : ℝ)*(base19) + (197464839/10000000000000 : ℝ)*(base23) + (105387193/50000000000000 : ℝ)*(upper3) + (34389113/12500000000000 : ℝ)*(upper5) + (153854954857381/12500000000000 : ℝ)*(major0) + (153854954857381/12500000000000 : ℝ)*(major1) + (153854954857381/12500000000000 : ℝ)*(major2) + (4953196191/50000000000000 : ℝ)*(sp1) + (4262065187/50000000000000 : ℝ)*(sp2) + (830141782874723/50000000000000 : ℝ)*(sp4) + (1660271573748897/100000000000000 : ℝ)*(sp5) + (415068255945487/25000000000000 : ℝ)*(sp6) + (801395360082251/100000000000000 : ℝ)*(sp7) + (100174425408873/12500000000000 : ℝ)*(f.failure) + (207535440320089/12500000000000 : ℝ)*(f.sum) + (21385188914479/25887000000000000000000000000 : ℝ)*base66 + (39242653279072066819/3235875000000000000000000000000000 : ℝ)*base68 + (8742455612910691819/3235875000000000000000000000000000 : ℝ)*base70 + (12922741628941441819/3235875000000000000000000000000000 : ℝ)*base72 + (100066228975747/25887000000000000000000000000 : ℝ)*base74 + (9061289784037066819/3235875000000000000000000000000000 : ℝ)*base76 + (13226867062301941819/3235875000000000000000000000000000 : ℝ)*base78 + (33750628292079316819/3235875000000000000000000000000000 : ℝ)*base80 + (2082143565557/25887000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base83 + (99169/62500000000000000000 : ℝ)*base89 + (99169/62500000000000000000 : ℝ)*base91 + (99169/62500000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1313_s1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7679353/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (27081/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (597/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1323/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (4921/25000 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1313_s1 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle HlawkaSchatten.DiagonalCutoff6
theorem support_rectangle_w1313_s2_0 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-205816063/1000000000 : ℝ)*x 0 + (5487960749/10000000000 : ℝ)*x 1 + (2588585349/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (205816063/1000000000 : ℝ)^4273 ≤ (12505637902661/100000000000000 : ℝ)^3249 := by
    have hnat : (205816063 : ℕ)^4273*100000000000000^3249 ≤ 12505637902661^3249*1000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      205816063 1000000000 12505637902661 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5487960749/10000000000 : ℝ)^4273 ≤ (9084690574593/20000000000000 : ℝ)^3249 := by
    have hnat : (5487960749 : ℕ)^4273*20000000000000^3249 ≤ 9084690574593^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5487960749 10000000000 9084690574593 20000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2588585349/5000000000 : ℝ)^4273 ≤ (21035454606809/50000000000000 : ℝ)^3249 := by
    have hnat : (2588585349 : ℕ)^4273*50000000000000^3249 ≤ 21035454606809^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2588585349 5000000000 21035454606809 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-205816063/1000000000 : ℝ), (5487960749/10000000000 : ℝ), (2588585349/5000000000 : ℝ)] ![(12505637902661/100000000000000 : ℝ), (9084690574593/20000000000000 : ℝ), (21035454606809/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-205816063/1000000000 : ℝ)|^4273 ≤ (12505637902661/100000000000000 : ℝ)^3249
        have hw : |(-205816063/1000000000 : ℝ)|=(205816063/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5487960749/10000000000 : ℝ)|^4273 ≤ (9084690574593/20000000000000 : ℝ)^3249
        have hw : |(5487960749/10000000000 : ℝ)|=(5487960749/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2588585349/5000000000 : ℝ)|^4273 ≤ (21035454606809/50000000000000 : ℝ)^3249
        have hw : |(2588585349/5000000000 : ℝ)|=(2588585349/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s2_1 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (5368033613/10000000000 : ℝ)*x 0 + (-1109507139/5000000000 : ℝ)*x 1 + (2588585147/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5368033613/10000000000 : ℝ)^4273 ≤ (2206124624837/5000000000000 : ℝ)^3249 := by
    have hnat : (5368033613 : ℕ)^4273*5000000000000^3249 ≤ 2206124624837^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5368033613 10000000000 2206124624837 5000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1109507139/5000000000 : ℝ)^4273 ≤ (862912662463/6250000000000 : ℝ)^3249 := by
    have hnat : (1109507139 : ℕ)^4273*6250000000000^3249 ≤ 862912662463^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1109507139 5000000000 862912662463 6250000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2588585147/5000000000 : ℝ)^4273 ≤ (42070904895903/100000000000000 : ℝ)^3249 := by
    have hnat : (2588585147 : ℕ)^4273*100000000000000^3249 ≤ 42070904895903^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2588585147 5000000000 42070904895903 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5368033613/10000000000 : ℝ), (-1109507139/5000000000 : ℝ), (2588585147/5000000000 : ℝ)] ![(2206124624837/5000000000000 : ℝ), (862912662463/6250000000000 : ℝ), (42070904895903/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5368033613/10000000000 : ℝ)|^4273 ≤ (2206124624837/5000000000000 : ℝ)^3249
        have hw : |(5368033613/10000000000 : ℝ)|=(5368033613/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1109507139/5000000000 : ℝ)|^4273 ≤ (862912662463/6250000000000 : ℝ)^3249
        have hw : |(-1109507139/5000000000 : ℝ)|=(1109507139/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2588585147/5000000000 : ℝ)|^4273 ≤ (42070904895903/100000000000000 : ℝ)^3249
        have hw : |(2588585147/5000000000 : ℝ)|=(2588585147/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s2_2 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (671004129/1250000000 : ℝ)*x 0 + (5177170847/10000000000 : ℝ)*x 1 + (-2219014323/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (671004129/1250000000 : ℝ)^4273 ≤ (44122486216097/100000000000000 : ℝ)^3249 := by
    have hnat : (671004129 : ℕ)^4273*100000000000000^3249 ≤ 44122486216097^3249*1250000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      671004129 1250000000 44122486216097 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5177170847/10000000000 : ℝ)^4273 ≤ (21035455403021/50000000000000 : ℝ)^3249 := by
    have hnat : (5177170847 : ℕ)^4273*50000000000000^3249 ≤ 21035455403021^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5177170847 10000000000 21035455403021 50000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2219014323/10000000000 : ℝ)^4273 ≤ (13806602967641/100000000000000 : ℝ)^3249 := by
    have hnat : (2219014323 : ℕ)^4273*100000000000000^3249 ≤ 13806602967641^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2219014323 10000000000 13806602967641 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(671004129/1250000000 : ℝ), (5177170847/10000000000 : ℝ), (-2219014323/10000000000 : ℝ)] ![(44122486216097/100000000000000 : ℝ), (21035455403021/50000000000000 : ℝ), (13806602967641/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(671004129/1250000000 : ℝ)|^4273 ≤ (44122486216097/100000000000000 : ℝ)^3249
        have hw : |(671004129/1250000000 : ℝ)|=(671004129/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5177170847/10000000000 : ℝ)|^4273 ≤ (21035455403021/50000000000000 : ℝ)^3249
        have hw : |(5177170847/10000000000 : ℝ)|=(5177170847/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2219014323/10000000000 : ℝ)|^4273 ≤ (13806602967641/100000000000000 : ℝ)^3249
        have hw : |(-2219014323/10000000000 : ℝ)|=(2219014323/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s2_3 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (2163618889/5000000000 : ℝ)*x 0 + (502074971/1250000000 : ℝ)*x 1 + (4660484449/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2163618889/5000000000 : ℝ)^4273 ≤ (33231801611141/100000000000000 : ℝ)^3249 := by
    have hnat : (2163618889 : ℕ)^4273*100000000000000^3249 ≤ 33231801611141^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2163618889 5000000000 33231801611141 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (502074971/1250000000 : ℝ)^4273 ≤ (30130415177597/100000000000000 : ℝ)^3249 := by
    have hnat : (502074971 : ℕ)^4273*100000000000000^3249 ≤ 30130415177597^3249*1250000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      502074971 1250000000 30130415177597 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (4660484449/10000000000 : ℝ)^4273 ≤ (36637783191973/100000000000000 : ℝ)^3249 := by
    have hnat : (4660484449 : ℕ)^4273*100000000000000^3249 ≤ 36637783191973^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4660484449 10000000000 36637783191973 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2163618889/5000000000 : ℝ), (502074971/1250000000 : ℝ), (4660484449/10000000000 : ℝ)] ![(33231801611141/100000000000000 : ℝ), (30130415177597/100000000000000 : ℝ), (36637783191973/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2163618889/5000000000 : ℝ)|^4273 ≤ (33231801611141/100000000000000 : ℝ)^3249
        have hw : |(2163618889/5000000000 : ℝ)|=(2163618889/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(502074971/1250000000 : ℝ)|^4273 ≤ (30130415177597/100000000000000 : ℝ)^3249
        have hw : |(502074971/1250000000 : ℝ)|=(502074971/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(4660484449/10000000000 : ℝ)|^4273 ≤ (36637783191973/100000000000000 : ℝ)^3249
        have hw : |(4660484449/10000000000 : ℝ)|=(4660484449/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s2_4 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (-41164709/200000000 : ℝ)*x 0 + (5179184137/10000000000 : ℝ)*x 1 + (5485928801/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (41164709/200000000 : ℝ)^4273 ≤ (781639737787/6250000000000 : ℝ)^3249 := by
    have hnat : (41164709 : ℕ)^4273*6250000000000^3249 ≤ 781639737787^3249*200000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      41164709 200000000 781639737787 6250000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5179184137/10000000000 : ℝ)^4273 ≤ (131538840583/312500000000 : ℝ)^3249 := by
    have hnat : (5179184137 : ℕ)^4273*312500000000^3249 ≤ 131538840583^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5179184137 10000000000 131538840583 312500000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5485928801/10000000000 : ℝ)^4273 ≤ (45401335192687/100000000000000 : ℝ)^3249 := by
    have hnat : (5485928801 : ℕ)^4273*100000000000000^3249 ≤ 45401335192687^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5485928801 10000000000 45401335192687 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-41164709/200000000 : ℝ), (5179184137/10000000000 : ℝ), (5485928801/10000000000 : ℝ)] ![(781639737787/6250000000000 : ℝ), (131538840583/312500000000 : ℝ), (45401335192687/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-41164709/200000000 : ℝ)|^4273 ≤ (781639737787/6250000000000 : ℝ)^3249
        have hw : |(-41164709/200000000 : ℝ)|=(41164709/200000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(5179184137/10000000000 : ℝ)|^4273 ≤ (131538840583/312500000000 : ℝ)^3249
        have hw : |(5179184137/10000000000 : ℝ)|=(5179184137/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(5485928801/10000000000 : ℝ)|^4273 ≤ (45401335192687/100000000000000 : ℝ)^3249
        have hw : |(5485928801/10000000000 : ℝ)|=(5485928801/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s2_5 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1322046129/2500000000 : ℝ)*x 0 + (-1910255299/10000000000 : ℝ)*x 1 + (2742964443/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1322046129/2500000000 : ℝ)^4273 ≤ (5407668682803/12500000000000 : ℝ)^3249 := by
    have hnat : (1322046129 : ℕ)^4273*12500000000000^3249 ≤ 5407668682803^3249*2500000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1322046129 2500000000 5407668682803 12500000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1910255299/10000000000 : ℝ)^4273 ≤ (11337314395457/100000000000000 : ℝ)^3249 := by
    have hnat : (1910255299 : ℕ)^4273*100000000000000^3249 ≤ 11337314395457^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1910255299 10000000000 11337314395457 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2742964443/5000000000 : ℝ)^4273 ≤ (9080267223571/20000000000000 : ℝ)^3249 := by
    have hnat : (2742964443 : ℕ)^4273*20000000000000^3249 ≤ 9080267223571^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2742964443 5000000000 9080267223571 20000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1322046129/2500000000 : ℝ), (-1910255299/10000000000 : ℝ), (2742964443/5000000000 : ℝ)] ![(5407668682803/12500000000000 : ℝ), (11337314395457/100000000000000 : ℝ), (9080267223571/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1322046129/2500000000 : ℝ)|^4273 ≤ (5407668682803/12500000000000 : ℝ)^3249
        have hw : |(1322046129/2500000000 : ℝ)|=(1322046129/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1910255299/10000000000 : ℝ)|^4273 ≤ (11337314395457/100000000000000 : ℝ)^3249
        have hw : |(-1910255299/10000000000 : ℝ)|=(1910255299/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2742964443/5000000000 : ℝ)|^4273 ≤ (9080267223571/20000000000000 : ℝ)^3249
        have hw : |(2742964443/5000000000 : ℝ)|=(2742964443/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s2_6 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (1322046157/2500000000 : ℝ)*x 0 + (685741101/1250000000 : ℝ)*x 1 + (-955127627/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1322046157/2500000000 : ℝ)^4273 ≤ (8652270133489/20000000000000 : ℝ)^3249 := by
    have hnat : (1322046157 : ℕ)^4273*20000000000000^3249 ≤ 8652270133489^3249*2500000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1322046157 2500000000 8652270133489 20000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (685741101/1250000000 : ℝ)^4273 ≤ (45401335268877/100000000000000 : ℝ)^3249 := by
    have hnat : (685741101 : ℕ)^4273*100000000000000^3249 ≤ 45401335268877^3249*1250000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      685741101 1250000000 45401335268877 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (955127627/5000000000 : ℝ)^4273 ≤ (708582127763/6250000000000 : ℝ)^3249 := by
    have hnat : (955127627 : ℕ)^4273*6250000000000^3249 ≤ 708582127763^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      955127627 5000000000 708582127763 6250000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1322046157/2500000000 : ℝ), (685741101/1250000000 : ℝ), (-955127627/5000000000 : ℝ)] ![(8652270133489/20000000000000 : ℝ), (45401335268877/100000000000000 : ℝ), (708582127763/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1322046157/2500000000 : ℝ)|^4273 ≤ (8652270133489/20000000000000 : ℝ)^3249
        have hw : |(1322046157/2500000000 : ℝ)|=(1322046157/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(685741101/1250000000 : ℝ)|^4273 ≤ (45401335268877/100000000000000 : ℝ)^3249
        have hw : |(685741101/1250000000 : ℝ)|=(685741101/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-955127627/5000000000 : ℝ)|^4273 ≤ (708582127763/6250000000000 : ℝ)^3249
        have hw : |(-955127627/5000000000 : ℝ)|=(955127627/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem support_rectangle_w1313_s2_7 (p : ℝ) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ)) (x : Fin 3 → ℝ) :
    (4327391493/10000000000 : ℝ)*x 0 + (2328155531/5000000000 : ℝ)*x 1 + (2010407349/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (4327391493/10000000000 : ℝ)^4273 ≤ (33233354158971/100000000000000 : ℝ)^3249 := by
    have hnat : (4327391493 : ℕ)^4273*100000000000000^3249 ≤ 33233354158971^3249*10000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4327391493 10000000000 33233354158971 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2328155531/5000000000 : ℝ)^4273 ≤ (3659464035871/10000000000000 : ℝ)^3249 := by
    have hnat : (2328155531 : ℕ)^4273*10000000000000^3249 ≤ 3659464035871^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2328155531 5000000000 3659464035871 10000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2010407349/5000000000 : ℝ)^4273 ≤ (30172005462983/100000000000000 : ℝ)^3249 := by
    have hnat : (2010407349 : ℕ)^4273*100000000000000^3249 ≤ 30172005462983^3249*5000000000^4273 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2010407349 5000000000 30172005462983 100000000000000 4273 3249 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (4273/1024 : ℝ)) 4273 3249 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(4327391493/10000000000 : ℝ), (2328155531/5000000000 : ℝ), (2010407349/5000000000 : ℝ)] ![(33233354158971/100000000000000 : ℝ), (3659464035871/10000000000000 : ℝ), (30172005462983/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(4327391493/10000000000 : ℝ)|^4273 ≤ (33233354158971/100000000000000 : ℝ)^3249
        have hw : |(4327391493/10000000000 : ℝ)|=(4327391493/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(2328155531/5000000000 : ℝ)|^4273 ≤ (3659464035871/10000000000000 : ℝ)^3249
        have hw : |(2328155531/5000000000 : ℝ)|=(2328155531/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2010407349/5000000000 : ℝ)|^4273 ≤ (30172005462983/100000000000000 : ℝ)^3249
        have hw : |(2010407349/5000000000 : ℝ)|=(2010407349/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem base_rectangle_w1313_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7679353/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4921/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1323/20000 : ℝ)*pair X i i ≤ pair X i h) :
    (1931/20000 : ℝ)*pair X 0 0 ≤ pair X 0 1 ∧ pair X 0 1 ≤ (507/3125 : ℝ)*pair X 0 0 := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : LinearData _ _ _ X N P T := frame_linear_data (by linarith only [hpa] : (1 : ℝ) ≤ p) X hX
  have bounds := linear_data_bounds f hA
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have sign0 : 0 ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hsign 0 1 (by decide)
  have upper0 : (X 1 1+X 2 1) ≤ (4921/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign0] using hh
  have lower0 : (1323/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 1+X 2 1) := by
    simpa [pair0,pair1,pair2] using hlower 0 1 (by decide)
  have sign1 : 0 ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 0 2 (by decide)
  have upper1 : (X 1 2+X 2 2) ≤ (4921/25000 : ℝ)*(X 1 0+X 2 0) := by
    have hh := hratio 0 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign1] using hh
  have lower1 : (1323/20000 : ℝ)*(X 1 0+X 2 0) ≤ (X 1 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 0 2 (by decide)
  have sign2 : 0 ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hsign 1 0 (by decide)
  have upper2 : (X 0 0+X 2 0) ≤ (4921/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign2] using hh
  have lower2 : (1323/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 0+X 2 0) := by
    simpa [pair0,pair1,pair2] using hlower 1 0 (by decide)
  have sign3 : 0 ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hsign 1 2 (by decide)
  have upper3 : (X 0 2+X 2 2) ≤ (4921/25000 : ℝ)*(X 0 1+X 2 1) := by
    have hh := hratio 1 2 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign3] using hh
  have lower3 : (1323/20000 : ℝ)*(X 0 1+X 2 1) ≤ (X 0 2+X 2 2) := by
    simpa [pair0,pair1,pair2] using hlower 1 2 (by decide)
  have sign4 : 0 ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hsign 2 0 (by decide)
  have upper4 : (X 0 0+X 1 0) ≤ (4921/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 0 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign4] using hh
  have lower4 : (1323/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 0+X 1 0) := by
    simpa [pair0,pair1,pair2] using hlower 2 0 (by decide)
  have sign5 : 0 ≤ (X 0 1+X 1 1) := by
    simpa [pair0,pair1,pair2] using hsign 2 1 (by decide)
  have upper5 : (X 0 1+X 1 1) ≤ (4921/25000 : ℝ)*(X 0 2+X 1 2) := by
    have hh := hratio 2 1 (by decide)
    simpa [pair0,pair1,pair2,abs_of_nonneg sign5] using hh
  have lower5 : (1323/20000 : ℝ)*(X 0 2+X 1 2) ≤ (X 0 1+X 1 1) := by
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
  have hpowlo : (1323/20000 : ℝ) ^ (267/64 : ℝ) ≤ (1200598957207371/100000000000000000000 : ℝ) := by
    have hpowers : (1323/20000 : ℝ)^267 ≤ (1200598957207371/100000000000000000000 : ℝ)^64 := by
      have hnat : (1323 : ℕ)^267*100000000000000000000^64 ≤ 1200598957207371^64*20000^267 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1323 20000 1200598957207371 100000000000000000000 267 64 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1323/20000 : ℝ)) (X := (1200598957207371/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hpowhi : (4921/25000 : ℝ) ^ (267/64 : ℝ) ≤ (28383710412590241/25000000000000000000 : ℝ) := by
    have hpowers : (4921/25000 : ℝ)^267 ≤ (28383710412590241/25000000000000000000 : ℝ)^64 := by
      have hnat : (4921 : ℕ)^267*25000000000000000000^64 ≤ 28383710412590241^64*25000^267 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        4921 25000 28383710412590241 25000000000000000000 267 64 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (4921/25000 : ℝ)) (X := (28383710412590241/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner00 : (50001200598957207371/50000000000000000000 : ℝ) ≤ (5000028778139281/5000000000000000 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (50001200598957207371/50000000000000000000 : ℝ)^64 ≤ (5000028778139281/5000000000000000 : ℝ)^267 := by
      have hnat : (50001200598957207371 : ℕ)^64*5000000000000000^267 ≤ 5000028778139281^267*50000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50001200598957207371 50000000000000000000 5000028778139281 5000000000000000 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5000028778139281/5000000000000000 : ℝ)) (X := (50001200598957207371/50000000000000000000 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner10 : (20022947088121513667/20000000000000000000 : ℝ) ≤ (5001374507032319/5000000000000000 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (20022947088121513667/20000000000000000000 : ℝ)^64 ≤ (5001374507032319/5000000000000000 : ℝ)^267 := by
      have hnat : (20022947088121513667 : ℕ)^64*5000000000000000^267 ≤ 5001374507032319^267*20000000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        20022947088121513667 20000000000000000000 5001374507032319 5000000000000000 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5001374507032319/5000000000000000 : ℝ)) (X := (20022947088121513667/20000000000000000000 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have hcorner11 : (12528383710412590241/12500000000000000000 : ℝ) ≤ (5002720235925357/5000000000000000 : ℝ) ^ (267/64 : ℝ) := by
    have hpowers : (12528383710412590241/12500000000000000000 : ℝ)^64 ≤ (5002720235925357/5000000000000000 : ℝ)^267 := by
      have hnat : (12528383710412590241 : ℕ)^64*5000000000000000^267 ≤ 5002720235925357^267*12500000000000000000^64 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        12528383710412590241 12500000000000000000 5002720235925357 5000000000000000 64 267 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (5002720235925357/5000000000000000 : ℝ)) (X := (12528383710412590241/12500000000000000000 : ℝ)) (by norm_num) 267 64 (by norm_num) hpowers
    exact h
  have budget00 : 1+2*(1200598957207371/100000000000000000000 : ℝ) ≤ ((9332510301178195807/9335000000000000000 : ℝ)+2*(672864446519/326725000000000 : ℝ)*(1323/20000 : ℝ))^(267/64 : ℝ) := by
    rw [show (9332510301178195807/9335000000000000000 : ℝ)+2*(672864446519/326725000000000 : ℝ)*(1323/20000 : ℝ)=(5000028778139281/5000000000000000 : ℝ) by norm_num, show 1+2*(1200598957207371/100000000000000000000 : ℝ)=(50001200598957207371/50000000000000000000 : ℝ) by norm_num]
    exact hcorner00
  have budget10 : 1+(28383710412590241/25000000000000000000 : ℝ)+(1200598957207371/100000000000000000000 : ℝ) ≤ ((9332510301178195807/9335000000000000000 : ℝ)+(672864446519/326725000000000 : ℝ)*((4921/25000 : ℝ)+(1323/20000 : ℝ)))^(267/64 : ℝ) := by
    rw [show (9332510301178195807/9335000000000000000 : ℝ)+(672864446519/326725000000000 : ℝ)*((4921/25000 : ℝ)+(1323/20000 : ℝ))=(5001374507032319/5000000000000000 : ℝ) by norm_num, show 1+(28383710412590241/25000000000000000000 : ℝ)+(1200598957207371/100000000000000000000 : ℝ)=(20022947088121513667/20000000000000000000 : ℝ) by norm_num]
    exact hcorner10
  have budget11 : 1+2*(28383710412590241/25000000000000000000 : ℝ) ≤ ((9332510301178195807/9335000000000000000 : ℝ)+2*(672864446519/326725000000000 : ℝ)*(4921/25000 : ℝ))^(267/64 : ℝ) := by
    rw [show (9332510301178195807/9335000000000000000 : ℝ)+2*(672864446519/326725000000000 : ℝ)*(4921/25000 : ℝ)=(5002720235925357/5000000000000000 : ℝ) by norm_num, show 1+2*(28383710412590241/25000000000000000000 : ℝ)=(12528383710412590241/12500000000000000000 : ℝ) by norm_num]
    exact hcorner11
  have corners := rectangle_budgets hpowlo hpowhi budget00 budget10 budget11
  have major0 : P 0 ≤ (9332510301178195807/9335000000000000000 : ℝ)*(X 1 0+X 2 0)+(672864446519/326725000000000 : ℝ)*((X 1 1+X 2 1)+(X 1 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (1323/20000 : ℝ)) (hi := (4921/25000 : ℝ)) (c := (9332510301178195807/9335000000000000000 : ℝ)) (alpha := (672864446519/326725000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 0 1 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 0) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major1 : P 1 ≤ (9332510301178195807/9335000000000000000 : ℝ)*(X 0 1+X 2 1)+(672864446519/326725000000000 : ℝ)*((X 0 0+X 2 0)+(X 0 2+X 2 2)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (1323/20000 : ℝ)) (hi := (4921/25000 : ℝ)) (c := (9332510301178195807/9335000000000000000 : ℝ)) (alpha := (672864446519/326725000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 1 0 2 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 1) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have major2 : P 2 ≤ (9332510301178195807/9335000000000000000 : ℝ)*(X 0 2+X 1 2)+(672864446519/326725000000000 : ℝ)*((X 0 0+X 1 0)+(X 0 1+X 1 1)) := by
    have hh := rectangle_pair_majorant (p := p) (a := (267/64 : ℝ)) (lo := (1323/20000 : ℝ)) (hi := (4921/25000 : ℝ)) (c := (9332510301178195807/9335000000000000000 : ℝ)) (alpha := (672864446519/326725000000000 : ℝ))
      (by linarith only [hpa]) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      corners.1 corners.2.1 corners.2.2
      X hmain hlower hratio 2 0 1 (by decide) (by decide) (by decide)
    change lpNorm p (pair X 2) ≤ _
    simpa only [pair0,pair1,pair2,Pi.add_apply] using hh
  have sp0 : ((-205816063/1000000000 : ℝ)*X 0 0+(5487960749/10000000000 : ℝ)*X 0 1+(2588585349/5000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s2_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp1 : ((5368033613/10000000000 : ℝ)*X 1 0+(-1109507139/5000000000 : ℝ)*X 1 1+(2588585147/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s2_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp2 : ((671004129/1250000000 : ℝ)*X 2 0+(5177170847/10000000000 : ℝ)*X 2 1+(-2219014323/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s2_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp3 : ((2163618889/5000000000 : ℝ)*X 0 0+(502074971/1250000000 : ℝ)*X 0 1+(4660484449/10000000000 : ℝ)*X 0 2+(2163618889/5000000000 : ℝ)*X 1 0+(502074971/1250000000 : ℝ)*X 1 1+(4660484449/10000000000 : ℝ)*X 1 2+(2163618889/5000000000 : ℝ)*X 2 0+(502074971/1250000000 : ℝ)*X 2 1+(4660484449/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s2_3 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp4 : ((-41164709/200000000 : ℝ)*X 0 0+(5179184137/10000000000 : ℝ)*X 0 1+(5485928801/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s2_4 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp5 : ((1322046129/2500000000 : ℝ)*X 1 0+(-1910255299/10000000000 : ℝ)*X 1 1+(2742964443/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s2_5 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp6 : ((1322046157/2500000000 : ℝ)*X 2 0+(685741101/1250000000 : ℝ)*X 2 1+(-955127627/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s2_6 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp7 : ((4327391493/10000000000 : ℝ)*X 0 0+(2328155531/5000000000 : ℝ)*X 0 1+(2010407349/5000000000 : ℝ)*X 0 2+(4327391493/10000000000 : ℝ)*X 1 0+(2328155531/5000000000 : ℝ)*X 1 1+(2010407349/5000000000 : ℝ)*X 1 2+(4327391493/10000000000 : ℝ)*X 2 0+(2328155531/5000000000 : ℝ)*X 2 1+(2010407349/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := support_rectangle_w1313_s2_7 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  simp only [pair0,Pi.add_apply]
  constructor
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (2109253170923229510940806543/326725000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (1140243277/50000000000000 : ℝ)*(base19) + (282486603/20000000000000 : ℝ)*(base23) + (27902967/10000000000000 : ℝ)*(lower2) + (702521347/100000000000000 : ℝ)*(upper3) + (167937617/100000000000000 : ℝ)*(upper5) + (238536940095777/10000000000000 : ℝ)*(major0) + (238536940095777/10000000000000 : ℝ)*(major1) + (238536940095777/10000000000000 : ℝ)*(major2) + (804406054283311/25000000000000 : ℝ)*(sp0) + (100550956086099/3125000000000 : ℝ)*(sp1) + (1608815731404353/50000000000000 : ℝ)*(sp2) + (310617351335537/20000000000000 : ℝ)*(sp3) + (4329054239/50000000000000 : ℝ)*(sp4) + (18954804629/100000000000000 : ℝ)*(sp7) + (776552855741157/50000000000000 : ℝ)*(f.failure) + (1608816437620861/50000000000000 : ℝ)*(f.sum) + (21636488947179/13069000000000000000000000000 : ℝ)*base66 + (6026823014227249273/653450000000000000000000000000000 : ℝ)*base67 + (5258182536531599273/653450000000000000000000000000000 : ℝ)*base69 + (2608409974193299273/653450000000000000000000000000000 : ℝ)*base71 + (36923347264149/6534500000000000000000000000 : ℝ)*base73 + (7916665315534699273/653450000000000000000000000000000 : ℝ)*base75 + (9158779263595699273/653450000000000000000000000000000 : ℝ)*base77 + (9043709697674249273/653450000000000000000000000000000 : ℝ)*base79 + (33994514656843/13069000000000000000000000000 : ℝ)*base81 + (1/100000000000000 : ℝ)*base88 + (3768579/250000000000000000000 : ℝ)*base90 + (3768579/250000000000000000000 : ℝ)*base92 + (3768579/250000000000000000000 : ℝ)*base94 + hcertificate_margin
  ·
    have hcertificate_margin : (0 : ℝ) ≤ (3725998986647763446491191549/653450000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (35480607/3125000000000 : ℝ)*(base19) + (5608417/400000000000 : ℝ)*(base23) + (34248727/20000000000000 : ℝ)*(upper3) + (73312107/100000000000000 : ℝ)*(lower4) + (8061437/12500000000000 : ℝ)*(upper5) + (483361189768633/20000000000000 : ℝ)*(major0) + (483361189768633/20000000000000 : ℝ)*(major1) + (483361189768633/20000000000000 : ℝ)*(major2) + (2390119929/20000000000000 : ℝ)*(sp1) + (15861175411/100000000000000 : ℝ)*(sp2) + (3260037769264901/100000000000000 : ℝ)*(sp4) + (407503085410729/12500000000000 : ℝ)*(sp5) + (81500512649631/2500000000000 : ℝ)*(sp6) + (786786969176689/50000000000000 : ℝ)*(sp7) + (786786969176689/50000000000000 : ℝ)*(f.failure) + (3260037769264901/100000000000000 : ℝ)*(f.sum) + (13081704457067/3267250000000000000000000000 : ℝ)*base66 + (1454614009886752817/1306900000000000000000000000000000 : ℝ)*base67 + (2884074213649952817/1306900000000000000000000000000000 : ℝ)*base69 + (4704694836241447183/1306900000000000000000000000000000 : ℝ)*base72 + (5763900273703/6534500000000000000000000000 : ℝ)*base73 + (597031780291052817/1306900000000000000000000000000000 : ℝ)*base75 + (4844039356748947183/1306900000000000000000000000000000 : ℝ)*base78 + (1309336914846752817/1306900000000000000000000000000000 : ℝ)*base79 + (30093951639069/13069000000000000000000000000 : ℝ)*base81 + (1702217/250000000000000000000 : ℝ)*base89 + (1702217/250000000000000000000 : ℝ)*base91 + (1702217/250000000000000000000 : ℝ)*base93 + hcertificate_margin
theorem rectangle_w1313_s2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7679353/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4921/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1323/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1931/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (507/3125 : ℝ)*pair X i i := by
  exact frame_interval_of_base (base_rectangle_w1313_s2 p A d hA hpa hpb) X hX hsign hratio hlower

end HlawkaSchatten.DiagonalCutoff4
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
theorem rectangle_block_w1313_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7679353/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1931/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (507/3125 : ℝ)*pair X i i := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1313_s0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_w1313_s1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1313_s2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  exact h2
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p A d : ℝ) (hA : A ≤ 3) (hpa : (267/64 : ℝ) ≤ p) (hpb : p ≤ (4273/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7679353/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1931/20000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (507/3125 : ℝ)*pair X i i := by
  exact HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1313_b0 p A d hA hpa hpb X hX hsign hratio hlower

#print axioms solution
