-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p011_b025
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T23:58:25.905963+00:00
-- url     : https://prove2.me/submissions/d625f263-38d1-4eeb-a78b-baccbaabe18d

import Theorems.hex_10.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310047_s0
import Theorems.hex_3d.hex_97.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310047_s1
import Theorems.hex_67.hex_eb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310047_s2
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Theorems.hex_c7.hex_5b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310048_s0
import Theorems.hex_df.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310048_s1
import Theorems.hex_e9.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310048_s2
import Theorems.hex_19.hex_74.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310049_s0
import Theorems.hex_e2.hex_20.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310049_s1
import Theorems.hex_30.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310049_s2
import Theorems.hex_db.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310050_s0
import Theorems.hex_8a.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310050_s1
import Theorems.hex_11.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310050_s2
import Theorems.hex_91.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310050_s3
import Theorems.hex_48.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310051_s0
import Theorems.hex_82.hex_4e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310051_s1
import Theorems.hex_b9.hex_7f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310051_s2
import Theorems.hex_43.hex_48.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310052_s0
import Theorems.hex_a6.hex_06.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310052_s1
import Theorems.hex_03.hex_18.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310052_s2
import Theorems.hex_77.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310052_s3
import Theorems.hex_39.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311053_s0
import Theorems.hex_23.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311053_s1
import Theorems.hex_7e.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311053_s2
import Theorems.hex_72.hex_9f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311053_s3
import Theorems.hex_93.hex_34.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311053_s4
import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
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
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c310047 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, true]]) : False := by
  have h0 := collision_c310047_s0 p hpa hpb X hX
  have h1 := collision_c310047_s1 p hpa hpb X hX h0
  exact collision_c310047_s2 p hpa hpb X hX h1

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c310048 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]]) : False := by
  have h0 := collision_c310048_s0 p hpa hpb X hX
  have h1 := collision_c310048_s1 p hpa hpb X hX h0
  exact collision_c310048_s2 p hpa hpb X hX h1

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c310049 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]]) : False := by
  have h0 := collision_c310049_s0 p hpa hpb X hX
  have h1 := collision_c310049_s1 p hpa hpb X hX h0
  exact collision_c310049_s2 p hpa hpb X hX h1

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c310050 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, false]]) : False := by
  have h0 := collision_c310050_s0 p hpa hpb X hX
  have h1 := collision_c310050_s1 p hpa hpb X hX h0
  have h2 := collision_c310050_s2 p hpa hpb X hX h1
  exact collision_c310050_s3 p hpa hpb X hX h2

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c310051 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, true]]) : False := by
  have h0 := collision_c310051_s0 p hpa hpb X hX
  have h1 := collision_c310051_s1 p hpa hpb X hX h0
  exact collision_c310051_s2 p hpa hpb X hX h1

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c310052 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]]) : False := by
  have h0 := collision_c310052_s0 p hpa hpb X hX
  have h1 := collision_c310052_s1 p hpa hpb X hX h0
  have h2 := collision_c310052_s2 p hpa hpb X hX h1
  exact collision_c310052_s3 p hpa hpb X hX h2

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c311053 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  have h0 := collision_c311053_s0 p hpa hpb X hX
  have h1 := collision_c311053_s1 p hpa hpb X hX h0
  have h2 := collision_c311053_s2 p hpa hpb X hX h1
  have h3 := collision_c311053_s3 p hpa hpb X hX h2
  exact collision_c311053_s4 p hpa hpb X hX h3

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
theorem collision_support_c311046_s0_0 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-1137914483/10000000000 : ℝ)*x 0 + (-2768714219/5000000000 : ℝ)*x 1 + (-5537428441/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1137914483/10000000000 : ℝ)^73 ≤ (6182411963651/100000000000000 : ℝ)^57 := by
    have hnat : (1137914483 : ℕ)^73*100000000000000^57 ≤ 6182411963651^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1137914483 10000000000 6182411963651 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2768714219/5000000000 : ℝ)^73 ≤ (23454396998079/50000000000000 : ℝ)^57 := by
    have hnat : (2768714219 : ℕ)^73*50000000000000^57 ≤ 23454396998079^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2768714219 5000000000 23454396998079 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5537428441/10000000000 : ℝ)^73 ≤ (23454397014353/50000000000000 : ℝ)^57 := by
    have hnat : (5537428441 : ℕ)^73*50000000000000^57 ≤ 23454397014353^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5537428441 10000000000 23454397014353 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-1137914483/10000000000 : ℝ), (-2768714219/5000000000 : ℝ), (-5537428441/10000000000 : ℝ)] ![(6182411963651/100000000000000 : ℝ), (23454396998079/50000000000000 : ℝ), (23454397014353/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-1137914483/10000000000 : ℝ)|^73 ≤ (6182411963651/100000000000000 : ℝ)^57
        have hw : |(-1137914483/10000000000 : ℝ)|=(1137914483/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2768714219/5000000000 : ℝ)|^73 ≤ (23454396998079/50000000000000 : ℝ)^57
        have hw : |(-2768714219/5000000000 : ℝ)|=(2768714219/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5537428441/10000000000 : ℝ)|^73 ≤ (23454397014353/50000000000000 : ℝ)^57
        have hw : |(-5537428441/10000000000 : ℝ)|=(5537428441/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_1 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1195990897/2500000000 : ℝ)*x 0 + (3961943307/10000000000 : ℝ)*x 1 + (-792388661/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1195990897/2500000000 : ℝ)^73 ≤ (19447946980857/50000000000000 : ℝ)^57 := by
    have hnat : (1195990897 : ℕ)^73*50000000000000^57 ≤ 19447946980857^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1195990897 2500000000 19447946980857 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3961943307/10000000000 : ℝ)^73 ≤ (30552053017501/100000000000000 : ℝ)^57 := by
    have hnat : (3961943307 : ℕ)^73*100000000000000^57 ≤ 30552053017501^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3961943307 10000000000 30552053017501 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (792388661/2000000000 : ℝ)^73 ≤ (30552052997749/100000000000000 : ℝ)^57 := by
    have hnat : (792388661 : ℕ)^73*100000000000000^57 ≤ 30552052997749^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      792388661 2000000000 30552052997749 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1195990897/2500000000 : ℝ), (3961943307/10000000000 : ℝ), (-792388661/2000000000 : ℝ)] ![(19447946980857/50000000000000 : ℝ), (30552053017501/100000000000000 : ℝ), (30552052997749/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1195990897/2500000000 : ℝ)|^73 ≤ (19447946980857/50000000000000 : ℝ)^57
        have hw : |(1195990897/2500000000 : ℝ)|=(1195990897/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(3961943307/10000000000 : ℝ)|^73 ≤ (30552053017501/100000000000000 : ℝ)^57
        have hw : |(3961943307/10000000000 : ℝ)|=(3961943307/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-792388661/2000000000 : ℝ)|^73 ≤ (30552052997749/100000000000000 : ℝ)^57
        have hw : |(-792388661/2000000000 : ℝ)|=(792388661/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_2 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1195990897/2500000000 : ℝ)*x 0 + (-3961943307/10000000000 : ℝ)*x 1 + (792388661/2000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1195990897/2500000000 : ℝ)^73 ≤ (19447946980857/50000000000000 : ℝ)^57 := by
    have hnat : (1195990897 : ℕ)^73*50000000000000^57 ≤ 19447946980857^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1195990897 2500000000 19447946980857 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3961943307/10000000000 : ℝ)^73 ≤ (30552053017501/100000000000000 : ℝ)^57 := by
    have hnat : (3961943307 : ℕ)^73*100000000000000^57 ≤ 30552053017501^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3961943307 10000000000 30552053017501 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (792388661/2000000000 : ℝ)^73 ≤ (30552052997749/100000000000000 : ℝ)^57 := by
    have hnat : (792388661 : ℕ)^73*100000000000000^57 ≤ 30552052997749^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      792388661 2000000000 30552052997749 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1195990897/2500000000 : ℝ), (-3961943307/10000000000 : ℝ), (792388661/2000000000 : ℝ)] ![(19447946980857/50000000000000 : ℝ), (30552053017501/100000000000000 : ℝ), (30552052997749/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1195990897/2500000000 : ℝ)|^73 ≤ (19447946980857/50000000000000 : ℝ)^57
        have hw : |(1195990897/2500000000 : ℝ)|=(1195990897/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3961943307/10000000000 : ℝ)|^73 ≤ (30552053017501/100000000000000 : ℝ)^57
        have hw : |(-3961943307/10000000000 : ℝ)|=(3961943307/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(792388661/2000000000 : ℝ)|^73 ≤ (30552052997749/100000000000000 : ℝ)^57
        have hw : |(792388661/2000000000 : ℝ)|=(792388661/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_3 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1 : ℝ)*x 0 + (0 : ℝ)*x 1 + (0 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1 : ℝ)^73 ≤ (1 : ℝ)^57 := by
    have hnat : (1 : ℕ)^73*1^57 ≤ 1^57*1^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1 1 1 1 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (0 : ℝ)^73 ≤ (0 : ℝ)^57 := by
    have hnat : (0 : ℕ)^73*1^57 ≤ 0^57*1^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      0 1 0 1 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (0 : ℝ)^73 ≤ (0 : ℝ)^57 := by
    have hnat : (0 : ℕ)^73*1^57 ≤ 0^57*1^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      0 1 0 1 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1 : ℝ), (0 : ℝ), (0 : ℝ)] ![(1 : ℝ), (0 : ℝ), (0 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1 : ℝ)|^73 ≤ (1 : ℝ)^57
        have hw : |(1 : ℝ)|=(1 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(0 : ℝ)|^73 ≤ (0 : ℝ)^57
        have hw : |(0 : ℝ)|=(0 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(0 : ℝ)|^73 ≤ (0 : ℝ)^57
        have hw : |(0 : ℝ)|=(0 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_7 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-290110899/2500000000 : ℝ)*x 0 + (-2918255411/5000000000 : ℝ)*x 1 + (-5219012193/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (290110899/2500000000 : ℝ)^73 ≤ (1584901844369/25000000000000 : ℝ)^57 := by
    have hnat : (290110899 : ℕ)^73*25000000000000^57 ≤ 1584901844369^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      290110899 2500000000 1584901844369 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2918255411/5000000000 : ℝ)^73 ≤ (25088928807229/50000000000000 : ℝ)^57 := by
    have hnat : (2918255411 : ℕ)^73*50000000000000^57 ≤ 25088928807229^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2918255411 5000000000 25088928807229 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5219012193/10000000000 : ℝ)^73 ≤ (543531687319/1250000000000 : ℝ)^57 := by
    have hnat : (5219012193 : ℕ)^73*1250000000000^57 ≤ 543531687319^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5219012193 10000000000 543531687319 1250000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-290110899/2500000000 : ℝ), (-2918255411/5000000000 : ℝ), (-5219012193/10000000000 : ℝ)] ![(1584901844369/25000000000000 : ℝ), (25088928807229/50000000000000 : ℝ), (543531687319/1250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-290110899/2500000000 : ℝ)|^73 ≤ (1584901844369/25000000000000 : ℝ)^57
        have hw : |(-290110899/2500000000 : ℝ)|=(290110899/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2918255411/5000000000 : ℝ)|^73 ≤ (25088928807229/50000000000000 : ℝ)^57
        have hw : |(-2918255411/5000000000 : ℝ)|=(2918255411/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5219012193/10000000000 : ℝ)|^73 ≤ (543531687319/1250000000000 : ℝ)^57
        have hw : |(-5219012193/10000000000 : ℝ)|=(5219012193/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_8 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (923423911/2000000000 : ℝ)*x 0 + (4678677537/10000000000 : ℝ)*x 1 + (-3390805939/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (923423911/2000000000 : ℝ)^73 ≤ (3716717092287/10000000000000 : ℝ)^57 := by
    have hnat : (923423911 : ℕ)^73*10000000000000^57 ≤ 3716717092287^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      923423911 2000000000 3716717092287 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (4678677537/10000000000 : ℝ)^73 ≤ (18901492466157/50000000000000 : ℝ)^57 := by
    have hnat : (4678677537 : ℕ)^73*50000000000000^57 ≤ 18901492466157^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      4678677537 10000000000 18901492466157 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (3390805939/10000000000 : ℝ)^73 ≤ (25029844125087/100000000000000 : ℝ)^57 := by
    have hnat : (3390805939 : ℕ)^73*100000000000000^57 ≤ 25029844125087^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3390805939 10000000000 25029844125087 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(923423911/2000000000 : ℝ), (4678677537/10000000000 : ℝ), (-3390805939/10000000000 : ℝ)] ![(3716717092287/10000000000000 : ℝ), (18901492466157/50000000000000 : ℝ), (25029844125087/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(923423911/2000000000 : ℝ)|^73 ≤ (3716717092287/10000000000000 : ℝ)^57
        have hw : |(923423911/2000000000 : ℝ)|=(923423911/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(4678677537/10000000000 : ℝ)|^73 ≤ (18901492466157/50000000000000 : ℝ)^57
        have hw : |(4678677537/10000000000 : ℝ)|=(4678677537/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-3390805939/10000000000 : ℝ)|^73 ≤ (25029844125087/100000000000000 : ℝ)^57
        have hw : |(-3390805939/10000000000 : ℝ)|=(3390805939/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_9 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2308559679/5000000000 : ℝ)*x 0 + (-1655718449/5000000000 : ℝ)*x 1 + (2375396821/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2308559679/5000000000 : ℝ)^73 ≤ (36296063371/97656250000 : ℝ)^57 := by
    have hnat : (2308559679 : ℕ)^73*97656250000^57 ≤ 36296063371^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2308559679 5000000000 36296063371 97656250000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1655718449/5000000000 : ℝ)^73 ≤ (12140994793269/50000000000000 : ℝ)^57 := by
    have hnat : (1655718449 : ℕ)^73*50000000000000^57 ≤ 12140994793269^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1655718449 5000000000 12140994793269 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2375396821/5000000000 : ℝ)^73 ≤ (38550841505097/100000000000000 : ℝ)^57 := by
    have hnat : (2375396821 : ℕ)^73*100000000000000^57 ≤ 38550841505097^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2375396821 5000000000 38550841505097 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2308559679/5000000000 : ℝ), (-1655718449/5000000000 : ℝ), (2375396821/5000000000 : ℝ)] ![(36296063371/97656250000 : ℝ), (12140994793269/50000000000000 : ℝ), (38550841505097/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2308559679/5000000000 : ℝ)|^73 ≤ (36296063371/97656250000 : ℝ)^57
        have hw : |(2308559679/5000000000 : ℝ)|=(2308559679/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1655718449/5000000000 : ℝ)|^73 ≤ (12140994793269/50000000000000 : ℝ)^57
        have hw : |(-1655718449/5000000000 : ℝ)|=(1655718449/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(2375396821/5000000000 : ℝ)|^73 ≤ (38550841505097/100000000000000 : ℝ)^57
        have hw : |(2375396821/5000000000 : ℝ)|=(2375396821/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_13 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (8210905267/10000000000 : ℝ)*x 0 + (-312166239/2500000000 : ℝ)*x 1 + (-2314411317/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (8210905267/10000000000 : ℝ)^73 ≤ (38844582765471/50000000000000 : ℝ)^57 := by
    have hnat : (8210905267 : ℕ)^73*50000000000000^57 ≤ 38844582765471^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      8210905267 10000000000 38844582765471 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (312166239/2500000000 : ℝ)^73 ≤ (696332569451/10000000000000 : ℝ)^57 := by
    have hnat : (312166239 : ℕ)^73*10000000000000^57 ≤ 696332569451^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      312166239 2500000000 696332569451 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (2314411317/10000000000 : ℝ)^73 ≤ (3069501752533/20000000000000 : ℝ)^57 := by
    have hnat : (2314411317 : ℕ)^73*20000000000000^57 ≤ 3069501752533^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2314411317 10000000000 3069501752533 20000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(8210905267/10000000000 : ℝ), (-312166239/2500000000 : ℝ), (-2314411317/10000000000 : ℝ)] ![(38844582765471/50000000000000 : ℝ), (696332569451/10000000000000 : ℝ), (3069501752533/20000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(8210905267/10000000000 : ℝ)|^73 ≤ (38844582765471/50000000000000 : ℝ)^57
        have hw : |(8210905267/10000000000 : ℝ)|=(8210905267/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-312166239/2500000000 : ℝ)|^73 ≤ (696332569451/10000000000000 : ℝ)^57
        have hw : |(-312166239/2500000000 : ℝ)|=(312166239/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-2314411317/10000000000 : ℝ)|^73 ≤ (3069501752533/20000000000000 : ℝ)^57
        have hw : |(-2314411317/10000000000 : ℝ)|=(2314411317/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_14 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-37013491/1250000000 : ℝ)*x 0 + (-5489570421/10000000000 : ℝ)*x 1 + (-1511754523/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (37013491/1250000000 : ℝ)^73 ≤ (44100485431/4000000000000 : ℝ)^57 := by
    have hnat : (37013491 : ℕ)^73*4000000000000^57 ≤ 44100485431^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      37013491 1250000000 44100485431 4000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (5489570421/10000000000 : ℝ)^73 ≤ (46390208187647/100000000000000 : ℝ)^57 := by
    have hnat : (5489570421 : ℕ)^73*100000000000000^57 ≤ 46390208187647^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5489570421 10000000000 46390208187647 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1511754523/2500000000 : ℝ)^73 ≤ (5250727966473/10000000000000 : ℝ)^57 := by
    have hnat : (1511754523 : ℕ)^73*10000000000000^57 ≤ 5250727966473^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1511754523 2500000000 5250727966473 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-37013491/1250000000 : ℝ), (-5489570421/10000000000 : ℝ), (-1511754523/2500000000 : ℝ)] ![(44100485431/4000000000000 : ℝ), (46390208187647/100000000000000 : ℝ), (5250727966473/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-37013491/1250000000 : ℝ)|^73 ≤ (44100485431/4000000000000 : ℝ)^57
        have hw : |(-37013491/1250000000 : ℝ)|=(37013491/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-5489570421/10000000000 : ℝ)|^73 ≤ (46390208187647/100000000000000 : ℝ)^57
        have hw : |(-5489570421/10000000000 : ℝ)|=(5489570421/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1511754523/2500000000 : ℝ)|^73 ≤ (5250727966473/10000000000000 : ℝ)^57
        have hw : |(-1511754523/2500000000 : ℝ)|=(1511754523/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_15 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (1067629639/2500000000 : ℝ)*x 0 + (406362099/1000000000 : ℝ)*x 1 + (-68541311/156250000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (1067629639/2500000000 : ℝ)^73 ≤ (8408061542147/25000000000000 : ℝ)^57 := by
    have hnat : (1067629639 : ℕ)^73*25000000000000^57 ≤ 8408061542147^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1067629639 2500000000 8408061542147 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (406362099/1000000000 : ℝ)^73 ≤ (31559814555249/100000000000000 : ℝ)^57 := by
    have hnat : (406362099 : ℕ)^73*100000000000000^57 ≤ 31559814555249^57*1000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      406362099 1000000000 31559814555249 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (68541311/156250000 : ℝ)^73 ≤ (34807939262799/100000000000000 : ℝ)^57 := by
    have hnat : (68541311 : ℕ)^73*100000000000000^57 ≤ 34807939262799^57*156250000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      68541311 156250000 34807939262799 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(1067629639/2500000000 : ℝ), (406362099/1000000000 : ℝ), (-68541311/156250000 : ℝ)] ![(8408061542147/25000000000000 : ℝ), (31559814555249/100000000000000 : ℝ), (34807939262799/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(1067629639/2500000000 : ℝ)|^73 ≤ (8408061542147/25000000000000 : ℝ)^57
        have hw : |(1067629639/2500000000 : ℝ)|=(1067629639/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(406362099/1000000000 : ℝ)|^73 ≤ (31559814555249/100000000000000 : ℝ)^57
        have hw : |(406362099/1000000000 : ℝ)|=(406362099/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-68541311/156250000 : ℝ)|^73 ≤ (34807939262799/100000000000000 : ℝ)^57
        have hw : |(-68541311/156250000 : ℝ)|=(68541311/156250000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_16 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (5675264959/10000000000 : ℝ)*x 0 + (-3338119229/10000000000 : ℝ)*x 1 + (1801735497/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (5675264959/10000000000 : ℝ)^73 ≤ (6051173894539/12500000000000 : ℝ)^57 := by
    have hnat : (5675264959 : ℕ)^73*12500000000000^57 ≤ 6051173894539^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5675264959 10000000000 6051173894539 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (3338119229/10000000000 : ℝ)^73 ≤ (24532848464997/100000000000000 : ℝ)^57 := by
    have hnat : (3338119229 : ℕ)^73*100000000000000^57 ≤ 24532848464997^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      3338119229 10000000000 24532848464997 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1801735497/5000000000 : ℝ)^73 ≤ (27057760365463/100000000000000 : ℝ)^57 := by
    have hnat : (1801735497 : ℕ)^73*100000000000000^57 ≤ 27057760365463^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1801735497 5000000000 27057760365463 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(5675264959/10000000000 : ℝ), (-3338119229/10000000000 : ℝ), (1801735497/5000000000 : ℝ)] ![(6051173894539/12500000000000 : ℝ), (24532848464997/100000000000000 : ℝ), (27057760365463/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(5675264959/10000000000 : ℝ)|^73 ≤ (6051173894539/12500000000000 : ℝ)^57
        have hw : |(5675264959/10000000000 : ℝ)|=(5675264959/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-3338119229/10000000000 : ℝ)|^73 ≤ (24532848464997/100000000000000 : ℝ)^57
        have hw : |(-3338119229/10000000000 : ℝ)|=(3338119229/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1801735497/5000000000 : ℝ)|^73 ≤ (27057760365463/100000000000000 : ℝ)^57
        have hw : |(1801735497/5000000000 : ℝ)|=(1801735497/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_19 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (377872153/400000000 : ℝ)*x 0 + (-348256207/5000000000 : ℝ)*x 1 + (-38362047/500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (377872153/400000000 : ℝ)^73 ≤ (92970961821443/100000000000000 : ℝ)^57 := by
    have hnat : (377872153 : ℕ)^73*100000000000000^57 ≤ 92970961821443^57*400000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      377872153 400000000 92970961821443 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (348256207/5000000000 : ℝ)^73 ≤ (3297136770253/100000000000000 : ℝ)^57 := by
    have hnat : (348256207 : ℕ)^73*100000000000000^57 ≤ 3297136770253^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      348256207 5000000000 3297136770253 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (38362047/500000000 : ℝ)^73 ≤ (1865950696467/50000000000000 : ℝ)^57 := by
    have hnat : (38362047 : ℕ)^73*50000000000000^57 ≤ 1865950696467^57*500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      38362047 500000000 1865950696467 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(377872153/400000000 : ℝ), (-348256207/5000000000 : ℝ), (-38362047/500000000 : ℝ)] ![(92970961821443/100000000000000 : ℝ), (3297136770253/100000000000000 : ℝ), (1865950696467/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(377872153/400000000 : ℝ)|^73 ≤ (92970961821443/100000000000000 : ℝ)^57
        have hw : |(377872153/400000000 : ℝ)|=(377872153/400000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-348256207/5000000000 : ℝ)|^73 ≤ (3297136770253/100000000000000 : ℝ)^57
        have hw : |(-348256207/5000000000 : ℝ)|=(348256207/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-38362047/500000000 : ℝ)|^73 ≤ (1865950696467/50000000000000 : ℝ)^57
        have hw : |(-38362047/500000000 : ℝ)|=(38362047/500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_20 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-37013449/1250000000 : ℝ)*x 0 + (-6047018707/10000000000 : ℝ)*x 1 + (-5489569937/10000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (37013449/1250000000 : ℝ)^73 ≤ (27562763339/2500000000000 : ℝ)^57 := by
    have hnat : (37013449 : ℕ)^73*2500000000000^57 ≤ 27562763339^57*1250000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      37013449 1250000000 27562763339 2500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (6047018707/10000000000 : ℝ)^73 ≤ (13126821625967/25000000000000 : ℝ)^57 := by
    have hnat : (6047018707 : ℕ)^73*25000000000000^57 ≤ 13126821625967^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6047018707 10000000000 13126821625967 25000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (5489569937/10000000000 : ℝ)^73 ≤ (2899387684341/6250000000000 : ℝ)^57 := by
    have hnat : (5489569937 : ℕ)^73*6250000000000^57 ≤ 2899387684341^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      5489569937 10000000000 2899387684341 6250000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-37013449/1250000000 : ℝ), (-6047018707/10000000000 : ℝ), (-5489569937/10000000000 : ℝ)] ![(27562763339/2500000000000 : ℝ), (13126821625967/25000000000000 : ℝ), (2899387684341/6250000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-37013449/1250000000 : ℝ)|^73 ≤ (27562763339/2500000000000 : ℝ)^57
        have hw : |(-37013449/1250000000 : ℝ)|=(37013449/1250000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-6047018707/10000000000 : ℝ)|^73 ≤ (13126821625967/25000000000000 : ℝ)^57
        have hw : |(-6047018707/10000000000 : ℝ)|=(6047018707/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-5489569937/10000000000 : ℝ)|^73 ≤ (2899387684341/6250000000000 : ℝ)^57
        have hw : |(-5489569937/10000000000 : ℝ)|=(5489569937/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_21 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2837632613/5000000000 : ℝ)*x 0 + (720694073/2000000000 : ℝ)*x 1 + (-1669059781/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2837632613/5000000000 : ℝ)^73 ≤ (24204697036543/50000000000000 : ℝ)^57 := by
    have hnat : (2837632613 : ℕ)^73*50000000000000^57 ≤ 24204697036543^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2837632613 5000000000 24204697036543 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (720694073/2000000000 : ℝ)^73 ≤ (1352887715833/5000000000000 : ℝ)^57 := by
    have hnat : (720694073 : ℕ)^73*5000000000000^57 ≤ 1352887715833^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      720694073 2000000000 1352887715833 5000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1669059781/5000000000 : ℝ)^73 ≤ (24532851599281/100000000000000 : ℝ)^57 := by
    have hnat : (1669059781 : ℕ)^73*100000000000000^57 ≤ 24532851599281^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1669059781 5000000000 24532851599281 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2837632613/5000000000 : ℝ), (720694073/2000000000 : ℝ), (-1669059781/5000000000 : ℝ)] ![(24204697036543/50000000000000 : ℝ), (1352887715833/5000000000000 : ℝ), (24532851599281/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2837632613/5000000000 : ℝ)|^73 ≤ (24204697036543/50000000000000 : ℝ)^57
        have hw : |(2837632613/5000000000 : ℝ)|=(2837632613/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(720694073/2000000000 : ℝ)|^73 ≤ (1352887715833/5000000000000 : ℝ)^57
        have hw : |(720694073/2000000000 : ℝ)|=(720694073/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1669059781/5000000000 : ℝ)|^73 ≤ (24532851599281/100000000000000 : ℝ)^57
        have hw : |(-1669059781/5000000000 : ℝ)|=(1669059781/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_22 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2135259629/5000000000 : ℝ)*x 0 + (-2193321483/5000000000 : ℝ)*x 1 + (1015905309/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2135259629/5000000000 : ℝ)^73 ≤ (33632253249031/100000000000000 : ℝ)^57 := by
    have hnat : (2135259629 : ℕ)^73*100000000000000^57 ≤ 33632253249031^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2135259629 5000000000 33632253249031 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (2193321483/5000000000 : ℝ)^73 ≤ (870198243263/2500000000000 : ℝ)^57 := by
    have hnat : (2193321483 : ℕ)^73*2500000000000^57 ≤ 870198243263^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2193321483 5000000000 870198243263 2500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1015905309/2500000000 : ℝ)^73 ≤ (15779908501041/50000000000000 : ℝ)^57 := by
    have hnat : (1015905309 : ℕ)^73*50000000000000^57 ≤ 15779908501041^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1015905309 2500000000 15779908501041 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2135259629/5000000000 : ℝ), (-2193321483/5000000000 : ℝ), (1015905309/2500000000 : ℝ)] ![(33632253249031/100000000000000 : ℝ), (870198243263/2500000000000 : ℝ), (15779908501041/50000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2135259629/5000000000 : ℝ)|^73 ≤ (33632253249031/100000000000000 : ℝ)^57
        have hw : |(2135259629/5000000000 : ℝ)|=(2135259629/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-2193321483/5000000000 : ℝ)|^73 ≤ (870198243263/2500000000000 : ℝ)^57
        have hw : |(-2193321483/5000000000 : ℝ)|=(2193321483/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1015905309/2500000000 : ℝ)|^73 ≤ (15779908501041/50000000000000 : ℝ)^57
        have hw : |(1015905309/2500000000 : ℝ)|=(1015905309/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s0_25 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (2361700889/2500000000 : ℝ)*x 0 + (-767241297/10000000000 : ℝ)*x 1 + (-348256303/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2361700889/2500000000 : ℝ)^73 ≤ (92970958430951/100000000000000 : ℝ)^57 := by
    have hnat : (2361700889 : ℕ)^73*100000000000000^57 ≤ 92970958430951^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2361700889 2500000000 92970958430951 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (767241297/10000000000 : ℝ)^73 ≤ (3731903616831/100000000000000 : ℝ)^57 := by
    have hnat : (767241297 : ℕ)^73*100000000000000^57 ≤ 3731903616831^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      767241297 10000000000 3731903616831 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (348256303/5000000000 : ℝ)^73 ≤ (412142241783/12500000000000 : ℝ)^57 := by
    have hnat : (348256303 : ℕ)^73*12500000000000^57 ≤ 412142241783^57*5000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      348256303 5000000000 412142241783 12500000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(2361700889/2500000000 : ℝ), (-767241297/10000000000 : ℝ), (-348256303/5000000000 : ℝ)] ![(92970958430951/100000000000000 : ℝ), (3731903616831/100000000000000 : ℝ), (412142241783/12500000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(2361700889/2500000000 : ℝ)|^73 ≤ (92970958430951/100000000000000 : ℝ)^57
        have hw : |(2361700889/2500000000 : ℝ)|=(2361700889/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-767241297/10000000000 : ℝ)|^73 ≤ (3731903616831/100000000000000 : ℝ)^57
        have hw : |(-767241297/10000000000 : ℝ)|=(767241297/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-348256303/5000000000 : ℝ)|^73 ≤ (412142241783/12500000000000 : ℝ)^57
        have hw : |(-348256303/5000000000 : ℝ)|=(348256303/5000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s1_0 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (-2633438441/10000000000 : ℝ)*x 0 + (-497974973/1000000000 : ℝ)*x 1 + (-497974973/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (2633438441/10000000000 : ℝ)^73 ≤ (18107688221631/100000000000000 : ℝ)^57 := by
    have hnat : (2633438441 : ℕ)^73*100000000000000^57 ≤ 18107688221631^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      2633438441 10000000000 18107688221631 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (497974973/1000000000 : ℝ)^73 ≤ (4094615588261/10000000000000 : ℝ)^57 := by
    have hnat : (497974973 : ℕ)^73*10000000000000^57 ≤ 4094615588261^57*1000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      497974973 1000000000 4094615588261 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (497974973/1000000000 : ℝ)^73 ≤ (4094615588261/10000000000000 : ℝ)^57 := by
    have hnat : (497974973 : ℕ)^73*10000000000000^57 ≤ 4094615588261^57*1000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      497974973 1000000000 4094615588261 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(-2633438441/10000000000 : ℝ), (-497974973/1000000000 : ℝ), (-497974973/1000000000 : ℝ)] ![(18107688221631/100000000000000 : ℝ), (4094615588261/10000000000000 : ℝ), (4094615588261/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(-2633438441/10000000000 : ℝ)|^73 ≤ (18107688221631/100000000000000 : ℝ)^57
        have hw : |(-2633438441/10000000000 : ℝ)|=(2633438441/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-497974973/1000000000 : ℝ)|^73 ≤ (4094615588261/10000000000000 : ℝ)^57
        have hw : |(-497974973/1000000000 : ℝ)|=(497974973/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-497974973/1000000000 : ℝ)|^73 ≤ (4094615588261/10000000000000 : ℝ)^57
        have hw : |(-497974973/1000000000 : ℝ)|=(497974973/1000000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s1_1 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (908609581/2000000000 : ℝ)*x 0 + (1021871213/2500000000 : ℝ)*x 1 + (-1021871213/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (908609581/2000000000 : ℝ)^73 ≤ (1820262873561/5000000000000 : ℝ)^57 := by
    have hnat : (908609581 : ℕ)^73*5000000000000^57 ≤ 1820262873561^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      908609581 2000000000 1820262873561 5000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1021871213/2500000000 : ℝ)^73 ≤ (31797371256029/100000000000000 : ℝ)^57 := by
    have hnat : (1021871213 : ℕ)^73*100000000000000^57 ≤ 31797371256029^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1021871213 2500000000 31797371256029 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1021871213/2500000000 : ℝ)^73 ≤ (31797371256029/100000000000000 : ℝ)^57 := by
    have hnat : (1021871213 : ℕ)^73*100000000000000^57 ≤ 31797371256029^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1021871213 2500000000 31797371256029 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(908609581/2000000000 : ℝ), (1021871213/2500000000 : ℝ), (-1021871213/2500000000 : ℝ)] ![(1820262873561/5000000000000 : ℝ), (31797371256029/100000000000000 : ℝ), (31797371256029/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(908609581/2000000000 : ℝ)|^73 ≤ (1820262873561/5000000000000 : ℝ)^57
        have hw : |(908609581/2000000000 : ℝ)|=(908609581/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(1021871213/2500000000 : ℝ)|^73 ≤ (31797371256029/100000000000000 : ℝ)^57
        have hw : |(1021871213/2500000000 : ℝ)|=(1021871213/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-1021871213/2500000000 : ℝ)|^73 ≤ (31797371256029/100000000000000 : ℝ)^57
        have hw : |(-1021871213/2500000000 : ℝ)|=(1021871213/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s1_2 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (908609581/2000000000 : ℝ)*x 0 + (-1021871213/2500000000 : ℝ)*x 1 + (1021871213/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (908609581/2000000000 : ℝ)^73 ≤ (1820262873561/5000000000000 : ℝ)^57 := by
    have hnat : (908609581 : ℕ)^73*5000000000000^57 ≤ 1820262873561^57*2000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      908609581 2000000000 1820262873561 5000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (1021871213/2500000000 : ℝ)^73 ≤ (31797371256029/100000000000000 : ℝ)^57 := by
    have hnat : (1021871213 : ℕ)^73*100000000000000^57 ≤ 31797371256029^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1021871213 2500000000 31797371256029 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (1021871213/2500000000 : ℝ)^73 ≤ (31797371256029/100000000000000 : ℝ)^57 := by
    have hnat : (1021871213 : ℕ)^73*100000000000000^57 ≤ 31797371256029^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      1021871213 2500000000 31797371256029 100000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(908609581/2000000000 : ℝ), (-1021871213/2500000000 : ℝ), (1021871213/2500000000 : ℝ)] ![(1820262873561/5000000000000 : ℝ), (31797371256029/100000000000000 : ℝ), (31797371256029/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(908609581/2000000000 : ℝ)|^73 ≤ (1820262873561/5000000000000 : ℝ)^57
        have hw : |(908609581/2000000000 : ℝ)|=(908609581/2000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-1021871213/2500000000 : ℝ)|^73 ≤ (31797371256029/100000000000000 : ℝ)^57
        have hw : |(-1021871213/2500000000 : ℝ)|=(1021871213/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(1021871213/2500000000 : ℝ)|^73 ≤ (31797371256029/100000000000000 : ℝ)^57
        have hw : |(1021871213/2500000000 : ℝ)|=(1021871213/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_support_c311046_s1_6 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ)) (x : Fin 3 → ℝ) :
    (6332071381/10000000000 : ℝ)*x 0 + (-770564531/2500000000 : ℝ)*x 1 + (-770564531/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have power0 : (6332071381/10000000000 : ℝ)^73 ≤ (27848984584787/50000000000000 : ℝ)^57 := by
    have hnat : (6332071381 : ℕ)^73*50000000000000^57 ≤ 27848984584787^57*10000000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      6332071381 10000000000 27848984584787 50000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power1 : (770564531/2500000000 : ℝ)^73 ≤ (2215101540813/10000000000000 : ℝ)^57 := by
    have hnat : (770564531 : ℕ)^73*10000000000000^57 ≤ 2215101540813^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      770564531 2500000000 2215101540813 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have power2 : (770564531/2500000000 : ℝ)^73 ≤ (2215101540813/10000000000000 : ℝ)^57 := by
    have hnat : (770564531 : ℕ)^73*10000000000000^57 ≤ 2215101540813^57*2500000000^73 := by decide +kernel
    have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
      770564531 2500000000 2215101540813 10000000000000 73 57 (by decide) (by decide) hnat
    simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (73/16 : ℝ)) 73 57 (by norm_num)
    (by linarith only [hpa]) (by norm_num) hpb (by norm_num) ![(6332071381/10000000000 : ℝ), (-770564531/2500000000 : ℝ), (-770564531/2500000000 : ℝ)] ![(27848984584787/50000000000000 : ℝ), (2215101540813/10000000000000 : ℝ), (2215101540813/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by
      intro i
      fin_cases i
      · change |(6332071381/10000000000 : ℝ)|^73 ≤ (27848984584787/50000000000000 : ℝ)^57
        have hw : |(6332071381/10000000000 : ℝ)|=(6332071381/10000000000 : ℝ) := by norm_num
        rw [hw]
        exact power0
      · change |(-770564531/2500000000 : ℝ)|^73 ≤ (2215101540813/10000000000000 : ℝ)^57
        have hw : |(-770564531/2500000000 : ℝ)|=(770564531/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power1
      · change |(-770564531/2500000000 : ℝ)|^73 ≤ (2215101540813/10000000000000 : ℝ)^57
        have hw : |(-770564531/2500000000 : ℝ)|=(770564531/2500000000 : ℝ) := by norm_num
        rw [hw]
        exact power2
      )
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
theorem collision_c311046 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, false]]) : False := by
  let N : Fin 3 → ℝ := fun j => lpNorm p (X j)
  let P : Fin 3 → ℝ := fun i => lpNorm p (pair X i)
  let T : ℝ := lpNorm p (total X)
  have f : RawLinearData _ _ X N P T := raw_linear_data (by linarith : (1 : ℝ) ≤ p) X hX.raw
  have bounds := raw_linear_data_bounds f (by norm_num)
  have main0 : (19517/25000 : ℝ)*P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.main 0
    change (19517/25000 : ℝ)*P 0 ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order0 : 0 ≤ ((1 : ℝ)*(X 1 2+X 2 2)) ∧ ((1 : ℝ)*(X 1 2+X 2 2)) ≤ ((1 : ℝ)*(X 1 1+X 2 1)) ∧ ((1 : ℝ)*(X 1 1+X 2 1)) ≤ ((1 : ℝ)*(X 1 0+X 2 0)) := by
    have hh := hX.ordered 0
    change 0 ≤ ((1 : ℝ)*pair X 0 2) ∧ ((1 : ℝ)*pair X 0 2) ≤ ((1 : ℝ)*pair X 0 1) ∧ ((1 : ℝ)*pair X 0 1) ≤ ((1 : ℝ)*pair X 0 0) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main1 : (19517/25000 : ℝ)*P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.main 1
    change (19517/25000 : ℝ)*P 1 ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order1 : 0 ≤ ((1 : ℝ)*(X 0 2+X 2 2)) ∧ ((1 : ℝ)*(X 0 2+X 2 2)) ≤ ((1 : ℝ)*(X 0 0+X 2 0)) ∧ ((1 : ℝ)*(X 0 0+X 2 0)) ≤ ((-1 : ℝ)*(X 0 1+X 2 1)) := by
    have hh := hX.ordered 1
    change 0 ≤ ((1 : ℝ)*pair X 1 2) ∧ ((1 : ℝ)*pair X 1 2) ≤ ((1 : ℝ)*pair X 1 0) ∧ ((1 : ℝ)*pair X 1 0) ≤ ((-1 : ℝ)*pair X 1 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have main2 : (19517/25000 : ℝ)*P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.main 2
    change (19517/25000 : ℝ)*P 2 ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have order2 : 0 ≤ ((1 : ℝ)*(X 0 1+X 1 1)) ∧ ((1 : ℝ)*(X 0 1+X 1 1)) ≤ ((1 : ℝ)*(X 0 0+X 1 0)) ∧ ((1 : ℝ)*(X 0 0+X 1 0)) ≤ ((-1 : ℝ)*(X 0 2+X 1 2)) := by
    have hh := hX.ordered 2
    change 0 ≤ ((1 : ℝ)*pair X 2 1) ∧ ((1 : ℝ)*pair X 2 1) ≤ ((1 : ℝ)*pair X 2 0) ∧ ((1 : ℝ)*pair X 2 0) ≤ ((-1 : ℝ)*pair X 2 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have base3 : ((1 : ℝ)*N 1+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have base12 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    linarith only [(f.coord 0 2).1]
  have base18 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    linarith only [(f.coord 1 2).1]
  have base25 : ((1 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    linarith only [(f.coord 2 2).2]
  have base39 : ((-1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.1]
  have base40 : ((-1 : ℝ)*X 1 1+(1 : ℝ)*X 1 2+(-1 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order0.2.1]
  have base43 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 2+(1 : ℝ)*P 1) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 1,f.sum]
  have base49 : ((-1 : ℝ)*X 0 2+(-1 : ℝ)*X 2 2) ≤ (0 : ℝ) := by
    linarith only [order1.1]
  have base53 : ((-1 : ℝ)*N 0+(-1 : ℝ)*N 1+(1 : ℝ)*P 2) ≤ (0 : ℝ) := by
    linarith only [f.Ptriangle 2,f.sum]
  have base59 : ((-1 : ℝ)*X 0 1+(-1 : ℝ)*X 1 1) ≤ (0 : ℝ) := by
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
  have s0_pow0 : (1 : ℝ) ^ (71/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^71 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^71*1^16 ≤ 1^16*1^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner0a : (2 : ℝ) ≤ (2338125084112429/2000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (2338125084112429/2000000000000000 : ℝ)^71 := by
      have hnat : (2 : ℕ)^16*2000000000000000^71 ≤ 2338125084112429^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2338125084112429 2000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2338125084112429/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner0b : (3 : ℝ) ≤ (12809149154094097/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12809149154094097/10000000000000000 : ℝ)^71 := by
      have hnat : (3 : ℕ)^16*10000000000000000^71 ≤ 12809149154094097^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12809149154094097 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12809149154094097/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s0_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (338125084112429/2000000000000000 : ℝ)) (beta := (69907733345747/625000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow0,s0_corner0a]) (by linarith only [s0_pow0,s0_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (1 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order0.2.2])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow1 : (1 : ℝ) ^ (71/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^71 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^71*1^16 ≤ 1^16*1^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner1a : (2 : ℝ) ≤ (2338125084112429/2000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (2338125084112429/2000000000000000 : ℝ)^71 := by
      have hnat : (2 : ℕ)^16*2000000000000000^71 ≤ 2338125084112429^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2338125084112429 2000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2338125084112429/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner1b : (3 : ℝ) ≤ (12809149154094097/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12809149154094097/10000000000000000 : ℝ)^71 := by
      have hnat : (3 : ℕ)^16*10000000000000000^71 ≤ 12809149154094097^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12809149154094097 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12809149154094097/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s0_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (338125084112429/2000000000000000 : ℝ)) (beta := (69907733345747/625000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow1,s0_corner1a]) (by linarith only [s0_pow1,s0_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order1.2.2])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s0_pow2 : (1 : ℝ) ^ (71/16 : ℝ) ≤ (1 : ℝ) := by
    have hpowers : (1 : ℝ)^71 ≤ (1 : ℝ)^16 := by
      have hnat : (1 : ℕ)^71*1^16 ≤ 1^16*1^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        1 1 1 1 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner2a : (2 : ℝ) ≤ (2338125084112429/2000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (2 : ℝ)^16 ≤ (2338125084112429/2000000000000000 : ℝ)^71 := by
      have hnat : (2 : ℕ)^16*2000000000000000^71 ≤ 2338125084112429^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        2 1 2338125084112429 2000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (2338125084112429/2000000000000000 : ℝ)) (X := (2 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s0_corner2b : (3 : ℝ) ≤ (12809149154094097/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (3 : ℝ)^16 ≤ (12809149154094097/10000000000000000 : ℝ)^71 := by
      have hnat : (3 : ℕ)^16*10000000000000000^71 ≤ 12809149154094097^71*1^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        3 1 12809149154094097 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (12809149154094097/10000000000000000 : ℝ)) (X := (3 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s0_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (1 : ℝ)) (alpha := (338125084112429/2000000000000000 : ℝ)) (beta := (69907733345747/625000000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s0_pow2,s0_corner2a]) (by linarith only [s0_pow2,s0_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (1 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [order2.2.2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(338125084112429/2000000000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(69907733345747/625000000000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s0_0 : ((-1137914483/10000000000 : ℝ)*X 0 0+(-2768714219/5000000000 : ℝ)*X 0 1+(-5537428441/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_1 : ((1195990897/2500000000 : ℝ)*X 1 0+(3961943307/10000000000 : ℝ)*X 1 1+(-792388661/2000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_2 : ((1195990897/2500000000 : ℝ)*X 2 0+(-3961943307/10000000000 : ℝ)*X 2 1+(792388661/2000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_3 : ((1 : ℝ)*X 1 0+(1 : ℝ)*X 2 0+(-1 : ℝ)*P 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_3 p hpa hpb (pair X 0)
    change _ ≤ P 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_7 : ((-290110899/2500000000 : ℝ)*X 0 0+(-2918255411/5000000000 : ℝ)*X 0 1+(-5219012193/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_7 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_8 : ((923423911/2000000000 : ℝ)*X 1 0+(4678677537/10000000000 : ℝ)*X 1 1+(-3390805939/10000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_8 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_9 : ((2308559679/5000000000 : ℝ)*X 2 0+(-1655718449/5000000000 : ℝ)*X 2 1+(2375396821/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_9 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_13 : ((8210905267/10000000000 : ℝ)*X 0 0+(-312166239/2500000000 : ℝ)*X 0 1+(-2314411317/10000000000 : ℝ)*X 0 2+(8210905267/10000000000 : ℝ)*X 1 0+(-312166239/2500000000 : ℝ)*X 1 1+(-2314411317/10000000000 : ℝ)*X 1 2+(8210905267/10000000000 : ℝ)*X 2 0+(-312166239/2500000000 : ℝ)*X 2 1+(-2314411317/10000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_13 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_14 : ((-37013491/1250000000 : ℝ)*X 0 0+(-5489570421/10000000000 : ℝ)*X 0 1+(-1511754523/2500000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_14 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_15 : ((1067629639/2500000000 : ℝ)*X 1 0+(406362099/1000000000 : ℝ)*X 1 1+(-68541311/156250000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_15 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_16 : ((5675264959/10000000000 : ℝ)*X 2 0+(-3338119229/10000000000 : ℝ)*X 2 1+(1801735497/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_16 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_19 : ((377872153/400000000 : ℝ)*X 0 0+(-348256207/5000000000 : ℝ)*X 0 1+(-38362047/500000000 : ℝ)*X 0 2+(377872153/400000000 : ℝ)*X 1 0+(-348256207/5000000000 : ℝ)*X 1 1+(-38362047/500000000 : ℝ)*X 1 2+(377872153/400000000 : ℝ)*X 2 0+(-348256207/5000000000 : ℝ)*X 2 1+(-38362047/500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_19 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_20 : ((-37013449/1250000000 : ℝ)*X 0 0+(-6047018707/10000000000 : ℝ)*X 0 1+(-5489569937/10000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_20 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_21 : ((2837632613/5000000000 : ℝ)*X 1 0+(720694073/2000000000 : ℝ)*X 1 1+(-1669059781/5000000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_21 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_22 : ((2135259629/5000000000 : ℝ)*X 2 0+(-2193321483/5000000000 : ℝ)*X 2 1+(1015905309/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_22 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s0_25 : ((2361700889/2500000000 : ℝ)*X 0 0+(-767241297/10000000000 : ℝ)*X 0 1+(-348256303/5000000000 : ℝ)*X 0 2+(2361700889/2500000000 : ℝ)*X 1 0+(-767241297/10000000000 : ℝ)*X 1 1+(-348256303/5000000000 : ℝ)*X 1 2+(2361700889/2500000000 : ℝ)*X 2 0+(-767241297/10000000000 : ℝ)*X 2 1+(-348256303/5000000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s0_25 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have ratio_s0_0 : (0 : ℝ) ≤ ((9169/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9169/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (6022978316750084487969/500000000000000000000000000 : ℝ) := by norm_num
    linear_combination (327737/1000000000000 : ℝ)*(base3) + (936491711031/1000000000000 : ℝ)*(base39) + (69984477/976562500 : ℝ)*(base49) + (434203/250000000000 : ℝ)*(base59) + (1699763237913/500000000000 : ℝ)*(major_s0_0) + (1699763237913/500000000000 : ℝ)*(major_s0_1) + (1699763237913/500000000000 : ℝ)*(major_s0_2) + (11822903/1000000000000 : ℝ)*(sp_s0_1) + (4730556179601/1000000000000 : ℝ)*(sp_s0_7) + (2365197800559/500000000000 : ℝ)*(sp_s0_8) + (473041984171/100000000000 : ℝ)*(sp_s0_9) + (206849242899/100000000000 : ℝ)*(sp_s0_13) + (149083317/1000000000000 : ℝ)*(sp_s0_15) + (136337891/1000000000000 : ℝ)*(sp_s0_22) + (2068492756727/1000000000000 : ℝ)*(f.failure) + (4730556179601/1000000000000 : ℝ)*(f.sum) + (177380510620677/500000000000000000000000000 : ℝ)*base63 + (219990537856489/312500000000000000000000000 : ℝ)*base64 + (187236214075239/312500000000000000000000000 : ℝ)*base66 + (487076863720677/1000000000000000000000000000 : ℝ)*base69 + (1901400988600439/5000000000000000000000000000 : ℝ)*base70 + (11677185674761/312500000000000000000000000 : ℝ)*base73 + (621599028520677/1000000000000000000000000000 : ℝ)*base75 + (302277760079323/1000000000000000000000000000 : ℝ)*base76 + (13356115424761/156250000000000000000000000 : ℝ)*base79 + (7751/25000000000000000 : ℝ)*base86 + (7751/25000000000000000 : ℝ)*base88 + (7751/25000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s0_1 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-8377/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-8377/20000 : ℝ)*X 2 1) := by
    have hcertificate_margin : (0 : ℝ) ≤ (20436800591623633230969/5000000000000000000000000000 : ℝ) := by norm_num
    linear_combination (4358447/1000000000000 : ℝ)*(base12) + (22645324757/62500000000 : ℝ)*(base39) + (65019/62500000000 : ℝ)*(base59) + (3110930992173/250000000000 : ℝ)*(major_s0_0) + (5115742758297/1000000000000 : ℝ)*(major_s0_1) + (5115742758297/1000000000000 : ℝ)*(major_s0_2) + (5664579/250000000000 : ℝ)*(sp_s0_0) + (12085993/1000000000000 : ℝ)*(sp_s0_1) + (1465596242079/200000000000 : ℝ)*(sp_s0_3) + (9128753/1000000000000 : ℝ)*(sp_s0_9) + (1779676725277/250000000000 : ℝ)*(sp_s0_14) + (7118721831877/1000000000000 : ℝ)*(sp_s0_15) + (3559362394559/500000000000 : ℝ)*(sp_s0_16) + (622550047253/200000000000 : ℝ)*(sp_s0_19) + (622550047253/200000000000 : ℝ)*(f.failure) + (711873391787/100000000000 : ℝ)*(f.sum) + (169850643273413/1000000000000000000000000000 : ℝ)*base63 + (239797815537859/625000000000000000000000000 : ℝ)*base65 + (335115928412859/625000000000000000000000000 : ℝ)*base67 + (455995296373413/2000000000000000000000000000 : ℝ)*base69 + (716428027992521/2500000000000000000000000000 : ℝ)*base71 + (14066654697839/39062500000000000000000000 : ℝ)*base73 + (496601551626587/2000000000000000000000000000 : ℝ)*base74 + (122236647318217/500000000000000000000000000 : ℝ)*base77 + (113164479640783/625000000000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base81 + (1/1000000000000 : ℝ)*base85 + (989/5000000000000000 : ℝ)*base86 + (989/5000000000000000 : ℝ)*base88 + (989/5000000000000000 : ℝ)*base90 + hcertificate_margin
  have ratio_s0_2 : (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-8377/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-8377/20000 : ℝ)*X 1 2) := by
    have hcertificate_margin : (0 : ℝ) ≤ (5289798306273552944679/1250000000000000000000000000 : ℝ) := by norm_num
    linear_combination (943194202501/1000000000000 : ℝ)*(base39) + (935143/1000000000000 : ℝ)*(base49) + (939721/1000000000000 : ℝ)*(base59) + (20751947883/2000000000 : ℝ)*(major_s0_0) + (5115751579689/1000000000000 : ℝ)*(major_s0_1) + (5115751579689/1000000000000 : ℝ)*(major_s0_2) + (2192179/500000000000 : ℝ)*(sp_s0_2) + (5260222361811/1000000000000 : ℝ)*(sp_s0_3) + (42339813/1000000000000 : ℝ)*(sp_s0_7) + (5234301/200000000000 : ℝ)*(sp_s0_8) + (889837975647/125000000000 : ℝ)*(sp_s0_20) + (1779679993371/250000000000 : ℝ)*(sp_s0_21) + (7118741760631/1000000000000 : ℝ)*(sp_s0_22) + (3112755603773/1000000000000 : ℝ)*(sp_s0_25) + (3112755603773/1000000000000 : ℝ)*(f.failure) + (7118746144989/1000000000000 : ℝ)*(f.sum) + (139729924054581/1000000000000000000000000000 : ℝ)*base63 + (416721290920183/625000000000000000000000000 : ℝ)*base65 + (170508725920183/625000000000000000000000000 : ℝ)*base67 + (287339660545419/2000000000000000000000000000 : ℝ)*base68 + (774543359060107/2500000000000000000000000000 : ℝ)*base71 + (219227141863/625000000000000000000000 : ℝ)*base73 + (214127789145419/2000000000000000000000000000 : ℝ)*base74 + (1349951351007/4000000000000000000000000 : ℝ)*base77 + (25266730216817/625000000000000000000000000 : ℝ)*base78 + (3749/25000000000000000 : ℝ)*base86 + (3749/25000000000000000 : ℝ)*base88 + (3749/25000000000000000 : ℝ)*base90 + hcertificate_margin
  have s1_pow0 : (9169/100000 : ℝ) ^ (71/16 : ℝ) ≤ (2484870464271667/100000000000000000000 : ℝ) := by
    have hpowers : (9169/100000 : ℝ)^71 ≤ (2484870464271667/100000000000000000000 : ℝ)^16 := by
      have hnat : (9169 : ℕ)^71*100000000000000000000^16 ≤ 2484870464271667^16*100000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        9169 100000 2484870464271667 100000000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (9169/100000 : ℝ)) (X := (2484870464271667/100000000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner0a : (100002484870464271667/100000000000000000000 : ℝ) ≤ (200001119930839/200000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (100002484870464271667/100000000000000000000 : ℝ)^16 ≤ (200001119930839/200000000000000 : ℝ)^71 := by
      have hnat : (100002484870464271667 : ℕ)^16*200000000000000^71 ≤ 200001119930839^71*100000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        100002484870464271667 100000000000000000000 200001119930839 200000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (200001119930839/200000000000000 : ℝ)) (X := (100002484870464271667/100000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner0b : (50002484870464271667/50000000000000000000 : ℝ) ≤ (10000111992006059/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (50002484870464271667/50000000000000000000 : ℝ)^16 ≤ (10000111992006059/10000000000000000 : ℝ)^71 := by
      have hnat : (50002484870464271667 : ℕ)^16*10000000000000000^71 ≤ 10000111992006059^71*50000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        50002484870464271667 50000000000000000000 10000111992006059 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10000111992006059/10000000000000000 : ℝ)) (X := (50002484870464271667/50000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s1_0 : P 0 ≤ ((1 : ℝ)*(X 1 0+X 2 0))+(1119930839/18338000000000 : ℝ)*((1 : ℝ)*(X 1 1+X 2 1))+(55995464109/916900000000000 : ℝ)*((1 : ℝ)*(X 1 2+X 2 2)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (9169/100000 : ℝ)) (alpha := (1119930839/18338000000000 : ℝ)) (beta := (55995464109/916900000000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow0,s1_corner0a]) (by linarith only [s1_pow0,s1_corner0b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, false]] hX 0 (by
        change ((1 : ℝ)*pair X 0 1) ≤ (9169/100000 : ℝ)*((1 : ℝ)*pair X 0 0)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_0])
    change lpNorm p (pair X 0) ≤ ((1 : ℝ)*pair X 0 0)+(1119930839/18338000000000 : ℝ)*((1 : ℝ)*pair X 0 1)+(55995464109/916900000000000 : ℝ)*((1 : ℝ)*pair X 0 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow1 : (8377/20000 : ℝ) ^ (71/16 : ℝ) ≤ (525804974082598417/25000000000000000000 : ℝ) := by
    have hpowers : (8377/20000 : ℝ)^71 ≤ (525804974082598417/25000000000000000000 : ℝ)^16 := by
      have hnat : (8377 : ℕ)^71*25000000000000000000^16 ≤ 525804974082598417^16*20000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8377 20000 525804974082598417 25000000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8377/20000 : ℝ)) (X := (525804974082598417/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner1a : (25525804974082598417/25000000000000000000 : ℝ) ≤ (10047015134547989/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (25525804974082598417/25000000000000000000 : ℝ)^16 ≤ (10047015134547989/10000000000000000 : ℝ)^71 := by
      have hnat : (25525804974082598417 : ℕ)^16*10000000000000000^71 ≤ 10047015134547989^71*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25525804974082598417 25000000000000000000 10047015134547989 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10047015134547989/10000000000000000 : ℝ)) (X := (25525804974082598417/25000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner1b : (13025804974082598417/12500000000000000000 : ℝ) ≤ (10093285932886077/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (13025804974082598417/12500000000000000000 : ℝ)^16 ≤ (10093285932886077/10000000000000000 : ℝ)^71 := by
      have hnat : (13025804974082598417 : ℕ)^16*10000000000000000^71 ≤ 10093285932886077^71*12500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13025804974082598417 12500000000000000000 10093285932886077 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10093285932886077/10000000000000000 : ℝ)) (X := (13025804974082598417/12500000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s1_1 : P 1 ≤ ((-1 : ℝ)*(X 0 1+X 2 1))+(47015134547989/4188500000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 2 0))+(5783849792261/523562500000000 : ℝ)*((1 : ℝ)*(X 0 2+X 2 2)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (8377/20000 : ℝ)) (alpha := (47015134547989/4188500000000000 : ℝ)) (beta := (5783849792261/523562500000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow1,s1_corner1a]) (by linarith only [s1_pow1,s1_corner1b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, false]] hX 1 (by
        change ((1 : ℝ)*pair X 1 0) ≤ (8377/20000 : ℝ)*((-1 : ℝ)*pair X 1 1)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_1])
    change lpNorm p (pair X 1) ≤ ((-1 : ℝ)*pair X 1 1)+(47015134547989/4188500000000000 : ℝ)*((1 : ℝ)*pair X 1 0)+(5783849792261/523562500000000 : ℝ)*((1 : ℝ)*pair X 1 2) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have s1_pow2 : (8377/20000 : ℝ) ^ (71/16 : ℝ) ≤ (525804974082598417/25000000000000000000 : ℝ) := by
    have hpowers : (8377/20000 : ℝ)^71 ≤ (525804974082598417/25000000000000000000 : ℝ)^16 := by
      have hnat : (8377 : ℕ)^71*25000000000000000000^16 ≤ 525804974082598417^16*20000^71 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        8377 20000 525804974082598417 25000000000000000000 71 16 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := rpow_le_of_pow_le (x := (8377/20000 : ℝ)) (X := (525804974082598417/25000000000000000000 : ℝ)) (by norm_num) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner2a : (25525804974082598417/25000000000000000000 : ℝ) ≤ (10047015134547989/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (25525804974082598417/25000000000000000000 : ℝ)^16 ≤ (10047015134547989/10000000000000000 : ℝ)^71 := by
      have hnat : (25525804974082598417 : ℕ)^16*10000000000000000^71 ≤ 10047015134547989^71*25000000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        25525804974082598417 25000000000000000000 10047015134547989 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10047015134547989/10000000000000000 : ℝ)) (X := (25525804974082598417/25000000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have s1_corner2b : (13025804974082598417/12500000000000000000 : ℝ) ≤ (10093285932886077/10000000000000000 : ℝ) ^ (71/16 : ℝ) := by
    have hpowers : (13025804974082598417/12500000000000000000 : ℝ)^16 ≤ (10093285932886077/10000000000000000 : ℝ)^71 := by
      have hnat : (13025804974082598417 : ℕ)^16*10000000000000000^71 ≤ 10093285932886077^71*12500000000000000000^16 := by decide +kernel
      have hreal := HlawkaSchatten.DiagonalCutoff4.rational_powers_le
        13025804974082598417 12500000000000000000 10093285932886077 10000000000000000 16 71 (by decide) (by decide) hnat
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, div_one] using hreal
    have h := le_rpow_of_pow_le (x := (10093285932886077/10000000000000000 : ℝ)) (X := (13025804974082598417/12500000000000000000 : ℝ)) (by norm_num) 71 16 (by norm_num) hpowers
    exact h
  have major_s1_2 : P 2 ≤ ((-1 : ℝ)*(X 0 2+X 1 2))+(47015134547989/4188500000000000 : ℝ)*((1 : ℝ)*(X 0 0+X 1 0))+(5783849792261/523562500000000 : ℝ)*((1 : ℝ)*(X 0 1+X 1 1)) := by
    have hh := chart_majorant (a := (71/16 : ℝ)) (rho := (8377/20000 : ℝ)) (alpha := (47015134547989/4188500000000000 : ℝ)) (beta := (5783849792261/523562500000000 : ℝ))
      (by linarith only [hpa] : (1 : ℝ) ≤ p) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [s1_pow2,s1_corner2a]) (by linarith only [s1_pow2,s1_corner2b])
      X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, false]] hX 2 (by
        change ((1 : ℝ)*pair X 2 0) ≤ (8377/20000 : ℝ)*((-1 : ℝ)*pair X 2 2)
        simp only [pair0,pair1,pair2,Pi.add_apply]
        linarith only [ratio_s0_2])
    change lpNorm p (pair X 2) ≤ ((-1 : ℝ)*pair X 2 2)+(47015134547989/4188500000000000 : ℝ)*((1 : ℝ)*pair X 2 0)+(5783849792261/523562500000000 : ℝ)*((1 : ℝ)*pair X 2 1) at hh
    simpa only [P,pair0,pair1,pair2,Pi.add_apply] using hh
  have sp_s1_0 : ((-2633438441/10000000000 : ℝ)*X 0 0+(-497974973/1000000000 : ℝ)*X 0 1+(-497974973/1000000000 : ℝ)*X 0 2+(-1 : ℝ)*N 0) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s1_0 p hpa hpb (X 0)
    change _ ≤ N 0 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_1 : ((908609581/2000000000 : ℝ)*X 1 0+(1021871213/2500000000 : ℝ)*X 1 1+(-1021871213/2500000000 : ℝ)*X 1 2+(-1 : ℝ)*N 1) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s1_1 p hpa hpb (X 1)
    change _ ≤ N 1 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_2 : ((908609581/2000000000 : ℝ)*X 2 0+(-1021871213/2500000000 : ℝ)*X 2 1+(1021871213/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*N 2) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s1_2 p hpa hpb (X 2)
    change _ ≤ N 2 at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have sp_s1_6 : ((6332071381/10000000000 : ℝ)*X 0 0+(-770564531/2500000000 : ℝ)*X 0 1+(-770564531/2500000000 : ℝ)*X 0 2+(6332071381/10000000000 : ℝ)*X 1 0+(-770564531/2500000000 : ℝ)*X 1 1+(-770564531/2500000000 : ℝ)*X 1 2+(6332071381/10000000000 : ℝ)*X 2 0+(-770564531/2500000000 : ℝ)*X 2 1+(-770564531/2500000000 : ℝ)*X 2 2+(-1 : ℝ)*T) ≤ (0 : ℝ) := by
    have hh := collision_support_c311046_s1_6 p hpa hpb (total X)
    change _ ≤ T at hh
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at hh
    linarith only [hh]
  have hsep : (-85761/12500 : ℝ) < ((-41087/25000 : ℝ)*P 0+(-41087/25000 : ℝ)*P 1+(-41087/25000 : ℝ)*P 2+(1 : ℝ)*T) := by
    have hcertificate_margin : (-85761/12500 : ℝ) < (-32610834798559620699053102151459/4800544562500000000000000000000 : ℝ) := by norm_num
    linear_combination (5617/250000000000 : ℝ)*(base18) + (3869/500000000000 : ℝ)*(base25) + (819180076327/1000000000000 : ℝ)*(base39) + (102397510239/250000000000 : ℝ)*(base40) + (139411/1000000000000 : ℝ)*(base43) + (37898347009/200000000000 : ℝ)*(base49) + (124307/1000000000000 : ℝ)*(base53) + (94745859887/500000000000 : ℝ)*(base59) + (41087/25000 : ℝ)*(major_s1_0) + (1643479860589/1000000000000 : ℝ)*(major_s1_1) + (1643479875693/1000000000000 : ℝ)*(major_s1_2) + (2264384146143/1000000000000 : ℝ)*(sp_s1_0) + (452876852617/200000000000 : ℝ)*(sp_s1_1) + (283048032839/125000000000 : ℝ)*(sp_s1_2) + (1 : ℝ)*(sp_s1_6) + (2264384409861/1000000000000 : ℝ)*(f.sum) + (16616449726597/261781250000000000000000000 : ℝ)*base62 + (141704474750879/1047125000000000000000000000 : ℝ)*base64 + (9636000628833/1047125000000000000000000000 : ℝ)*base67 + (893604754595127/4188500000000000000000000000 : ℝ)*base69 + (221186347490351011/600068070312500000000000000000 : ℝ)*base70 + (2642407173851/4584500000000000000000000 : ℝ)*base72 + (542156940219521/4188500000000000000000000000 : ℝ)*base75 + (240465820517/2865312500000000000000000 : ℝ)*base76 + (6161364578230935001/4800544562500000000000000000000 : ℝ)*base79 + (1/1000000000000 : ℝ)*base82 + hcertificate_margin
  linarith only [hsep,f.failure]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]
theorem orderedChart_weaken {p k k' A A' d d' : ℝ}
    {X : Fin 3 → Fin 3 → ℝ} {orders : Fin 3 → Fin 3 → Fin 3}
    {signs : Fin 3 → Fin 3 → Bool} (hp : 1 ≤ p)
    (hX : OrderedChart p k A d X orders signs)
    (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    OrderedChart p k' A' d' X orders signs := by
  have hr := rawFrame_weaken_k hp hX.raw hk
  refine ⟨⟨hr.sum,hr.row_total,hr.total_one,hr.total_cap.trans hA,hr.linear_failure⟩,
    hX.permutation,?_,hX.ordered⟩
  intro i
  exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (hX.main i)
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p011_b025 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (c : Fin 88) (hlo : 46 ≤ c.val) (hhi : c.val < 54)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  have hc : c=46 ∨ c=47 ∨ c=48 ∨ c=49 ∨ c=50 ∨ c=51 ∨ c=52 ∨ c=53 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact collision_c311046 p hpa (by linarith only [hpb]) X hX
  · exact collision_c310047 p (by linarith only [hpa]) (by linarith only [hpb]) X (orderedChart_weaken
      (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
  · exact collision_c310048 p (by linarith only [hpa]) (by linarith only [hpb]) X (orderedChart_weaken
      (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
  · exact collision_c310049 p (by linarith only [hpa]) (by linarith only [hpb]) X (orderedChart_weaken
      (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
  · exact collision_c310050 p (by linarith only [hpa]) (by linarith only [hpb]) X (orderedChart_weaken
      (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
  · exact collision_c310051 p (by linarith only [hpa]) (by linarith only [hpb]) X (orderedChart_weaken
      (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
  · exact collision_c310052 p (by linarith only [hpa]) (by linarith only [hpb]) X (orderedChart_weaken
      (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
  · exact collision_c311053 p hpa (by linarith only [hpb]) X hX

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (c : Fin 88) (hlo : 46 ≤ c.val) (hhi : c.val < 54)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p011_b025 p hpa hpb c hlo hhi hn63 hn87 X hX

#print axioms solution
