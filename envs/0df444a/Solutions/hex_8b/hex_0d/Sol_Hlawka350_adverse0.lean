-- Prove2me | solution 1 for Hlawka350.adverse0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:57:17.795817+00:00
-- url     : https://prove2.me/submissions/0c3d2248-3ef7-451e-b7ac-7de8b4d5eaf4

import Theorems.hex_0b.hex_84.Thm_Hlawka350_advCommonp0
import Theorems.hex_d0.hex_48.Thm_Hlawka350_advCommonp1
import Theorems.hex_56.hex_6f.Thm_Hlawka350_advCommonp2
import Theorems.hex_38.hex_da.Thm_Hlawka350_advCommonp3
import Theorems.hex_0c.hex_9e.Thm_Hlawka350_advCommonp4
import Theorems.hex_35.hex_13.Thm_Hlawka350_advCommonp5
import Theorems.hex_b4.hex_e9.Thm_Hlawka350_advCommonp6
import Theorems.hex_c7.hex_4f.Thm_Hlawka350_advCommonp7
import Theorems.hex_c7.hex_ca.Thm_Hlawka350_advCommonp8
import Theorems.hex_1b.hex_54.Thm_Hlawka350_advCommonp9
import Theorems.hex_05.hex_44.Thm_Hlawka350_advCommonp10
import Theorems.hex_fc.hex_09.Thm_Hlawka350_advCommonp11
import Theorems.hex_4e.hex_97.Thm_Hlawka350_advCommonp12
import Theorems.hex_2a.hex_14.Thm_Hlawka350_advCommonp13
import Theorems.hex_d3.hex_8b.Thm_Hlawka350_advCommonp14
import Theorems.hex_51.hex_9d.Thm_Hlawka350_advCommonp15
import Theorems.hex_f0.hex_3a.Thm_Hlawka350_advCommonp16
import Theorems.hex_4a.hex_0e.Thm_Hlawka350_advCommonp17
import Theorems.hex_d7.hex_04.Thm_Hlawka350_advCommonp18
import Theorems.hex_a7.hex_5e.Thm_Hlawka350_advCommonp19
import Theorems.hex_45.hex_3f.Thm_Hlawka350_advCommonp20
import Theorems.hex_72.hex_b6.Thm_Hlawka350_advCommonp21
import Theorems.hex_2e.hex_1e.Thm_Hlawka350_advCommonp22
import Theorems.hex_61.hex_b1.Thm_Hlawka350_advCommonp23
import Theorems.hex_5f.hex_68.Thm_Hlawka350_advCommonp24
import Theorems.hex_34.hex_4d.Thm_Hlawka350_advCommonp25
import Theorems.hex_1d.hex_a1.Thm_Hlawka350_advCommonp26
import Theorems.hex_48.hex_56.Thm_Hlawka350_advCommonp27
import Theorems.hex_46.hex_77.Thm_Hlawka350_advCommonp28
import Theorems.hex_91.hex_e1.Thm_Hlawka350_advCommonp29
import Theorems.hex_4b.hex_16.Thm_Hlawka350_advCommonp30
import Theorems.hex_0e.hex_b9.Thm_Hlawka350_advCommonp31
import Theorems.hex_a3.hex_0c.Thm_Hlawka350_advCommonp32
import Theorems.hex_51.hex_75.Thm_Hlawka350_advCommonp33
import Theorems.hex_c7.hex_b3.Thm_Hlawka350_advCommonp34
import Theorems.hex_fc.hex_55.Thm_Hlawka350_advCommonp35
import Theorems.hex_ff.hex_db.Thm_Hlawka350_advCommonp36
import Theorems.hex_1e.hex_d7.Thm_Hlawka350_advCommonp37
import Theorems.hex_9c.hex_61.Thm_Hlawka350_advCommonp38
import Theorems.hex_d3.hex_38.Thm_Hlawka350_advCommonp39
import Theorems.hex_9f.hex_53.Thm_Hlawka350_advCommonp40
import Theorems.hex_4d.hex_4d.Thm_Hlawka350_advCommonp41
import Theorems.hex_9a.hex_fa.Thm_Hlawka350_advCommonp42
import Theorems.hex_1c.hex_03.Thm_Hlawka350_advCommonp43
import Theorems.hex_34.hex_7f.Thm_Hlawka350_advCommonp44
import Theorems.hex_76.hex_fc.Thm_Hlawka350_advCommonp45
import Theorems.hex_ae.hex_a6.Thm_Hlawka350_advCommonp46
import Theorems.hex_46.hex_6e.Thm_Hlawka350_advCommonp47
import Theorems.hex_74.hex_ad.Thm_Hlawka350_advCommonp48
import Theorems.hex_99.hex_6d.Thm_Hlawka350_advCommonp49
import Theorems.hex_1e.hex_36.Thm_Hlawka350_advCommonp50
import Theorems.hex_1f.hex_2f.Thm_Hlawka350_advCommonp51
import Theorems.hex_31.hex_21.Thm_Hlawka350_advCommonp52
import Theorems.hex_f7.hex_f8.Thm_Hlawka350_advCommonp53
import Theorems.hex_e9.hex_b1.Thm_Hlawka350_advCommonp54
import Theorems.hex_4e.hex_2c.Thm_Hlawka350_advCommonp55
import Theorems.hex_2f.hex_27.Thm_Hlawka350_advCommonp56
import Theorems.hex_78.hex_a9.Thm_Hlawka350_advCommonp57
import Theorems.hex_cb.hex_53.Thm_Hlawka350_advCommonp58
import Theorems.hex_e4.hex_71.Thm_Hlawka350_advCommonp59
import Theorems.hex_60.hex_27.Thm_Hlawka350_advCommonp60
import Theorems.hex_7e.hex_30.Thm_Hlawka350_advCommonp61
import Theorems.hex_28.hex_f1.Thm_Hlawka350_advCommonp62
import Theorems.hex_f6.hex_cb.Thm_Hlawka350_advCommonp63
import Theorems.hex_20.hex_c6.Thm_Hlawka350_advCommonp64
import Theorems.hex_3f.hex_df.Thm_Hlawka350_advCommonp65
import Theorems.hex_22.hex_8c.Thm_Hlawka350_advCommonp66
import Theorems.hex_ef.hex_f7.Thm_Hlawka350_advB0Span0p0
import Theorems.hex_59.hex_e8.Thm_Hlawka350_advB0Span0p1
import Theorems.hex_6b.hex_97.Thm_Hlawka350_advB0Span1p0
import Theorems.hex_8e.hex_05.Thm_Hlawka350_advB0Span1p1
import Theorems.hex_df.hex_1f.Thm_Hlawka350_advB0Span1p2
import Theorems.hex_ca.hex_4f.Thm_Hlawka350_advB0Span1p3
import Theorems.hex_93.hex_94.Thm_Hlawka350_advB0Span2p0
import Theorems.hex_a5.hex_fd.Thm_Hlawka350_advB0Span2p1
import Theorems.hex_00.hex_ba.Thm_Hlawka350_advB0Span2p2
import Theorems.hex_6f.hex_d2.Thm_Hlawka350_advB0Span2p3
import Theorems.hex_d3.hex_04.Thm_Hlawka350_advB0Span2p4
import Theorems.hex_94.hex_34.Thm_Hlawka350_advB0Span2p5
import Theorems.hex_54.hex_de.Thm_Hlawka350_advB0Span2p6
import Theorems.hex_61.hex_00.Thm_Hlawka350_advB0Span2p7
import Theorems.hex_ed.hex_3d.Thm_Hlawka350_advB0Span2p8
import Theorems.hex_72.hex_b8.Thm_Hlawka350_advB0Span2p9
import Theorems.hex_56.hex_b2.Thm_Hlawka350_advB0Span2p10
import Theorems.hex_f5.hex_58.Thm_Hlawka350_advB0Span2p11
import Theorems.hex_64.hex_22.Thm_Hlawka350_advB0Span2p12
import Theorems.hex_84.hex_db.Thm_Hlawka350_advB0Span2p13
import Theorems.hex_45.hex_08.Thm_Hlawka350_advB0Span2p14
import Theorems.hex_13.hex_a0.Thm_Hlawka350_advB0Span2p15
import Theorems.hex_78.hex_ce.Thm_Hlawka350_advB0Span2p16
import Theorems.hex_70.hex_03.Thm_Hlawka350_advB0Span2p17
import Theorems.hex_eb.hex_7e.Thm_Hlawka350_advB0Span2p18
import Theorems.hex_6c.hex_c3.Thm_Hlawka350_advB0Span2p19
import Theorems.hex_2e.hex_11.Thm_Hlawka350_advB0Span2p20
import Theorems.hex_cb.hex_8a.Thm_Hlawka350_advB0Span2p21
import Theorems.hex_f1.hex_85.Thm_Hlawka350_advB0Span2p22
import Theorems.hex_d5.hex_da.Thm_Hlawka350_advB0Span2p23
import Theorems.hex_f4.hex_c2.Thm_Hlawka350_advB0Span2p24
import Theorems.hex_66.hex_fb.Thm_Hlawka350_advB0Span2p25
import Theorems.hex_e9.hex_26.Thm_Hlawka350_advB0Span2p26
import Theorems.hex_be.hex_40.Thm_Hlawka350_advB0Span2p27
import Theorems.hex_68.hex_f5.Thm_Hlawka350_advB0Span3p0
import Theorems.hex_cb.hex_de.Thm_Hlawka350_advB0Span3p1
import Theorems.hex_6d.hex_cc.Thm_Hlawka350_advB0Span4p0
import Theorems.hex_eb.hex_58.Thm_Hlawka350_advB0Span4p1
import Theorems.hex_65.hex_03.Thm_Hlawka350_advB0Span5p0
import Theorems.hex_76.hex_14.Thm_Hlawka350_advB0Span5p1
import Theorems.hex_8a.hex_56.Thm_Hlawka350_advB0Span5p2
import Theorems.hex_e2.hex_a7.Thm_Hlawka350_advB0Span5p3
import Theorems.hex_ca.hex_7e.Thm_Hlawka350_advB0Span6p0
import Theorems.hex_c3.hex_65.Thm_Hlawka350_advB0Span6p1
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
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
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring

theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith

theorem normalized_failure_ratio_lt_envelope {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    K < scalarEnvelope p (lpNorm p (x + y + z)) := by
  have hp0 := zero_lt_one.trans hp
  have hn := failure_ne_zero hp.le hK x y z hf
  have hq0 := lpNorm_nonneg p (x + y + z)
  have hq1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hden := scalarEnvelope_denominator_pos hp0 hq0 hq1
  have hgap : 2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) ≤
      pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum, pairGap]
    linarith
  have hgap0 : 0 < pairGapSum (lpNorm p) x y z := hden.trans_le hgap
  have hR : K < (1 - lpNorm p (x + y + z)) / pairGapSum (lpNorm p) x y z := by
    rw [lt_div_iff₀ hgap0]
    rw [hlawkaDeficit_eq, tripleGap, hS] at hf
    linarith
  exact hR.trans_le (div_le_div_of_nonneg_left (by linarith) hden hgap)

/-- The envelope hypothesis at `q` confines the normalized total below `q`. -/
theorem normalized_failure_total_lt_q {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    lpNorm p (x + y + z) < q := by
  have hT1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have henv := normalized_failure_ratio_lt_envelope hp hK x y z hS hf
  by_contra hn
  have hle : q ≤ lpNorm p (x + y + z) := le_of_not_gt hn
  have hm := antitoneOn_scalarEnvelope hp.le
    (show q ∈ Set.Ico 0 1 from ⟨hq0.le, hq1⟩)
    (show lpNorm p (x + y + z) ∈ Set.Ico 0 1 from ⟨lpNorm_nonneg p _, hT1⟩) hle
  linarith

end Deficit

/-- Scaled normalization: singleton norms sum to 3, each at most the total,
and the total is below `3q`. -/
theorem scaled_failure {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    ∃ x y z : Fin 3 → ℝ, hlawkaDeficit p K x y z < 0 ∧
      lpNorm p x + lpNorm p y + lpNorm p z = 3 ∧
      lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧
      lpNorm p z ≤ lpNorm p (x + y + z) ∧
      lpNorm p (x + y + z) < 3 * q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, z, hf, hS, hxT, hyT, hzT⟩ := exists_normalized_failure hp0 hK x y z hf
  have hT := normalized_failure_total_lt_q hp hK hq0 hq1 henvelope x y z hS hf
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have hsum : (3 : ℝ) • x + (3 : ℝ) • y + (3 : ℝ) • z = (3 : ℝ) • (x + y + z) := by
    rw [smul_add, smul_add]
  refine ⟨(3 : ℝ) • x, (3 : ℝ) • y, (3 : ℝ) • z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlawkaDeficit_smul hp0, h3]
    linarith
  · rw [lpNorm_smul hp0, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, h3]
    linarith


end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
theorem orient_add (e : Equiv.Perm (Fin 3)) (s x y : Fin 3 → ℝ) :
    orient e s (x + y) = orient e s x + orient e s y := by
  ext i
  exact mul_add _ _ _
theorem lpNorm_orient (p : ℝ) (e : Equiv.Perm (Fin 3)) (s x : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) : lpNorm p (orient e s x) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ e) := by simp [lpNorm, orient, hs, Real.norm_eq_abs]
    _ = _ := lpNorm_comp_equiv p x e
theorem hlawkaDeficit_orient (p K : ℝ) (e : Equiv.Perm (Fin 3)) (s x y z : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) :
    hlawkaDeficit p K (orient e s x) (orient e s y) (orient e s z) =
      hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← orient_add, lpNorm_orient p e s _ hs]
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem exists_raw_failure {p q k : ℝ} (hp : 1 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hk : 1 ≤ k)
    (hlinear : k < cyclicConstant p) (henvelope : scalarEnvelope p q < cyclicConstant p)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    ∃ X : Fin 3 → Fin 3 → ℝ, RawFrame p k (3*q) X ∧
      tripleDeficit p (cyclicConstant p) X < 0 := by
  obtain ⟨x,y,z,hf,hS,hxT,hyT,hzT,hTq⟩ :=
    Failure.scaled_failure hp (by linarith) hq0 (by linarith) henvelope x y z hf
  have hG0 := pairGapSum_nonneg hp.le x y z
  have hG : k*pairGapSum (lpNorm p) x y z+lpNorm p (x+y+z) < 3 := by
    have h := hf
    rw [hlawkaDeficit_eq,tripleGap,hS] at h
    have hmul := mul_le_mul_of_nonneg_right hlinear.le hG0
    linarith
  have hfail : lpNorm p (x+y+z)-k*(lpNorm p (y+z)+lpNorm p (x+z)+lpNorm p (x+y)) ≤ 3-6*k := by
    dsimp only [pairGapSum,pairGap] at hG
    nlinarith only [hG,congrArg (fun s : ℝ => k*s) hS]
  refine ⟨![x,y,z],?_,?_⟩
  · constructor
    · simpa [Fin.sum_univ_three] using hS
    · intro i
      fin_cases i
      · simpa [total_eq] using hxT
      · simpa [total_eq] using hyT
      · simpa [total_eq] using hzT
    · simp [total_eq]
      linarith only [hxT,hyT,hzT,hS]
    · simpa [total_eq] using hTq.le
    · simpa [total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using hfail
  · exact hf

theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩

def transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun j h => signValue (s h)*X (r j) (c h)

theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)


def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide

theorem normalize_repeated_main (d : Fin 3 → Fin 3) (hd : ¬ Function.Injective d) :
    ∃ ri ci : Fin 6,
      (permutation3 ci).symm (d (permutation3 ri 0)) = 0 ∧
      (permutation3 ci).symm (d (permutation3 ri 1)) = 0 ∧
      ((permutation3 ci).symm (d (permutation3 ri 2)) = 0 ∨
        (permutation3 ci).symm (d (permutation3 ri 2)) = 1) := by
  revert d
  decide


end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem chart_maximal {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (i h : Fin 3) :
    |pair X i h| ≤ signedPair X signs i (orders i 0) := by
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  obtain ⟨h0,h1,h2⟩ := hX.ordered i
  rw [← abs_signedPair X signs i (orders i j)]
  fin_cases j
  · change |signedPair X signs i (orders i 0)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg ((h0.trans h1).trans h2)]
  · change |signedPair X signs i (orders i 1)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2
  · change |signedPair X signs i (orders i 2)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg h0]
    exact h1.trans h2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_chart_nonnegative {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true)) :
    ∀ i h, 0 ≤ pair X i h := by
  intro i h
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hh.1.trans hh.2.1).trans hh.2.2
  · exact hh.1.trans hh.2.1
  · exact hh.1

theorem positive_chart_tailratio {p k A d rho : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hm : ∀ i, orders i 0=i)
    (hbig : ∀ i, pair X i (orders i 1) ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  rw [abs_of_nonneg (positive_chart_nonnegative hX i h)]
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hih (hm i).symm).elim
  · exact hbig i
  · exact hh.2.1.trans (hbig i)

theorem positive_chart_frame {p k k' A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hfine : RawFrame p k' A X) (hm : ∀ i, orders i 0=i) :
    Frame p k' A d X := by
  refine ⟨hfine.sum,hfine.row_total,hfine.total_one,hfine.total_cap,?_,?_,hfine.linear_failure⟩
  · intro i
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using hX.main i
  · intro i h
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using chart_maximal hX i h

theorem positive_tailratio_transform_back {rho : ℝ} (r : Equiv.Perm (Fin 3))
    (X : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i h, i ≠ h → |pair (transform r r (fun _ => true) X) i h| ≤
      rho*pair (transform r r (fun _ => true) X) i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  have hne : r.symm i ≠ r.symm h := fun he => hih (r.symm.injective he)
  have hh := hh (r.symm i) (r.symm h) hne
  simpa only [pair_transform,signValue,Bool.true_eq,if_true,one_mul,r.apply_symm_apply] using hh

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

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

theorem first_main_root {p : ℝ} (hp : 4 ≤ p) :
    (37991/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hcap : (3:ℝ)^(1/4:ℝ) ≤ (50000/37991:ℝ) := by
    have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := (50000/37991:ℝ))
      (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hp)
  nlinarith only [hcap,hmono]

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4
abbrev Matrix3 := Fin 3 → Fin 3 → ℝ
noncomputable section
theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]

theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

theorem signed_chart_pair_norm {p k A d : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p k A d X orders signs) (j : Fin 3) :
    lpNorm p ![signedPair X signs j (orders j 0),signedPair X signs j (orders j 1),
      signedPair X signs j (orders j 2)] = lpNorm p (pair X j) := by
  let A0 := signedPair X signs j (orders j 0)
  let A1 := signedPair X signs j (orders j 1)
  let A2 := signedPair X signs j (orders j 2)
  change lpNorm p ![A0,A1,A2] = _
  have h01 : orders j 0 ≠ orders j 1 := fun e => (by decide : (0:Fin 3) ≠ 1) ((h.permutation j).1 e)
  have h02 : orders j 0 ≠ orders j 2 := fun e => (by decide : (0:Fin 3) ≠ 2) ((h.permutation j).1 e)
  have h12 : orders j 1 ≠ orders j 2 := fun e => (by decide : (1:Fin 3) ≠ 2) ((h.permutation j).1 e)
  rw [lpNorm_eq3 p (pair X j) h01 h02 h12]
  simp [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,A0,A1,A2,abs_signedPair]

theorem lpNorm_affine_rectangle {p a l u l' u' c b b' : ℝ} (ha : 1 ≤ a) (hap : a ≤ p)
    (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    {x y : ℝ} (hxL : l ≤ x) (hxU : x ≤ u) (hyL : l' ≤ y) (hyU : y ≤ u') :
    lpNorm p ![1,x,y] ≤ c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hconv := convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha
  have interpolate {f g : Fin 3 → ℝ} {r s rBound sBound : ℝ}
      (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1)
      (hf : lpNorm a f ≤ rBound) (hg : lpNorm a g ≤ sBound) :
      lpNorm a (r • f+s • g) ≤ r*rBound+s*sBound := by
    have hh := hconv.2 (Set.mem_univ f) (Set.mem_univ g) hr hs hrs
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hf hr) (mul_le_mul_of_nonneg_left hg hs))
  let t := (x-l)/(u-l)
  let s := (y-l')/(u'-l')
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) (sub_pos.mpr hlu).le
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hyL) (sub_pos.mpr hlu').le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlu)).mpr (by linarith only [hxU])
  have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlu')).mpr (by linarith only [hyU])
  have htt : (1-t)*l+t*u=x := by
    dsimp [t]; field_simp [sub_ne_zero.mpr hlu.ne']; ring
  have hss : (1-s)*l'+s*u'=y := by
    dsimp [s]; field_simp [sub_ne_zero.mpr hlu'.ne']; ring
  have hY (z : ℝ) : (1-s) • ![1,z,l']+s • ![1,z,u'] = ![1,z,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, hss] <;> ring
  have hX : (1-t) • ![1,l,y]+t • ![1,u,y] = ![1,x,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, htt] <;> ring
  have hL : lpNorm a ![1,l,y] ≤ c+b*l+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hll hluC
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have hU : lpNorm a ![1,u,y] ≤ c+b*u+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hul huu
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have h := interpolate (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1) hL hU
  rw [hX] at h
  calc
    _ ≤ _ := h
    _ = _ := by rw [← htt]; ring

theorem chart_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1 ≤ a) (hap : a ≤ p) (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hm : 0 < signedPair X signs i (orders i 0))
    (hZ : l*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hZZ : signedPair X signs i (orders i 1) ≤ u*signedPair X signs i (orders i 0))
    (hW : l'*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hWW : signedPair X signs i (orders i 2) ≤ u'*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ c*signedPair X signs i (orders i 0)+
      b*signedPair X signs i (orders i 1)+b'*signedPair X signs i (orders i 2) := by
  let M := signedPair X signs i (orders i 0)
  let U := signedPair X signs i (orders i 1)
  let V := signedPair X signs i (orders i 2)
  have hM : 0 < M := hm
  have h : lpNorm p ![1,U/M,V/M] ≤ c+b*(U/M)+b'*(V/M) :=
    lpNorm_affine_rectangle ha hap hlu hlu' hll hluC hul huu
      ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
      ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW)
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i) ≤ c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V] ≤ c*M+b*U+b'*V
  rw [← hs, lpNorm_smul (by linarith only [ha,hap] : 0 < p), abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring

end
end HlawkaSchatten.DiagonalCutoff4

end

section

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

abbrev ChartPattern := (Fin 3 → Fin 3 → Fin 3) × (Fin 3 → Fin 3 → Bool)

def rowOrder (a : Fin 48) : Equiv.Perm (Fin 3) :=
  permutation3 ⟨a.val / 8, by omega⟩

def rowSign (a : Fin 48) (i : Fin 3) : Bool := !(a.val.testBit i.val)

theorem row_code_surj (o : Fin 3 → Fin 3) (s : Fin 3 → Bool) (ho : Function.Bijective o) :
    ∃ a : Fin 48, (fun i => rowOrder a i) = o ∧ rowSign a = s := by
  revert o s
  decide

def pattern (rows : Fin 3 → Fin 48) : ChartPattern :=
  (fun i j => rowOrder (rows i) j, fun i => rowSign (rows i))

def startPattern (a b : Fin 48) := pattern ![0,a,b]

def goodPattern (P : ChartPattern) : Prop :=
  Function.Injective (fun i => P.1 i 0) ∧ ∀ i j, P.2 i j = true

private instance (P : ChartPattern) : Decidable (goodPattern P) := by
  unfold goodPattern
  infer_instance

def moved (a b : Fin 48) (r : Fin 6) : ChartPattern :=
  let P := startPattern a b
  let rows : Fin 3 → Fin 48 := ![0,a,b]
  let rr := permutation3 r
  let c := rowOrder (rows (rr 0))
  (fun i j => c.symm (P.1 (rr i) j), fun i j => P.2 (rr i) (c j) == P.2 (rr 0) (c j))

private def readCode (word width index : ℕ) : ℕ :=
  (word >>> (width * index)) % (2 ^ width)

private def readChoice (word : ℕ) (i : Fin 48) : ℕ := readCode word 9 i.val
private def readMove (word : ℕ) (i : Fin 48) : Fin 6 := Fin.ofNat _ (readCode word 3 i.val)

private def representative (i : Fin 409) (j : Fin 2) : Fin 48 :=
  let v := readCode 17602108131874026675068338359428338016871807434512784097184334388930573156163057132164302262940303869113015792907669918076429201830759253870412808785088126925098709567282259694524730008185119014850893655586811673887072748580626391423664094158325533243433765828570141585315475057343373570010702432656174115015092705530090065658069470655947307331555825450857848187090040766352727565234999028997183846503396725810808457659717145823840754154232003396126360878403480349162550218303680738373615965167831253609829063194419412605944550115023306701985537854911013220570135657119269950259876370513442372802166988722251772031852922941472471850356472607391460758089670329637648946412612745543802669943371671096285652759401062239257468937688847789745504984638232341286421295192096525576769074017528309972094943232147261110453050863014031241949763653302806289473823243319677662937069420168793844129936936224110658462896289012683706384074458961950818364569118347688035671167979561754597545514399824316431981909136176492065524077268805164419272899036174722403618654549083980639504573257483851953738229562191404221796313108683441879142797164773282189469330785420944627331188989567741760928379833392691659951070443746503902529248144256694053082615817036561317532541971251824360177640530910270907187139706295157133750882184068710731267847568918451731046969081837035581777171230542413633935494006095149311995700902850031265409383673159104720446350938364933161167429336430620524248301840126982488064 12 i.val
  Fin.ofNat _ (if j = 0 then v % 64 else v / 64)

def representativePattern (i : Fin 409) : ChartPattern :=
  startPattern (representative i 0) (representative i 1)

private def checkedWitness (a b : Fin 48) (cert : ℕ) (r : Fin 6) : Prop :=
  if h : 0 < cert ∧ cert ≤ 409 then moved a b r = representativePattern ⟨cert-1, by omega⟩
  else goodPattern (startPattern a b)

private instance (a b : Fin 48) (cert : ℕ) (r : Fin 6) :
    Decidable (checkedWitness a b cert r) := by
  unfold checkedWitness
  split <;> infer_instance

private theorem normalized_row_0 :
    ∀ b : Fin 48, checkedWitness 0 b (readChoice 889816293470553058668858905627590135596923870787296269610542344535651337804211115784066366113004079875884948341172174019037549569 b)
      (readMove 9586976 b) := by decide

private theorem normalized_row_1 :
    ∀ b : Fin 48, checkedWitness 1 b (readChoice 2734687834695004492012859664830676032909286683576168213872018531586157503120683127833906592742893449271681535725378300101942105194 b)
      (readMove 707960165032718194969387881671376558142146 b) := by decide

private theorem normalized_row_2 :
    ∀ b : Fin 48, checkedWitness 2 b (readChoice 1801379098220965784289811835188333180231807758551473131634782793636836312760019117952309405432438662436525421194584422646261033535 b)
      (readMove 98025253619914826995761399000652147243050 b) := by decide

private theorem normalized_row_3 :
    ∀ b : Fin 48, checkedWitness 3 b (readChoice 3711319783520471516114898704232366366414695596884735828133328425982353128868553293534478662612545049051544199418751147057001867927 b)
      (readMove 98025289974866390941152404532301828468866 b) := by decide

private theorem normalized_row_4 :
    ∀ b : Fin 48, checkedWitness 4 b (readChoice 1345597613053320202845196515442527802103443961273402113679225258610472882338516323553945017062176667873852943699174394744420761130 b)
      (readMove 1555196847765307238155843528201715452778 b) := by decide

private theorem normalized_row_5 :
    ∀ b : Fin 48, checkedWitness 5 b (readChoice 3212130636101068833531660420129190783359470321039302165596141893219775524833860008990958557036884310135824177341566403423845547648 b)
      (readMove 1555196847765307238305430598740903469762 b) := by decide

private theorem normalized_row_6 :
    ∀ b : Fin 48, checkedWitness 6 b (readChoice 2278864124576720157982862007200634995880389544739581724878994940447205066285480383816433629319264119076004125600480360307266508885 b)
      (readMove 1555196847765649968646132603482496215082 b) := by decide

private theorem normalized_row_7 :
    ∀ b : Fin 48, checkedWitness 7 b (readChoice 4232212637068564752961409330568881811294895343264799145633099595298138942555901320559444099581510680898698716703507430789522741423 b)
      (readMove 1555196847765649968646132612398571856002 b) := by decide

private theorem normalized_row_8 :
    ∀ b : Fin 48, checkedWitness 8 b (readChoice 4579474594844631541082404199594903087332300033630206355075341540825393920303152143718470765856369989100541468649856616501136643586 b)
      (readMove 6371641485294441118106629716861272936565025 b) := by decide

private theorem normalized_row_9 :
    ∀ b : Fin 48, checkedWitness 9 b (readChoice 5946903169075930596581633625051598997908958116571831568656941054866199383782777654245465674983590302511449649915834831579946472966 b)
      (readMove 6371641485294441118106629716852336982278921 b) := by decide

private theorem normalized_row_10 :
    ∀ b : Fin 48, checkedWitness 10 b (readChoice 4883329139072514285569936764212793660409952259524778035695901885569272785091631772984104526777108742449931579555867811548567230467 b)
      (readMove 6371641485294463754724490935162881512196193 b) := by decide

private theorem normalized_row_11 :
    ∀ b : Fin 48, checkedWitness 11 b (readChoice 6250757713303813341069166189669489570986610341496962242630743812562344212628782824861676473847588080691023375883314194267884804103 b)
      (readMove 6371641485294463754724490935152968452850249 b) := by decide

private theorem normalized_row_12 :
    ∀ b : Fin 48, checkedWitness 12 b (readChoice 5273998510397399255419071549047573760600135528133010149723551153022175832338351044191693674762183466183367286229095470110362360324 b)
      (readMove 200916079089953 b) := by decide

private theorem normalized_row_13 :
    ∀ b : Fin 48, checkedWitness 13 b (readChoice 6663046341502934684092406247952915107135806548282147220650445032938698444467979536360441444481679564679581460248304175192654797320 b)
      (readMove 191018052129545 b) := by decide

private theorem normalized_row_14 :
    ∀ b : Fin 48, checkedWitness 14 b (readChoice 5491037565183712698900283250667179995265920816185806571082705691433592326437350011833083098577581830413645109023189572480106028037 b)
      (readMove 6371641485294441118106629716852337256306785 b) := by decide

private theorem normalized_row_15 :
    ∀ b : Fin 48, checkedWitness 15 b (readChoice 6858466139415011754399512676123875905842578899127431784664305205474397789916975522360077529948857446696530179794110006625586437129 b)
      (readMove 6371641485294441118106629716780851545805385 b) := by decide

private theorem normalized_row_16 :
    ∀ b : Fin 48, checkedWitness 16 b (readChoice 7162235405806486478013343418926019599540994012377348868195628068731202059571687991139987654221049875190685086327882891974071606794 b)
      (readMove 6371638447059078777613326514369564144453921 b) := by decide

private theorem normalized_row_17 :
    ∀ b : Fin 48, checkedWitness 17 b (readChoice 7487878106708633962766187842229603211426755220970369487316747492657040869889522174362494227157553211625897207020492440113140784652 b)
      (readMove 6371641485294475073648528513521302520252681 b) := by decide

private theorem normalized_row_18 :
    ∀ b : Fin 48, checkedWitness 18 b (readChoice 7683128342471062264524386417461525158497939864107963463345577950170034475454342328979085407014857094087306793802277504335584748046 b)
      (readMove 33959839399874728649543795297 b) := by decide

private theorem normalized_row_19 :
    ∀ b : Fin 48, checkedWitness 19 b (readChoice 8138994608712900564422031065833996192792991700477735225067786333500986255722732126335630708969022376054144179450107205684548919824 b)
      (readMove 6371641105515070343147550167269862155797065 b) := by decide

private theorem normalized_row_20 :
    ∀ b : Fin 48, checkedWitness 20 b (readChoice 7249050895253109106349787031421823316313983167748160801501476523415829079110542357943895623555814351752766690236809083231774498827 b)
      (readMove 6371641105515090459059447261385711579961633 b) := by decide

private theorem normalized_row_21 :
    ∀ b : Fin 48, checkedWitness 21 b (readChoice 7748324575043448518928200653957654209648806004098878522249725834523371765345340446134163975672603006694647475545753195354296999949 b)
      (readMove 6371641485294477587600307222432858321754377 b) := by decide

private theorem normalized_row_22 :
    ∀ b : Fin 48, checkedWitness 22 b (readChoice 8030390300247446121692720092187860495131857592860298741289607214694822510919415302028730874917680069735121375521005848756292477967 b)
      (readMove 54071453629546021095955894881 b) := by decide

private theorem normalized_row_23 :
    ∀ b : Fin 48, checkedWitness 23 b (readChoice 8225810098159523191999895424093851776957517981844620845683892632374329558391665998999975575512234099026627812054140169272294171665 b)
      (readMove 6371641105515072857098166731304774255546953 b) := by decide

private theorem normalized_row_24 :
    ∀ b : Fin 48, checkedWitness 24 b (readChoice 8225427174545370254635313673844518672304563522611962594110546811936094963028453164792647535973813480005724167894385910131839788562 b)
      (readMove 9558989677108406172568390762515217857530145 b) := by decide

private theorem normalized_row_25 :
    ∀ b : Fin 48, checkedWitness 25 b (readChoice 8139287949226951253118573301167448716643222693596736193194566707131391379634089470511576625708974164489025902238458461886391576083 b)
      (readMove 9558993667383706523424327847788757189282057 b) := by decide

private theorem normalized_row_26 :
    ∀ b : Fin 48, checkedWitness 26 b (readChoice 7747607497316094973144290952438805636280469953135573198624356157346691614289874574378999612530408699904876535025109110459369318934 b)
      (readMove 9557486257917328681404464206464689400857185 b) := by decide

private theorem normalized_row_27 :
    ∀ b : Fin 48, checkedWitness 27 b (readChoice 7488515536539769616182543586878175629972229529650434772939982272475512580099287261772192861846106687574121628253664255018229099031 b)
      (readMove 9557486312433907604543348569084086712681033 b) := by decide

private theorem normalized_row_28 :
    ∀ b : Fin 48, checkedWitness 28 b (readChoice 8029583474502158400534116125031888105735331727225967692738135182739793105025762481245784908046391487579194965342482244394656786452 b)
      (readMove 15829547003573735664111176646982274867304737 b) := by decide

private theorem normalized_row_29 :
    ∀ b : Fin 48, checkedWitness 29 b (readChoice 7683676355456547280388420925241101341915135871750779043661969791862564465914364597193316900531278539833049606402014814646773278741 b)
      (readMove 15829546920537547960717177924272572899301641 b) := by decide

private theorem normalized_row_30 :
    ∀ b : Fin 48, checkedWitness 30 b (readChoice 7248757719680898581241416251995585513744387637317256173505128496729460772830389929937300243204199526388887305234349497783379618840 b)
      (readMove 9655463644561738303608077407249049541972577 b) := by decide

private theorem normalized_row_31 :
    ∀ b : Fin 48, checkedWitness 31 b (readChoice 7162618163190196041143773946108296203818599848637755977253800589960839984683817939683471832169980011607181715076894458296706853913 b)
      (readMove 9655462979946056498301491033211349076578889 b) := by decide

private theorem normalized_row_32 :
    ∀ b : Fin 48, checkedWitness 32 b (readChoice 6857068906740559007259419590141135728504247381613058229072684097297654584580263184570735255316182224638015967856582010291985903130 b)
      (readMove 9644596161300652385514346895071686614468897 b) := by decide

private theorem normalized_row_33 :
    ∀ b : Fin 48, checkedWitness 33 b (readChoice 6252067762564938679114314607252269074354566604187191965709261426632424330341020647162083668946294074075163984297123762266782887452 b)
      (readMove 9568354259719565687756041185198676506723081 b) := by decide

private theorem normalized_row_34 :
    ∀ b : Fin 48, checkedWitness 34 b (readChoice 6661524339842472783894346582500915679865495185414498920167940783586406361381936478112936168910292180562293725181458439675470475291 b)
      (readMove 15134010036162081193261047913548138744531041 b) := by decide

private theorem normalized_row_35 :
    ∀ b : Fin 48, checkedWitness 35 b (readChoice 5948089276637139421608177389134136164698163086946093318936246810587982400549539580206697512710748592007191557802246867899376791581 b)
      (readMove 10254530988886214618978935728934986875814473 b) := by decide

private theorem normalized_row_36 :
    ∀ b : Fin 48, checkedWitness 36 b (readChoice 5489724865404478082247653910049010136830539702728616036280882910697582976428737605334381305594461148951967899648781872531324334622 b)
      (readMove 9644596160651574978678908420537658938530081 b) := by decide

private theorem normalized_row_37 :
    ∀ b : Fin 48, checkedWitness 37 b (readChoice 4884723803699463236703315590100801113415856102221606395656485425039977256671827103828094193965098013999356199790204530826988548640 b)
      (readMove 9568354254527263356125963805786857917420297 b) := by decide

private theorem normalized_row_38 :
    ∀ b : Fin 48, checkedWitness 38 b (readChoice 5272518899152753876726091150460123163025589562033402097750934601656185469414842713562781703881601268977220443263237925104462132255 b)
      (readMove 15134009994623705657669541557477472601413729 b) := by decide

private theorem normalized_row_39 :
    ∀ b : Fin 48, checkedWitness 39 b (readChoice 4580703010351051405013246869270233506785460581418551664933779894585977910349283905212848998200195114564220468288815612201891853345 b)
      (readMove 10254530656579216852661567446861296311767625 b) := by decide

private theorem normalized_row_40 :
    ∀ b : Fin 48, checkedWitness 40 b (readChoice 4231151052650922369004549594702813636257923839386789052221555939634680586010196111908366374130747224307564908072453406184022537762 b)
      (readMove 15929101049586603302379751611496576930957601 b) := by decide

private theorem normalized_row_41 :
    ∀ b : Fin 48, checkedWitness 41 b (readChoice 3712246827661083102894283015659225529153214885050253552482570699921224271483957028469304609755883077028811458185840104774274709027 b)
      (readMove 15221122322104027216007019989052560717793545 b) := by decide

private theorem normalized_row_42 :
    ∀ b : Fin 48, checkedWitness 42 b (readChoice 3211161449103632844420698640470642829148246717724441734636363301422445893577932565499031625274024210790148141683820370349585922084 b)
      (readMove 15918041545467108732187448312153909226521185 b) := by decide

private theorem normalized_row_43 :
    ∀ b : Fin 48, checkedWitness 43 b (readChoice 2735580023466318646669662025887287795068617671531810357626809437175702155250486766324123302882109890908653517888155130297430898725 b)
      (readMove 15132648865805262711423141301480033524793929 b) := by decide

private theorem normalized_row_44 :
    ∀ b : Fin 48, checkedWitness 44 b (readChoice 2277887486230382641943421177969246120389205307650327018373497475817845880253899176489928623380911407094175154219547518227119143462 b)
      (readMove 15918212013845110994091994509019891575855393 b) := by decide

private theorem normalized_row_45 :
    ∀ b : Fin 48, checkedWitness 45 b (readChoice 1802263918112721800312684620054672170710800395057216849145581080845506029300617906305656979923568115288483864088335527783972010535 b)
      (readMove 15134010036172244691879855140970911150414089 b) := by decide

private theorem normalized_row_46 :
    ∀ b : Fin 48, checkedWitness 46 b (readChoice 1344585787838516520499396073632853270751685224373782015882967760949614445373014585857457102070716387565040917031720259597399292968 b)
      (readMove 15221143258013026410928823663812099220738657 b) := by decide

private theorem normalized_row_47 :
    ∀ b : Fin 48, checkedWitness 47 b (readChoice 890750706923732785387734584367149172452347219186388219335119705740664540754468245406492613742821339571232043050634664749524909097 b)
      (readMove 9557462566172606577953578280996394439578185 b) := by decide

theorem normalize_pattern (a b : Fin 48) :
    goodPattern (startPattern a b) ∨
      ∃ (r : Fin 6) (i : Fin 409), moved a b r = representativePattern i := by
  suffices hc : ∃ (cert : ℕ) (r : Fin 6), checkedWitness a b cert r by
    obtain ⟨cert,r,hh⟩ := hc
    by_cases ht : 0 < cert ∧ cert ≤ 409
    · exact Or.inr ⟨r,⟨cert-1,by omega⟩,by simpa only [checkedWitness,dif_pos ht] using hh⟩
    · exact Or.inl (by simpa only [checkedWitness,dif_neg ht] using hh)
  fin_cases a
  · exact ⟨_,_,normalized_row_0 b⟩
  · exact ⟨_,_,normalized_row_1 b⟩
  · exact ⟨_,_,normalized_row_2 b⟩
  · exact ⟨_,_,normalized_row_3 b⟩
  · exact ⟨_,_,normalized_row_4 b⟩
  · exact ⟨_,_,normalized_row_5 b⟩
  · exact ⟨_,_,normalized_row_6 b⟩
  · exact ⟨_,_,normalized_row_7 b⟩
  · exact ⟨_,_,normalized_row_8 b⟩
  · exact ⟨_,_,normalized_row_9 b⟩
  · exact ⟨_,_,normalized_row_10 b⟩
  · exact ⟨_,_,normalized_row_11 b⟩
  · exact ⟨_,_,normalized_row_12 b⟩
  · exact ⟨_,_,normalized_row_13 b⟩
  · exact ⟨_,_,normalized_row_14 b⟩
  · exact ⟨_,_,normalized_row_15 b⟩
  · exact ⟨_,_,normalized_row_16 b⟩
  · exact ⟨_,_,normalized_row_17 b⟩
  · exact ⟨_,_,normalized_row_18 b⟩
  · exact ⟨_,_,normalized_row_19 b⟩
  · exact ⟨_,_,normalized_row_20 b⟩
  · exact ⟨_,_,normalized_row_21 b⟩
  · exact ⟨_,_,normalized_row_22 b⟩
  · exact ⟨_,_,normalized_row_23 b⟩
  · exact ⟨_,_,normalized_row_24 b⟩
  · exact ⟨_,_,normalized_row_25 b⟩
  · exact ⟨_,_,normalized_row_26 b⟩
  · exact ⟨_,_,normalized_row_27 b⟩
  · exact ⟨_,_,normalized_row_28 b⟩
  · exact ⟨_,_,normalized_row_29 b⟩
  · exact ⟨_,_,normalized_row_30 b⟩
  · exact ⟨_,_,normalized_row_31 b⟩
  · exact ⟨_,_,normalized_row_32 b⟩
  · exact ⟨_,_,normalized_row_33 b⟩
  · exact ⟨_,_,normalized_row_34 b⟩
  · exact ⟨_,_,normalized_row_35 b⟩
  · exact ⟨_,_,normalized_row_36 b⟩
  · exact ⟨_,_,normalized_row_37 b⟩
  · exact ⟨_,_,normalized_row_38 b⟩
  · exact ⟨_,_,normalized_row_39 b⟩
  · exact ⟨_,_,normalized_row_40 b⟩
  · exact ⟨_,_,normalized_row_41 b⟩
  · exact ⟨_,_,normalized_row_42 b⟩
  · exact ⟨_,_,normalized_row_43 b⟩
  · exact ⟨_,_,normalized_row_44 b⟩
  · exact ⟨_,_,normalized_row_45 b⟩
  · exact ⟨_,_,normalized_row_46 b⟩
  · exact ⟨_,_,normalized_row_47 b⟩


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

abbrev PositiveOrdered (p k A d : ℝ) (Y : Matrix3)
    (o : Fin 3 → Fin 3 → Fin 3) : Prop :=
  OrderedChart p k A d Y o (fun _ _ => true) ∧ ∀ i,o i 0=i

theorem tripleDeficit_transform (p K : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Matrix3) : tripleDeficit p K (transform r c s X)=tripleDeficit p K X := by
  have form (R : Matrix3) : tripleDeficit p K R=(2*K-1)*(∑ i,lpNorm p (R i))-
      K*(∑ i,lpNorm p (pair R i))+lpNorm p (total R) := by
    rw [tripleDeficit,HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    simp only [HlawkaSchatten.tripleGap,HlawkaSchatten.pairGapSum,HlawkaSchatten.pairGap,
      total_eq,pair0,pair1,pair2,Fin.sum_univ_three]
    ring
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  have hr (i : Fin 3) : lpNorm p (transform r c s X i)=lpNorm p (X (r i)) := norm_transform p c s _
  rw [form,form,ht]
  simp only [hp,hr,Equiv.sum_comp r (fun i => lpNorm p (X i)),
    Equiv.sum_comp r (fun i => lpNorm p (pair X i))]

theorem positive_chart_of_adverse_exclusions {p k A d K B C : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (hFine : RawFrame p K B X)
    (hF : tripleDeficit p C X < 0)
    (exclude : ∀ (i : Fin 409) (Y : Matrix3),
      OrderedChart p k A d Y (representativePattern i).1 (representativePattern i).2 → False) :
    ∃ Y o, PositiveOrdered p k A d Y o ∧ RawFrame p K B Y ∧ tripleDeficit p C Y < 0 := by
  let e := Equiv.refl (Fin 3)
  let c := Equiv.ofBijective (orders 0) (hX.permutation 0)
  let s (j : Fin 3) := signs 0 (c j)
  let Y := transform e c s X
  let o (i j : Fin 3) := c.symm (orders i j)
  let g (i j : Fin 3) := signs i (c j) == s j
  have hY : OrderedChart p k A d Y o g := orderedChart_transform hX e c s
  have hFineY : RawFrame p K B Y := rawFrame_transform hFine e c s
  have hFY : tripleDeficit p C Y < 0 := by
    change tripleDeficit p C (transform e c s X)<0
    rwa [tripleDeficit_transform]
  have ho₀ (j : Fin 3) : o 0 j=j := c.symm_apply_apply j
  have hg₀ (j : Fin 3) : g 0 j=true := by simp [g,s]
  obtain ⟨a,ho₁,hg₁⟩ := row_code_surj (o 1) (g 1) (hY.permutation 1)
  obtain ⟨b,ho₂,hg₂⟩ := row_code_surj (o 2) (g 2) (hY.permutation 2)
  have hor : o=(startPattern a b).1 := by
    funext i j
    fin_cases i
    · simpa [startPattern,pattern,rowOrder,permutation3] using ho₀ j
    · exact congrFun ho₁.symm j
    · exact congrFun ho₂.symm j
  have hsign : g=(startPattern a b).2 := by
    funext i j
    fin_cases i
    · simpa [startPattern,pattern,rowSign] using hg₀ j
    · exact congrFun hg₁.symm j
    · exact congrFun hg₂.symm j
  have hY' : OrderedChart p k A d Y (startPattern a b).1 (startPattern a b).2 := by
    rwa [← hor,← hsign]
  rcases normalize_pattern a b with good | ⟨r,i,hr⟩
  · have hg (i j : Fin 3) : g i j=true := by rw [hsign]; exact good.2 i j
    have hi : Function.Injective (fun i => o i 0) := by rw [hor]; exact good.1
    let c' := Equiv.ofBijective (fun i => o i 0) hi.bijective_of_finite
    let o' (i j : Fin 3) := c'.symm (o i j)
    let Y' := transform e c' (fun _ => true) Y
    have HT := orderedChart_transform hY e c' (fun _ => true)
    have hO : OrderedChart p k A d Y' o' (fun _ _ => true) := by
      simpa only [e,Y',o',Equiv.refl_apply,hg,beq_self_eq_true] using HT
    refine ⟨Y',o',⟨hO,fun i => c'.symm_apply_apply i⟩,
      rawFrame_transform hFineY e c' (fun _ => true),?_⟩
    change tripleDeficit p C (transform e c' (fun _ => true) Y)<0
    rwa [tripleDeficit_transform]
  · let r' := permutation3 r
    let rows : Fin 3 → Fin 48 := ![0,a,b]
    let c' := rowOrder (rows (r' 0))
    let s' (j : Fin 3) := (startPattern a b).2 (r' 0) (c' j)
    have HT : OrderedChart p k A d (transform r' c' s' Y) (moved a b r).1 (moved a b r).2 :=
      orderedChart_transform hY' r' c' s'
    rw [hr] at HT
    exact (exclude i _ HT).elim

private theorem exists_two_images (i j : Fin 3) (hij : i≠j) :
    ∃ r : Fin 6, permutation3 r 0=i ∧ permutation3 r 1=j := by
  revert i j
  decide

private theorem exists_image (i : Fin 3) : ∃ r : Fin 6, permutation3 r 0=i := by
  revert i
  decide

theorem positive_chart_conjugate {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) (r : Equiv.Perm (Fin 3)) :
    PositiveOrdered p k A d (transform r r (fun _ => true) Y) (fun i j => r.symm (o (r i) j)) := by
  constructor
  · simpa only [beq_self_eq_true] using orderedChart_transform hY.1 r r (fun _ => true)
  · intro i; change r.symm (o (r i) 0) = i; rw [hY.2,r.symm_apply_apply]

theorem positive_chart_all_tails {p k A d rho : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o)
    (base : ∀ (W : Matrix3) (q : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p k A d W q → pair W 0 1 ≤ rho*pair W 0 0) :
    ∀ i j, i≠j → pair Y i j ≤ rho*pair Y i i := by
  intro i j hij
  obtain ⟨index,hi,hj⟩ := exists_two_images i j hij
  have H := base _ _ (positive_chart_conjugate hY (permutation3 index))
  simpa only [pair_transform,signValue,if_true,one_mul,hi,hj] using H

abbrev SmallPairTails (rho : ℝ) (Y : Matrix3) : Prop :=
  ∀ i j : Fin 3, i≠j → pair Y i j≤rho*pair Y i i

theorem positive_chart_box {p k A d rho ell u v w : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) (ht : SmallPairTails rho Y)
    (base : ∀ (W : Matrix3) (q : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p k A d W q → SmallPairTails rho W →
      (-u≤W 0 0 ∧ W 0 0≤ -ell) ∧ (v≤W 0 1 ∧ W 0 1≤w)) :
    ∀ i j, if i=j then -u≤Y i j ∧ Y i j≤ -ell else v≤Y i j ∧ Y i j≤w := by
  have h (r : Equiv.Perm (Fin 3)) : SmallPairTails rho (transform r r (fun _ => true) Y) := by
    intro i j hne
    simpa only [pair_transform,signValue,if_true,one_mul] using ht (r i) (r j) (r.injective.ne hne)
  intro i j
  by_cases he : i=j
  · subst j
    obtain ⟨idx,hi⟩ := exists_image i
    have H := base _ _ (positive_chart_conjugate hY (permutation3 idx)) (h _)
    simpa only [if_true,transform,signValue,one_mul,hi] using H.1
  · obtain ⟨idx,hi,hj⟩ := exists_two_images i j he
    have H := base _ _ (positive_chart_conjugate hY (permutation3 idx)) (h _)
    simpa only [he,if_false,transform,signValue,if_true,one_mul,hi,hj] using H.2

theorem positive_chart_refine {p k A d K B D : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hp : 0<p) (hD : 0≤D) (hd : D*(3:ℝ)^(1/p)≤1)
    (hX : PositiveOrdered p k A d X o) (hFine : RawFrame p K B X) :
    PositiveOrdered p K B D X o := by
  refine ⟨⟨hFine,hX.1.permutation,?_,hX.1.ordered⟩,hX.2⟩
  intro i
  have hmax (j : Fin 3) : |pair X i j|≤|pair X i (o i 0)| := by
    have hv := chart_maximal hX.1 i j
    simp only [signedPair,signValue,if_true,one_mul] at hv
    exact hv.trans (le_abs_self _)
  have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (o i 0) hmax
  have h := mul_le_mul_of_nonneg_left hn hD
  have h' := mul_le_mul_of_nonneg_right hd (abs_nonneg (pair X i (o i 0)))
  have hNon := positive_chart_nonnegative hX.1 i (o i 0)
  simp only [signedPair,signValue,if_true,one_mul]
  rw [abs_of_nonneg hNon] at h h'
  nlinarith only [h,h']

theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩

theorem positive_chart_eight_orders {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) :
    ∃ b : Fin 3 → Bool, o = fun i =>
      ![if b 0 then ![0,2,1] else ![0,1,2],
        if b 1 then ![1,2,0] else ![1,0,2],
        if b 2 then ![2,1,0] else ![2,0,1]] i := by
  rcases permutation_main_0 (o 0) (hY.1.permutation 0) (hY.2 0) with h₀ | h₀ <;>
    rcases permutation_main_1 (o 1) (hY.1.permutation 1) (hY.2 1) with h₁ | h₁ <;>
    rcases permutation_main_2 (o 2) (hY.1.permutation 2) (hY.2 2) with h₂ | h₂
  · exact ⟨![false,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,true],by funext i; fin_cases i <;> assumption⟩


end HlawkaSchatten.MiddlePrimal

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false

namespace HlawkaSchatten.MiddlePrimal
theorem orderedChart_weaken_frame {p k A d lowerK upperA : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (hp : 1≤p)
    (h : OrderedChart p k A d X o s) (hk : lowerK≤k) (hq : A≤upperA) :
    OrderedChart p lowerK upperA d X o s :=
  ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp h.raw hk) hq, h.permutation, h.main, h.ordered⟩

noncomputable def affineFrameK (a k slope p : ℝ) : ℝ := k+slope*(1/a-1/p)

noncomputable def affineFrameA (a q slope p : ℝ) : ℝ := 3*(q-slope*(1/a-1/p))

theorem orderedChart_affine_at_left {a b p k q d ks qs : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (ha : 1≤a)
    (hab : a≤b) (hbp : b≤p) (hk : 0≤ks) (hq : 0≤qs)
    (h : OrderedChart p (affineFrameK a k ks p) (affineFrameA a q qs p) d X o s) :
    OrderedChart p (affineFrameK a k ks b) (affineFrameA a q qs b) d X o s := by
  have hInv := one_div_le_one_div_of_le (show 0<b by linarith only [ha,hab]) hbp
  have hΔ := sub_le_sub_left hInv (1/a)
  have hK := mul_le_mul_of_nonneg_left hΔ hk
  have hA := mul_le_mul_of_nonneg_left hΔ hq
  apply orderedChart_weaken_frame (ha.trans (hab.trans hbp)) h
  · unfold affineFrameK
    linarith only [hK]
  · unfold affineFrameA
    linarith only [hA]


end HlawkaSchatten.MiddlePrimal
private theorem exception323 (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]]]
    OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  by_cases cut0 : p≤(281/80 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(7/2 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span0p0 p ha cut0 0 X fixed
  by_cases cut1 : p≤(141/40 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(281/80 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) (le_of_not_ge cut0) (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (251352209/196700000 : ℝ) (102295281/49175000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span3p0 p (le_of_not_ge cut0) cut1 0 X fixed
  by_cases cut2 : p≤(283/80 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(141/40 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) (le_of_not_ge cut1) (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span4p0 p (le_of_not_ge cut1) cut2 0 X fixed
  have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(283/80 : ℝ))
    (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
    (by norm_num) (by norm_num) (le_of_not_ge cut2) (by norm_num) (by norm_num) h
  have fixed : OrderedChart p (254934787/198100000 : ℝ) (102485283/49525000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
    convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
  exact Hlawka350.advB0Span6p0 p (le_of_not_ge cut2) hb 0 X fixed

private theorem exception326 (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  by_cases cut0 : p≤(141/40 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(7/2 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span1p0 p ha cut0 0 X fixed
  have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(141/40 : ℝ))
    (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
    (by norm_num) (by norm_num) (le_of_not_ge cut0) (by norm_num) (by norm_num) h
  have fixed : OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
    convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
  exact Hlawka350.advB0Span5p0 p (le_of_not_ge cut0) hb 0 X fixed

private theorem exception330 (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  by_cases cut0 : p≤(281/80 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(7/2 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span0p1 p ha cut0 0 X fixed
  by_cases cut1 : p≤(141/40 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(281/80 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) (le_of_not_ge cut0) (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (251352209/196700000 : ℝ) (102295281/49175000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span3p1 p (le_of_not_ge cut0) cut1 0 X fixed
  by_cases cut2 : p≤(283/80 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(141/40 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) (le_of_not_ge cut1) (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span4p1 p (le_of_not_ge cut1) cut2 0 X fixed
  have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(283/80 : ℝ))
    (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
    (by norm_num) (by norm_num) (le_of_not_ge cut2) (by norm_num) (by norm_num) h
  have fixed : OrderedChart p (254934787/198100000 : ℝ) (102485283/49525000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
    convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
  exact Hlawka350.advB0Span6p1 p (le_of_not_ge cut2) hb 0 X fixed

private theorem exception331 (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,true]]]
    OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  by_cases cut0 : p≤(141/40 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(7/2 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span1p1 p ha cut0 0 X fixed
  have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(141/40 : ℝ))
    (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
    (by norm_num) (by norm_num) (le_of_not_ge cut0) (by norm_num) (by norm_num) h
  have fixed : OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
    convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
  exact Hlawka350.advB0Span5p1 p (le_of_not_ge cut0) hb 0 X fixed

private theorem exception334 (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]]]
    OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  by_cases cut0 : p≤(141/40 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(7/2 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span1p2 p ha cut0 0 X fixed
  have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(141/40 : ℝ))
    (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
    (by norm_num) (by norm_num) (le_of_not_ge cut0) (by norm_num) (by norm_num) h
  have fixed : OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
    convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
  exact Hlawka350.advB0Span5p2 p (le_of_not_ge cut0) hb 0 X fixed

private theorem exception386 (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]]]
    OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  by_cases cut0 : p≤(141/40 : ℝ)
  ·
    have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(7/2 : ℝ))
      (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
      (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) h
    have fixed : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
      convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
    exact Hlawka350.advB0Span1p3 p ha cut0 0 X fixed
  have weakened := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(141/40 : ℝ))
    (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
    (by norm_num) (by norm_num) (le_of_not_ge cut0) (by norm_num) (by norm_num) h
  have fixed : OrderedChart p (42190583/32900000 : ℝ) (17065047/8225000 : ℝ) (730599/1000000 : ℝ) X (O 0) (S 0) := by
    convert weakened using 1 <;> norm_num [affineFrameK,affineFrameA]
  exact Hlawka350.advB0Span5p3 p (le_of_not_ge cut0) hb 0 X fixed

private def chartIndex {count : ℕ} (base : ℕ) (h : base+count ≤ 409) (j : Fin count) : Fin 409 :=
  ⟨base+j.val, (Nat.add_lt_add_left j.isLt base).trans_le h⟩

private theorem excludeCharts (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ)) (i : Fin 409) (X : Fin 3 → Fin 3 → ℝ)
    (h : OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) X (representativePattern i).1 (representativePattern i).2) : False := by
  have anchorChart := orderedChart_affine_at_left (a:=(7/2 : ℝ)) (b:=(7/2 : ℝ))
    (k:=(127327/100000 : ℝ)) (q:=(17381/25000 : ℝ)) (ks:=(9/2 : ℝ)) (qs:=(9/5 : ℝ))
    (by norm_num) (by norm_num) ha (by norm_num) (by norm_num) h
  have anchored : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (representativePattern i).1 (representativePattern i).2 := by
    convert anchorChart using 1 <;> norm_num [affineFrameK,affineFrameA]
  have coarse := orderedChart_weaken_frame (show 1≤p by linarith only [ha]) anchored
    (lowerK:=(127327/100000 : ℝ)) (upperA:=(52143/25000 : ℝ)) (by norm_num) (by norm_num)
  have broad : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (representativePattern i).1 (representativePattern i).2 := by
    refine ⟨coarse.raw,coarse.permutation,?_,coarse.ordered⟩
    intro row
    exact (mul_le_mul_of_nonneg_right (by norm_num : (730599/1000000 : ℝ)≤(730599/1000000 : ℝ))
      (lpNorm_nonneg p (pair X row))).trans (coarse.main row)
  have commonLo : (7/2 : ℝ)≤p := (by norm_num : (7/2 : ℝ)≤(7/2 : ℝ)).trans ha
  have commonHi : p≤(15/4 : ℝ) := hb.trans (by norm_num)
  have hi := i.isLt
  by_cases hb11 : i.val < 11
  · let j : Fin 11 := ⟨i.val-0,by omega⟩
    have eq : ∀ a : Fin 11,
        representativePattern (chartIndex 0 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 0 (by decide) j=i := by
      apply Fin.ext
      change 0+(i.val-0)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp0 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb13 : i.val < 13
  · let j : Fin 2 := ⟨i.val-11,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 11 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 11 (by decide) j=i := by
      apply Fin.ext
      change 11+(i.val-11)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp1 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb16 : i.val < 16
  · let j : Fin 3 := ⟨i.val-13,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 13 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 13 (by decide) j=i := by
      apply Fin.ext
      change 13+(i.val-13)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp2 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb18 : i.val < 18
  · let j : Fin 2 := ⟨i.val-16,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 16 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 16 (by decide) j=i := by
      apply Fin.ext
      change 16+(i.val-16)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp3 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb20 : i.val < 20
  · let j : Fin 2 := ⟨i.val-18,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 18 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 18 (by decide) j=i := by
      apply Fin.ext
      change 18+(i.val-18)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp4 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb23 : i.val < 23
  · let j : Fin 3 := ⟨i.val-20,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 20 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 20 (by decide) j=i := by
      apply Fin.ext
      change 20+(i.val-20)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp5 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb25 : i.val < 25
  · let j : Fin 2 := ⟨i.val-23,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 23 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 23 (by decide) j=i := by
      apply Fin.ext
      change 23+(i.val-23)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp6 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb26 : i.val < 26
  · let j : Fin 1 := ⟨i.val-25,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 25 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 25 (by decide) j=i := by
      apply Fin.ext
      change 25+(i.val-25)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp7 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb27 : i.val < 27
  · let j : Fin 1 := ⟨i.val-26,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 26 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![true,false,true]]]) a) := by decide +kernel
    have same : chartIndex 26 (by decide) j=i := by
      apply Fin.ext
      change 26+(i.val-26)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp8 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb28 : i.val < 28
  · let j : Fin 1 := ⟨i.val-27,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 27 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 27 (by decide) j=i := by
      apply Fin.ext
      change 27+(i.val-27)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp9 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb29 : i.val < 29
  · let j : Fin 1 := ⟨i.val-28,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 28 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 28 (by decide) j=i := by
      apply Fin.ext
      change 28+(i.val-28)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp10 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb30 : i.val < 30
  · let j : Fin 1 := ⟨i.val-29,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 29 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 29 (by decide) j=i := by
      apply Fin.ext
      change 29+(i.val-29)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp11 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb32 : i.val < 32
  · let j : Fin 2 := ⟨i.val-30,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 30 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 30 (by decide) j=i := by
      apply Fin.ext
      change 30+(i.val-30)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp12 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb34 : i.val < 34
  · let j : Fin 2 := ⟨i.val-32,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 32 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 32 (by decide) j=i := by
      apply Fin.ext
      change 32+(i.val-32)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp13 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb35 : i.val < 35
  · let j : Fin 1 := ⟨i.val-34,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 34 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![true,true,true],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 34 (by decide) j=i := by
      apply Fin.ext
      change 34+(i.val-34)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp14 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb37 : i.val < 37
  · let j : Fin 2 := ⟨i.val-35,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 35 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 35 (by decide) j=i := by
      apply Fin.ext
      change 35+(i.val-35)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp15 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb39 : i.val < 39
  · let j : Fin 2 := ⟨i.val-37,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 37 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 37 (by decide) j=i := by
      apply Fin.ext
      change 37+(i.val-37)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp16 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb41 : i.val < 41
  · let j : Fin 2 := ⟨i.val-39,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 39 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 39 (by decide) j=i := by
      apply Fin.ext
      change 39+(i.val-39)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp17 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb50 : i.val < 50
  · let j : Fin 9 := ⟨i.val-41,by omega⟩
    have eq : ∀ a : Fin 9,
        representativePattern (chartIndex 41 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 41 (by decide) j=i := by
      apply Fin.ext
      change 41+(i.val-41)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp18 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb54 : i.val < 54
  · let j : Fin 4 := ⟨i.val-50,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 50 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 50 (by decide) j=i := by
      apply Fin.ext
      change 50+(i.val-50)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp19 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb55 : i.val < 55
  · let j : Fin 1 := ⟨i.val-54,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 54 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 54 (by decide) j=i := by
      apply Fin.ext
      change 54+(i.val-54)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp20 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb57 : i.val < 57
  · let j : Fin 2 := ⟨i.val-55,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 55 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 55 (by decide) j=i := by
      apply Fin.ext
      change 55+(i.val-55)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp21 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb59 : i.val < 59
  · let j : Fin 2 := ⟨i.val-57,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 57 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 57 (by decide) j=i := by
      apply Fin.ext
      change 57+(i.val-57)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp22 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb67 : i.val < 67
  · let j : Fin 8 := ⟨i.val-59,by omega⟩
    have eq : ∀ a : Fin 8,
        representativePattern (chartIndex 59 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]) a, (![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 59 (by decide) j=i := by
      apply Fin.ext
      change 59+(i.val-59)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp23 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb68 : i.val < 68
  · let j : Fin 1 := ⟨i.val-67,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 67 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![true,false,true],![true,false,true]]]) a) := by decide +kernel
    have same : chartIndex 67 (by decide) j=i := by
      apply Fin.ext
      change 67+(i.val-67)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp24 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb71 : i.val < 71
  · let j : Fin 3 := ⟨i.val-68,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 68 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 68 (by decide) j=i := by
      apply Fin.ext
      change 68+(i.val-68)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp25 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb73 : i.val < 73
  · let j : Fin 2 := ⟨i.val-71,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 71 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 71 (by decide) j=i := by
      apply Fin.ext
      change 71+(i.val-71)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp26 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb79 : i.val < 79
  · let j : Fin 6 := ⟨i.val-73,by omega⟩
    have eq : ∀ a : Fin 6,
        representativePattern (chartIndex 73 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]) a, (![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 73 (by decide) j=i := by
      apply Fin.ext
      change 73+(i.val-73)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp27 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb90 : i.val < 90
  · let j : Fin 11 := ⟨i.val-79,by omega⟩
    have eq : ∀ a : Fin 11,
        representativePattern (chartIndex 79 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]]]) a) := by decide +kernel
    have same : chartIndex 79 (by decide) j=i := by
      apply Fin.ext
      change 79+(i.val-79)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp28 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb95 : i.val < 95
  · let j : Fin 5 := ⟨i.val-90,by omega⟩
    have eq : ∀ a : Fin 5,
        representativePattern (chartIndex 90 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 90 (by decide) j=i := by
      apply Fin.ext
      change 90+(i.val-90)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp29 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb96 : i.val < 96
  · let j : Fin 1 := ⟨i.val-95,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 95 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![true,false,false],![true,false,false]]]) a) := by decide +kernel
    have same : chartIndex 95 (by decide) j=i := by
      apply Fin.ext
      change 95+(i.val-95)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p0 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb103 : i.val < 103
  · let j : Fin 7 := ⟨i.val-96,by omega⟩
    have eq : ∀ a : Fin 7,
        representativePattern (chartIndex 96 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 96 (by decide) j=i := by
      apply Fin.ext
      change 96+(i.val-96)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp30 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb110 : i.val < 110
  · let j : Fin 7 := ⟨i.val-103,by omega⟩
    have eq : ∀ a : Fin 7,
        representativePattern (chartIndex 103 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]) a, (![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 103 (by decide) j=i := by
      apply Fin.ext
      change 103+(i.val-103)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp31 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb114 : i.val < 114
  · let j : Fin 4 := ⟨i.val-110,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 110 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 110 (by decide) j=i := by
      apply Fin.ext
      change 110+(i.val-110)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp32 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb118 : i.val < 118
  · let j : Fin 4 := ⟨i.val-114,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 114 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]) a, (![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 114 (by decide) j=i := by
      apply Fin.ext
      change 114+(i.val-114)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp33 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb127 : i.val < 127
  · let j : Fin 9 := ⟨i.val-118,by omega⟩
    have eq : ∀ a : Fin 9,
        representativePattern (chartIndex 118 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]]]) a, (![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 118 (by decide) j=i := by
      apply Fin.ext
      change 118+(i.val-118)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp34 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb136 : i.val < 136
  · let j : Fin 9 := ⟨i.val-127,by omega⟩
    have eq : ∀ a : Fin 9,
        representativePattern (chartIndex 127 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]) a, (![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 127 (by decide) j=i := by
      apply Fin.ext
      change 127+(i.val-127)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp35 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb146 : i.val < 146
  · let j : Fin 10 := ⟨i.val-136,by omega⟩
    have eq : ∀ a : Fin 10,
        representativePattern (chartIndex 136 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 136 (by decide) j=i := by
      apply Fin.ext
      change 136+(i.val-136)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp36 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb168 : i.val < 168
  · let j : Fin 22 := ⟨i.val-146,by omega⟩
    have eq : ∀ a : Fin 22,
        representativePattern (chartIndex 146 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]]]) a) := by decide +kernel
    have same : chartIndex 146 (by decide) j=i := by
      apply Fin.ext
      change 146+(i.val-146)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp37 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb195 : i.val < 195
  · let j : Fin 27 := ⟨i.val-168,by omega⟩
    have eq : ∀ a : Fin 27,
        representativePattern (chartIndex 168 (by decide) a) =
          ((![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]) a, (![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 168 (by decide) j=i := by
      apply Fin.ext
      change 168+(i.val-168)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp38 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb197 : i.val < 197
  · let j : Fin 2 := ⟨i.val-195,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 195 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]) a, (![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 195 (by decide) j=i := by
      apply Fin.ext
      change 195+(i.val-195)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp39 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb199 : i.val < 199
  · let j : Fin 2 := ⟨i.val-197,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 197 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]) a, (![![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 197 (by decide) j=i := by
      apply Fin.ext
      change 197+(i.val-197)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp40 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb201 : i.val < 201
  · let j : Fin 2 := ⟨i.val-199,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 199 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]) a, (![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,false,false]]]) a) := by decide +kernel
    have same : chartIndex 199 (by decide) j=i := by
      apply Fin.ext
      change 199+(i.val-199)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp41 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb204 : i.val < 204
  · let j : Fin 3 := ⟨i.val-201,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 201 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 201 (by decide) j=i := by
      apply Fin.ext
      change 201+(i.val-201)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp42 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb205 : i.val < 205
  · let j : Fin 1 := ⟨i.val-204,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 204 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 204 (by decide) j=i := by
      apply Fin.ext
      change 204+(i.val-204)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp43 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb207 : i.val < 207
  · let j : Fin 2 := ⟨i.val-205,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 205 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 205 (by decide) j=i := by
      apply Fin.ext
      change 205+(i.val-205)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp44 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb209 : i.val < 209
  · let j : Fin 2 := ⟨i.val-207,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 207 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 207 (by decide) j=i := by
      apply Fin.ext
      change 207+(i.val-207)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp45 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb211 : i.val < 211
  · let j : Fin 2 := ⟨i.val-209,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 209 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 209 (by decide) j=i := by
      apply Fin.ext
      change 209+(i.val-209)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp46 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb216 : i.val < 216
  · let j : Fin 5 := ⟨i.val-211,by omega⟩
    have eq : ∀ a : Fin 5,
        representativePattern (chartIndex 211 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]) a, (![![![true,true,true],![true,true,false],![true,true,true]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]]]) a) := by decide +kernel
    have same : chartIndex 211 (by decide) j=i := by
      apply Fin.ext
      change 211+(i.val-211)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp47 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb221 : i.val < 221
  · let j : Fin 5 := ⟨i.val-216,by omega⟩
    have eq : ∀ a : Fin 5,
        representativePattern (chartIndex 216 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,true]],![![true,true,true],![true,true,false],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 216 (by decide) j=i := by
      apply Fin.ext
      change 216+(i.val-216)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp48 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb227 : i.val < 227
  · let j : Fin 6 := ⟨i.val-221,by omega⟩
    have eq : ∀ a : Fin 6,
        representativePattern (chartIndex 221 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 221 (by decide) j=i := by
      apply Fin.ext
      change 221+(i.val-221)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp49 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb228 : i.val < 228
  · let j : Fin 1 := ⟨i.val-227,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 227 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 227 (by decide) j=i := by
      apply Fin.ext
      change 227+(i.val-227)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p1 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb231 : i.val < 231
  · let j : Fin 3 := ⟨i.val-228,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 228 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 228 (by decide) j=i := by
      apply Fin.ext
      change 228+(i.val-228)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp50 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb232 : i.val < 232
  · let j : Fin 1 := ⟨i.val-231,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 231 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 231 (by decide) j=i := by
      apply Fin.ext
      change 231+(i.val-231)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp51 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb235 : i.val < 235
  · let j : Fin 3 := ⟨i.val-232,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 232 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 232 (by decide) j=i := by
      apply Fin.ext
      change 232+(i.val-232)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp52 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb236 : i.val < 236
  · let j : Fin 1 := ⟨i.val-235,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 235 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,1,0]]]) a, (![![![true,true,true],![true,true,false],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 235 (by decide) j=i := by
      apply Fin.ext
      change 235+(i.val-235)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p2 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb239 : i.val < 239
  · let j : Fin 3 := ⟨i.val-236,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 236 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]) a, (![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 236 (by decide) j=i := by
      apply Fin.ext
      change 236+(i.val-236)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp53 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb241 : i.val < 241
  · let j : Fin 2 := ⟨i.val-239,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 239 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]) a, (![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 239 (by decide) j=i := by
      apply Fin.ext
      change 239+(i.val-239)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp54 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb243 : i.val < 243
  · let j : Fin 2 := ⟨i.val-241,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 241 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]) a, (![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 241 (by decide) j=i := by
      apply Fin.ext
      change 241+(i.val-241)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp55 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb247 : i.val < 247
  · let j : Fin 4 := ⟨i.val-243,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 243 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]) a, (![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 243 (by decide) j=i := by
      apply Fin.ext
      change 243+(i.val-243)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp56 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb251 : i.val < 251
  · let j : Fin 4 := ⟨i.val-247,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 247 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]) a, (![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 247 (by decide) j=i := by
      apply Fin.ext
      change 247+(i.val-247)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp57 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb252 : i.val < 252
  · let j : Fin 1 := ⟨i.val-251,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 251 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,false,false],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 251 (by decide) j=i := by
      apply Fin.ext
      change 251+(i.val-251)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p3 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb257 : i.val < 257
  · let j : Fin 5 := ⟨i.val-252,by omega⟩
    have eq : ∀ a : Fin 5,
        representativePattern (chartIndex 252 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 252 (by decide) j=i := by
      apply Fin.ext
      change 252+(i.val-252)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp58 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb259 : i.val < 259
  · let j : Fin 2 := ⟨i.val-257,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 257 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 257 (by decide) j=i := by
      apply Fin.ext
      change 257+(i.val-257)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp59 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb267 : i.val < 267
  · let j : Fin 8 := ⟨i.val-259,by omega⟩
    have eq : ∀ a : Fin 8,
        representativePattern (chartIndex 259 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]) a, (![![![true,true,true],![false,true,true],![true,true,true]],![![true,true,true],![false,true,true],![true,true,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 259 (by decide) j=i := by
      apply Fin.ext
      change 259+(i.val-259)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp60 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb268 : i.val < 268
  · let j : Fin 1 := ⟨i.val-267,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 267 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![false,true,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 267 (by decide) j=i := by
      apply Fin.ext
      change 267+(i.val-267)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp61 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb275 : i.val < 275
  · let j : Fin 7 := ⟨i.val-268,by omega⟩
    have eq : ∀ a : Fin 7,
        representativePattern (chartIndex 268 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![true,true,false]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 268 (by decide) j=i := by
      apply Fin.ext
      change 268+(i.val-268)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp62 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb278 : i.val < 278
  · let j : Fin 3 := ⟨i.val-275,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 275 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]) a, (![![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 275 (by decide) j=i := by
      apply Fin.ext
      change 275+(i.val-275)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp63 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb285 : i.val < 285
  · let j : Fin 7 := ⟨i.val-278,by omega⟩
    have eq : ∀ a : Fin 7,
        representativePattern (chartIndex 278 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 278 (by decide) j=i := by
      apply Fin.ext
      change 278+(i.val-278)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp64 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb298 : i.val < 298
  · let j : Fin 13 := ⟨i.val-285,by omega⟩
    have eq : ∀ a : Fin 13,
        representativePattern (chartIndex 285 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]) a, (![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 285 (by decide) j=i := by
      apply Fin.ext
      change 285+(i.val-285)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp65 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb323 : i.val < 323
  · let j : Fin 25 := ⟨i.val-298,by omega⟩
    have eq : ∀ a : Fin 25,
        representativePattern (chartIndex 298 (by decide) a) =
          ((![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]) a, (![![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 298 (by decide) j=i := by
      apply Fin.ext
      change 298+(i.val-298)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advCommonp66 p commonLo commonHi j X (by simpa only [he] using broad)
  by_cases hb324 : i.val < 324
  · let j : Fin 1 := ⟨i.val-323,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 323 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![true,false,true]]]) a) := by decide +kernel
    have same : chartIndex 323 (by decide) j=i := by
      apply Fin.ext
      change 323+(i.val-323)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact exception323 p ha hb j X (by simpa only [he] using h)
  by_cases hb325 : i.val < 325
  · let j : Fin 1 := ⟨i.val-324,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 324 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 324 (by decide) j=i := by
      apply Fin.ext
      change 324+(i.val-324)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p4 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb326 : i.val < 326
  · let j : Fin 1 := ⟨i.val-325,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 325 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 325 (by decide) j=i := by
      apply Fin.ext
      change 325+(i.val-325)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p5 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb327 : i.val < 327
  · let j : Fin 1 := ⟨i.val-326,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 326 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 326 (by decide) j=i := by
      apply Fin.ext
      change 326+(i.val-326)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact exception326 p ha hb j X (by simpa only [he] using h)
  by_cases hb328 : i.val < 328
  · let j : Fin 1 := ⟨i.val-327,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 327 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![true,false,false]]]) a) := by decide +kernel
    have same : chartIndex 327 (by decide) j=i := by
      apply Fin.ext
      change 327+(i.val-327)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p6 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb330 : i.val < 330
  · let j : Fin 2 := ⟨i.val-328,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 328 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 328 (by decide) j=i := by
      apply Fin.ext
      change 328+(i.val-328)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p7 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb331 : i.val < 331
  · let j : Fin 1 := ⟨i.val-330,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 330 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 330 (by decide) j=i := by
      apply Fin.ext
      change 330+(i.val-330)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact exception330 p ha hb j X (by simpa only [he] using h)
  by_cases hb332 : i.val < 332
  · let j : Fin 1 := ⟨i.val-331,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 331 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,false,true]]]) a) := by decide +kernel
    have same : chartIndex 331 (by decide) j=i := by
      apply Fin.ext
      change 331+(i.val-331)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact exception331 p ha hb j X (by simpa only [he] using h)
  by_cases hb334 : i.val < 334
  · let j : Fin 2 := ⟨i.val-332,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 332 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 332 (by decide) j=i := by
      apply Fin.ext
      change 332+(i.val-332)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p8 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb335 : i.val < 335
  · let j : Fin 1 := ⟨i.val-334,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 334 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 334 (by decide) j=i := by
      apply Fin.ext
      change 334+(i.val-334)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact exception334 p ha hb j X (by simpa only [he] using h)
  by_cases hb336 : i.val < 336
  · let j : Fin 1 := ⟨i.val-335,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 335 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,false,false]]]) a) := by decide +kernel
    have same : chartIndex 335 (by decide) j=i := by
      apply Fin.ext
      change 335+(i.val-335)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p9 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb337 : i.val < 337
  · let j : Fin 1 := ⟨i.val-336,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 336 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 336 (by decide) j=i := by
      apply Fin.ext
      change 336+(i.val-336)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p10 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb339 : i.val < 339
  · let j : Fin 2 := ⟨i.val-337,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 337 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 337 (by decide) j=i := by
      apply Fin.ext
      change 337+(i.val-337)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p11 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb343 : i.val < 343
  · let j : Fin 4 := ⟨i.val-339,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 339 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 339 (by decide) j=i := by
      apply Fin.ext
      change 339+(i.val-339)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p12 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb348 : i.val < 348
  · let j : Fin 5 := ⟨i.val-343,by omega⟩
    have eq : ∀ a : Fin 5,
        representativePattern (chartIndex 343 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]) a, (![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]],![![true,true,true],![true,false,true],![false,true,true]]]) a) := by decide +kernel
    have same : chartIndex 343 (by decide) j=i := by
      apply Fin.ext
      change 343+(i.val-343)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p13 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb352 : i.val < 352
  · let j : Fin 4 := ⟨i.val-348,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 348 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]) a, (![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 348 (by decide) j=i := by
      apply Fin.ext
      change 348+(i.val-348)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p14 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb358 : i.val < 358
  · let j : Fin 6 := ⟨i.val-352,by omega⟩
    have eq : ∀ a : Fin 6,
        representativePattern (chartIndex 352 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]]]) a) := by decide +kernel
    have same : chartIndex 352 (by decide) j=i := by
      apply Fin.ext
      change 352+(i.val-352)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p15 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb362 : i.val < 362
  · let j : Fin 4 := ⟨i.val-358,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 358 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 358 (by decide) j=i := by
      apply Fin.ext
      change 358+(i.val-358)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p16 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb368 : i.val < 368
  · let j : Fin 6 := ⟨i.val-362,by omega⟩
    have eq : ∀ a : Fin 6,
        representativePattern (chartIndex 362 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]) a, (![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 362 (by decide) j=i := by
      apply Fin.ext
      change 362+(i.val-362)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p17 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb371 : i.val < 371
  · let j : Fin 3 := ⟨i.val-368,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 368 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,false,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 368 (by decide) j=i := by
      apply Fin.ext
      change 368+(i.val-368)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p18 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb377 : i.val < 377
  · let j : Fin 6 := ⟨i.val-371,by omega⟩
    have eq : ∀ a : Fin 6,
        representativePattern (chartIndex 371 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 371 (by decide) j=i := by
      apply Fin.ext
      change 371+(i.val-371)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p19 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb386 : i.val < 386
  · let j : Fin 9 := ⟨i.val-377,by omega⟩
    have eq : ∀ a : Fin 9,
        representativePattern (chartIndex 377 (by decide) a) =
          ((![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]) a, (![![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 377 (by decide) j=i := by
      apply Fin.ext
      change 377+(i.val-377)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p20 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb387 : i.val < 387
  · let j : Fin 1 := ⟨i.val-386,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 386 (by decide) a) =
          ((![![![0,1,2],![1,2,0],![2,0,1]]]) a, (![![![true,true,true],![true,true,false],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 386 (by decide) j=i := by
      apply Fin.ext
      change 386+(i.val-386)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact exception386 p ha hb j X (by simpa only [he] using h)
  by_cases hb390 : i.val < 390
  · let j : Fin 3 := ⟨i.val-387,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 387 (by decide) a) =
          ((![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]) a, (![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 387 (by decide) j=i := by
      apply Fin.ext
      change 387+(i.val-387)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p21 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb392 : i.val < 392
  · let j : Fin 2 := ⟨i.val-390,by omega⟩
    have eq : ∀ a : Fin 2,
        representativePattern (chartIndex 390 (by decide) a) =
          ((![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]) a, (![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,false]]]) a) := by decide +kernel
    have same : chartIndex 390 (by decide) j=i := by
      apply Fin.ext
      change 390+(i.val-390)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p22 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb393 : i.val < 393
  · let j : Fin 1 := ⟨i.val-392,by omega⟩
    have eq : ∀ a : Fin 1,
        representativePattern (chartIndex 392 (by decide) a) =
          ((![![![0,1,2],![1,2,0],![2,0,1]]]) a, (![![![true,true,true],![false,false,true],![true,true,true]]]) a) := by decide +kernel
    have same : chartIndex 392 (by decide) j=i := by
      apply Fin.ext
      change 392+(i.val-392)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p23 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb396 : i.val < 396
  · let j : Fin 3 := ⟨i.val-393,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 393 (by decide) a) =
          ((![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]) a, (![![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]]]) a) := by decide +kernel
    have same : chartIndex 393 (by decide) j=i := by
      apply Fin.ext
      change 393+(i.val-393)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p24 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb400 : i.val < 400
  · let j : Fin 4 := ⟨i.val-396,by omega⟩
    have eq : ∀ a : Fin 4,
        representativePattern (chartIndex 396 (by decide) a) =
          ((![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]) a, (![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 396 (by decide) j=i := by
      apply Fin.ext
      change 396+(i.val-396)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p25 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb406 : i.val < 406
  · let j : Fin 6 := ⟨i.val-400,by omega⟩
    have eq : ∀ a : Fin 6,
        representativePattern (chartIndex 400 (by decide) a) =
          ((![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]) a, (![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]]]) a) := by decide +kernel
    have same : chartIndex 400 (by decide) j=i := by
      apply Fin.ext
      change 400+(i.val-400)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p26 p ha hb j X (by simpa only [he] using anchored)
  by_cases hb409 : i.val < 409
  · let j : Fin 3 := ⟨i.val-406,by omega⟩
    have eq : ∀ a : Fin 3,
        representativePattern (chartIndex 406 (by decide) a) =
          ((![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]) a, (![![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]) a) := by decide +kernel
    have same : chartIndex 406 (by decide) j=i := by
      apply Fin.ext
      change 406+(i.val-406)=i.val
      omega
    have he := eq j
    rw [same] at he
    exact Hlawka350.advB0Span2p27 p ha hb j X (by simpa only [he] using anchored)
  omega

theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ)) {K B C : ℝ}
    {X : Fin 3 → Fin 3 → ℝ} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) X o s) (hFine : RawFrame p K B X)
    (hNeg : tripleDeficit p C X<0) :
    ∃ (Y : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → Fin 3 → Fin 3),
      (OrderedChart p ((127327/100000 : ℝ)+(9/2 : ℝ)*(1/(7/2 : ℝ)-1/p)) (3*((17381/25000 : ℝ)-(9/5 : ℝ)*(1/(7/2 : ℝ)-1/p))) (730599/1000000 : ℝ) Y v (fun _ _ => true) ∧ ∀ i, v i 0=i) ∧
      RawFrame p K B Y ∧ tripleDeficit p C Y<0 := by
  exact positive_chart_of_adverse_exclusions h hFine hNeg (excludeCharts p ha hb)

#print axioms solution
