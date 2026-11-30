-- Prove2me | solution 1 for Hlawka330.cyclic2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:03:26.846974+00:00
-- url     : https://prove2.me/submissions/798c2d63-84a3-4f37-ac58-ae285f0fd790

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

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
namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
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

end HlawkaSchatten.DiagonalCutoff4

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


end HlawkaSchatten.DiagonalCutoff12

end

section

/- The cyclic-vector norm identities and permutation average are adapted from
   Ezzeri Esa, bwdaugherty and Yuxuan Xu's Apache-2.0 Hlawka-Schatten proofs. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set
open scoped BigOperators

set_option autoImplicit false

namespace HlawkaSchatten.MiddlePrimal

/-- The first cyclic witness vector `(-t, 1, 1)`. -/
def cyclicX (t : ℝ) : Fin 3 → ℝ := ![-t, 1, 1]
/-- The second cyclic witness vector `(1, -t, 1)`. -/
def cyclicY (t : ℝ) : Fin 3 → ℝ := ![1, -t, 1]
/-- The third cyclic witness vector `(1, 1, -t)`. -/
def cyclicZ (t : ℝ) : Fin 3 → ℝ := ![1, 1, -t]

/-- The `p`-norm of `cyclicX t` equals `cyclicA p t`. -/
theorem lpNorm_cyclicX {p t : ℝ} (ht : 0 ≤ t) :
    lpNorm p (cyclicX t) = cyclicA p t := by
  simp [lpNorm, cyclicX, cyclicA, Fin.sum_univ_three, abs_of_nonneg ht]
  congr 1
  ring

/-- The `p`-norm of `cyclicY t` equals `cyclicA p t`. -/
theorem lpNorm_cyclicY {p t : ℝ} (ht : 0 ≤ t) :
    lpNorm p (cyclicY t) = cyclicA p t := by
  simp [lpNorm, cyclicY, cyclicA, Fin.sum_univ_three, abs_of_nonneg ht]
  congr 1
  ring

/-- The `p`-norm of `cyclicZ t` equals `cyclicA p t`. -/
theorem lpNorm_cyclicZ {p t : ℝ} (ht : 0 ≤ t) :
    lpNorm p (cyclicZ t) = cyclicA p t := by
  simp [lpNorm, cyclicZ, cyclicA, Fin.sum_univ_three, abs_of_nonneg ht]
  congr 1
  ring

/-- The `p`-norm of `cyclicX + cyclicY` equals `cyclicB`. -/
theorem lpNorm_cyclicXY (p t : ℝ) :
    lpNorm p (cyclicX t + cyclicY t) = cyclicB p t := by
  have he : cyclicX t + cyclicY t = ![1 - t, 1 - t, 2] := by
    ext i
    fin_cases i <;> simp [cyclicX, cyclicY] <;> ring
  rw [he]
  simp [lpNorm, cyclicB, Fin.sum_univ_three]
  congr 1
  ring

/-- The `p`-norm of `cyclicX + cyclicZ` equals `cyclicB`. -/
theorem lpNorm_cyclicXZ (p t : ℝ) :
    lpNorm p (cyclicX t + cyclicZ t) = cyclicB p t := by
  have he : cyclicX t + cyclicZ t = ![1 - t, 2, 1 - t] := by
    ext i
    fin_cases i <;> simp [cyclicX, cyclicZ] <;> ring
  rw [he]
  simp [lpNorm, cyclicB, Fin.sum_univ_three]
  congr 1
  ring

/-- The `p`-norm of `cyclicY + cyclicZ` equals `cyclicB`. -/
theorem lpNorm_cyclicYZ (p t : ℝ) :
    lpNorm p (cyclicY t + cyclicZ t) = cyclicB p t := by
  have he : cyclicY t + cyclicZ t = ![2, 1 - t, 1 - t] := by
    ext i
    fin_cases i <;> simp [cyclicY, cyclicZ] <;> ring
  rw [he]
  simp [lpNorm, cyclicB, Fin.sum_univ_three]
  congr 1
  ring

/-- The `p`-norm of the cyclic total `X + Y + Z` equals `3^(1/p) |2-t|`. -/
theorem lpNorm_cyclicXYZ {p : ℝ} (hp : 0 < p) (t : ℝ) :
    lpNorm p (cyclicX t + cyclicY t + cyclicZ t) =
      (3 : ℝ) ^ (1 / p) * |2 - t| := by
  have he : cyclicX t + cyclicY t + cyclicZ t = fun _ ↦ 2 - t := by
    ext i
    fin_cases i <;> simp [cyclicX, cyclicY, cyclicZ] <;> ring
  rw [he, lpNorm_const hp]
  simp

/-- The triple deficit of the cyclic family equals `3A - 3^(1/p)|2-t|`. -/
theorem cyclic_tripleGap {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    tripleGap (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) =
      3 * cyclicA p t - (3 : ℝ) ^ (1 / p) * |2 - t| := by
  rw [tripleGap, lpNorm_cyclicX ht, lpNorm_cyclicY ht, lpNorm_cyclicZ ht,
    lpNorm_cyclicXYZ hp]
  ring

/-- The pair-deficit sum of the cyclic family equals `6A - 3B`. -/
theorem cyclic_pairGapSum {p t : ℝ} (ht : 0 ≤ t) :
    pairGapSum (lpNorm p) (cyclicX t) (cyclicY t) (cyclicZ t) =
      6 * cyclicA p t - 3 * cyclicB p t := by
  simp only [pairGapSum, pairGap, lpNorm_cyclicX ht, lpNorm_cyclicY ht,
    lpNorm_cyclicZ ht, lpNorm_cyclicXY, lpNorm_cyclicXZ, lpNorm_cyclicYZ]
  ring


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000

private theorem seam_cyclicA_support {p b t s u : ℝ}
    (hp : 1<p) (hpb : p≤b) (ht : 0≤t)
    (hs : s∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1)
    (hPower : s^(b/(b-1))+2*u^(b/(b-1))≤1) :
    s*t+2*u≤cyclicA p t := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval hp (hp.trans_le hpb) hpb
    ![-s,u,u] (cyclicX t)
  rw [lpNorm_cyclicX ht] at h
  have hAbs (i : Fin 3) : |(![-s,u,u] : Fin 3 → ℝ) i|≤1 := by
    fin_cases i <;> simp [abs_of_nonneg hs.1,abs_of_nonneg hu.1,hs.2,hu.2]
  have hPow : ∑ i : Fin 3, |(![-s,u,u] : Fin 3 → ℝ) i|^(b/(b-1)) ≤ 1 := by
    simp [Fin.sum_univ_three,abs_of_nonneg hs.1,abs_of_nonneg hu.1]
    linarith only [hPower]
  have H := h hAbs hPow
  simp [Fin.sum_univ_three,cyclicX] at H
  linarith only [H]

private theorem seam_cyclicB_chord {p a b r : ℝ} (hp : 1<p) (hr : r∈Icc (0:ℝ) 1) :
    cyclicB p ((1-r)*a+r*b) ≤ (1-r)*cyclicB p a+r*cyclicB p b := by
  let row (t : ℝ) := cyclicX t+cyclicY t
  have hRow : row ((1-r)*a+r*b) = (1-r) • row a+r • row b := by
    ext i
    fin_cases i <;> simp [row,cyclicX,cyclicY,Pi.smul_apply,smul_eq_mul] <;> ring
  have hNorm : lpNorm p (row ((1-r)*a+r*b)) ≤
      (1-r)*lpNorm p (row a)+r*lpNorm p (row b) := by
    rw [hRow]
    have H := lpNorm_add hp.le ((1-r) • row a) (r • row b)
    simpa only [lpNorm_smul (zero_lt_one.trans hp),abs_of_nonneg (sub_nonneg.mpr hr.2),
      abs_of_nonneg hr.1] using H
  simpa only [row,lpNorm_cyclicXY] using hNorm

theorem seam_cyclic_ratio_le_of_support_chord {p k a b t s u B0 B1 C : ℝ}
    (hp : 1<p) (hk : 1/2≤k) (ht : t∈Icc (1/2:ℝ) 2)
    (hab : a<b) (htab : t∈Icc a b)
    (hs : s∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1)
    (hPower : s^(p/(p-1))+2*u^(p/(p-1))≤1)
    (hB0 : cyclicB p a≤B0) (hB1 : cyclicB p b≤B1)
    (hC : C≤(3:ℝ)^(1/p))
    (hL : 3*k*B0≤(6*k-3)*(s*a+2*u)+C*(2-a))
    (hU : 3*k*B1≤(6*k-3)*(s*b+2*u)+C*(2-b)) :
    cyclicRatio p t≤k := by
  let r := (t-a)/(b-a)
  have hr0 : 0≤r := div_nonneg (sub_nonneg.mpr htab.1) (sub_nonneg.mpr hab.le)
  have hr1 : r≤1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right htab.2 a)
  have hComb : t=(1-r)*a+r*b := by
    dsimp only [r]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  have hA : s*t+2*u≤cyclicA p t :=
    seam_cyclicA_support hp le_rfl (by linarith only [ht.1]) hs hu hPower
  have hB : cyclicB p t≤(1-r)*B0+r*B1 := by
    rw [hComb]
    exact (seam_cyclicB_chord hp ⟨hr0,hr1⟩).trans
      (add_le_add (mul_le_mul_of_nonneg_left hB0 (sub_nonneg.mpr hr1))
        (mul_le_mul_of_nonneg_left hB1 hr0))
  have hMargin : 3*k*((1-r)*B0+r*B1)≤(6*k-3)*(s*t+2*u)+C*(2-t) := calc
    _ = (1-r)*(3*k*B0)+r*(3*k*B1) := by ring
    _ ≤ (1-r)*((6*k-3)*(s*a+2*u)+C*(2-a))+r*((6*k-3)*(s*b+2*u)+C*(2-b)) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hr1)) (mul_le_mul_of_nonneg_left hU hr0)
    _ = _ := by rw [hComb]; ring
  exact HlawkaSchatten.DiagonalCutoff4.cyclicRatio_upper_from_affine hp ht hk hA hC hB hMargin

end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false

private theorem rpow_chord_upper {m M x r : ℝ} (hm : 0≤m) (hx : m≤x) (hX : x≤M)
    (hmm : m<M) (hr : 1≤r) :
    (M-m)*x^r≤(M-x)*m^r+(x-m)*M^r := by
  let a := (M-x)/(M-m)
  let b := (x-m)/(M-m)
  have hpos := sub_pos.mpr hmm
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr hX) hpos.le
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr hx) hpos.le
  have hab : a+b=1 := by
    dsimp [a,b]
    field_simp
    ring
  have hmix : a • m+b • M=x := by
    simp only [smul_eq_mul,a,b]
    field_simp
    ring
  have H := (convexOn_rpow hr).2 (show m∈Set.Ici 0 from hm)
    (show M∈Set.Ici 0 from hm.trans hmm.le) ha hb hab
  rw [hmix] at H
  simp only [smul_eq_mul] at H
  calc
    (M-m)*x^r ≤ (M-m)*(a*m^r+b*M^r) := mul_le_mul_of_nonneg_left H hpos.le
    _ = (M-x)*m^r+(x-m)*M^r := by
      dsimp [a,b]
      field_simp

private theorem replicated_moment_upper {m M x y r : ℝ} (hm : 0≤m)
    (hx : m≤x) (hX : x≤M) (hy : m≤y) (hY : y≤M)
    (hmm : m<M) (hr : 1≤r) (hS : x+2*y=1) (hT : M+2*m=1) :
    x^r+2*y^r≤M^r+2*m^r := by
  have hpos := sub_pos.mpr hmm
  have hc := rpow_chord_upper hm hx hX hmm hr
  have hd := rpow_chord_upper hm hy hY hmm hr
  suffices (M-m)*(x^r+2*y^r)≤(M-m)*(M^r+2*m^r) by
    exact le_of_mul_le_mul_left this hpos
  have h1 : (M-x)+2*(M-y)=2*(M-m) := by linarith only [hS,hT]
  have h2 : (x-m)+2*(y-m)=M-m := by linarith only [hS,hT]
  calc
    (M-m)*(x^r+2*y^r) ≤ ((M-x)*m^r+(x-m)*M^r)+2*((M-y)*m^r+(y-m)*M^r) := by
      nlinarith only [hc,hd]
    _ = ((M-x)+2*(M-y))*m^r+((x-m)+2*(y-m))*M^r := by ring
    _ = (M-m)*(M^r+2*m^r) := by rw [h1,h2]; ring

private theorem replicated_moment_lower {x y r : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hr : 1≤r) (hS : x+2*y=1) : 3*(1/3:ℝ)^r≤x^r+2*y^r := by
  have H := (convexOn_rpow hr).2 (show x∈Set.Ici 0 from hx)
    (show y∈Set.Ici 0 from hy) (by norm_num : (0:ℝ)≤1/3) (by norm_num : (0:ℝ)≤2/3)
    (by norm_num : (1/3:ℝ)+2/3=1)
  have hmix : (1/3:ℝ) • x+(2/3:ℝ) • y=(1/3:ℝ) := by
    simp only [smul_eq_mul]
    linarith only [hS]
  rw [hmix] at H
  simp only [smul_eq_mul] at H
  linarith only [H]

private theorem cyclic_power_ratios {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) :
    (3:ℝ)/((3:ℝ)^(b/a)) ≤ (t^b+2)/(t^a+2)^(b/a) ∧
      (t^b+2)/(t^a+2)^(b/a) ≤ (2*|1-t|^b+(2:ℝ)^b)/(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
  have ha₀ : 0<a := by linarith only [ha]
  have ht₀ : 0≤t := by linarith only [ht.1]
  let v := t^a
  let w := |1-t|^a
  let u := (2:ℝ)^a
  let A := v+2
  let B := 2*w+u
  have hv : 0≤v := Real.rpow_nonneg ht₀ _
  have hw : 0≤w := Real.rpow_nonneg (abs_nonneg _) _
  have hu₂ : 2≤u := by
    simpa [u] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha.le
  have hu : 0≤u := by linarith only [hu₂]
  have hA : 0<A := by dsimp [A]; linarith only [hv]
  have hB : 0<B := by dsimp [B]; linarith only [hw,hu₂]
  have hAbs1 : |1-t|≤1 := abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht₀]⟩
  have hAbsT : |1-t|≤t := abs_le.mpr ⟨by linarith,by linarith only [ht.1]⟩
  have hw₁ : w≤1 := by simpa [w] using Real.rpow_le_rpow (abs_nonneg _) hAbs1 ha₀.le
  have hwv : w≤v := Real.rpow_le_rpow (abs_nonneg _) hAbsT ha₀.le
  have hwv₂ : w*v≤u := by
    dsimp [w,v,u]
    rw [← Real.mul_rpow (abs_nonneg _) ht₀]
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) ht₀)
      ((mul_le_mul_of_nonneg_right hAbs1 ht₀).trans (by simpa using ht.2)) ha₀.le
  have h2w : 2*w≤u*v :=
    (mul_le_mul_of_nonneg_left hwv (by norm_num)).trans (mul_le_mul_of_nonneg_right hu₂ hv)
  have hmV : w/B≤v/A := (div_le_div_iff₀ hB hA).2 (by
    dsimp [A,B]
    nlinarith only [h2w,mul_nonneg hw hv])
  have hmOne : w/B≤1/A := (div_le_div_iff₀ hB hA).2 (by
    dsimp [A,B]
    nlinarith only [hwv₂])
  have hMV : v/A≤u/B := (div_le_div_iff₀ hA hB).2 (by
    dsimp [A,B]
    nlinarith only [hwv₂])
  have hMOne : 1/A≤u/B := (div_le_div_iff₀ hA hB).2 (by
    dsimp [A,B]
    nlinarith only [hw₁,hu₂,mul_nonneg hu hv])
  have hr : 1≤b/a := (le_div_iff₀ ha₀).2 (by simpa using hab)
  have hmeet : w/B<u/B := (div_lt_div_iff_of_pos_right hB).2 (by linarith only [hw₁,hu₂])
  have hS : v/A+2*(1/A)=1 := by dsimp [A]; field_simp
  have hT : u/B+2*(w/B)=1 := by dsimp [B]; field_simp; ring
  have hL := replicated_moment_lower (div_nonneg hv hA.le)
    (one_div_nonneg.mpr hA.le) hr hS
  have hU := replicated_moment_upper (div_nonneg hw hB.le) hmV hMV hmOne hMOne hmeet hr hS hT
  have hMul : a*(b/a)=b := by field_simp
  have hv' : v^(b/a)=t^b := by dsimp [v]; rw [← Real.rpow_mul ht₀,hMul]
  have hw' : w^(b/a)=|1-t|^b := by dsimp [w]; rw [← Real.rpow_mul (abs_nonneg _),hMul]
  have hu' : u^(b/a)=(2:ℝ)^b := by dsimp [u]; rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),hMul]
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤3),Real.one_rpow] at hL
  rw [Real.div_rpow hv hA.le, Real.div_rpow (by norm_num : (0:ℝ)≤1) hA.le, Real.one_rpow,hv'] at hL hU
  rw [Real.div_rpow hu hB.le,Real.div_rpow hw hB.le,hw',hu'] at hU
  constructor
  · simpa only [← mul_div_assoc,mul_one,← add_div] using hL
  · simpa only [← mul_div_assoc,mul_one,← add_div,add_comm ((2:ℝ)^b)] using hU

private theorem rpow_from_exponent {a b x : ℝ} (ha : a≠0) (hx : 0≤x) :
    x^b=(x^a)^(b/a) := by
  rw [← Real.rpow_mul hx]
  congr 1
  field_simp

private theorem cyclic_uniform_power {p : ℝ} (hp : 0<p) : ((3:ℝ)^(1/p))^p=3 := by
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤3),one_div_mul_cancel hp.ne',Real.rpow_one]

private theorem cyclic_pair_pos (p t : ℝ) : 0<cyclicB p t := by
  unfold cyclicB
  positivity

private theorem cyclic_normalized_comparisons {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) :
    (3:ℝ)^(1/b)/cyclicA b t≤(3:ℝ)^(1/a)/cyclicA a t ∧
      cyclicB a t/cyclicA a t≤cyclicB b t/cyclicA b t := by
  have ha₀ : 0<a := by linarith only [ha]
  have hb₀ : 0<b := ha₀.trans_le hab
  have ht₀ : 0≤t := by linarith only [ht.1]
  have hAa := cyclicA_pos (p:=a) ht₀
  have hAb := cyclicA_pos (p:=b) ht₀
  have hBa := cyclic_pair_pos a t
  have hBb := cyclic_pair_pos b t
  have hCa : 0<(3:ℝ)^(1/a) := by positivity
  have hCb : 0<(3:ℝ)^(1/b) := by positivity
  have hARow : (cyclicA b t/cyclicA a t)^b=(t^b+2)/(t^a+2)^(b/a) := by
    have hAden : (cyclicA a t)^b=(t^a+2)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hAa.le,cyclicA_rpow ha₀ ht₀]
    rw [Real.div_rpow hAb.le hAa.le,cyclicA_rpow hb₀ ht₀,hAden]
  have hBPair : (cyclicB b t/cyclicB a t)^b=
      (2*|1-t|^b+(2:ℝ)^b)/(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
    have hBden : (cyclicB a t)^b=(2*|1-t|^a+(2:ℝ)^a)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hBa.le,cyclicB_rpow ha₀]
    rw [Real.div_rpow hBb.le hBa.le,cyclicB_rpow hb₀,hBden]
  have hCUniform : ((3:ℝ)^(1/b)/(3:ℝ)^(1/a))^b=3/(3:ℝ)^(b/a) := by
    have hCden : ((3:ℝ)^(1/a))^b=(3:ℝ)^(b/a) := by
      rw [rpow_from_exponent ha₀.ne' hCa.le,cyclic_uniform_power ha₀]
    rw [Real.div_rpow hCb.le hCa.le,cyclic_uniform_power hb₀,hCden]
  have hP := cyclic_power_ratios ha hab ht
  have hCtoA := (Real.rpow_le_rpow_iff (div_nonneg hCb.le hCa.le)
    (div_nonneg hAb.le hAa.le) hb₀).1 (by rw [hCUniform,hARow]; exact hP.1)
  have hAtoB := (Real.rpow_le_rpow_iff (div_nonneg hAb.le hAa.le)
    (div_nonneg hBb.le hBa.le) hb₀).1 (by rw [hARow,hBPair]; exact hP.2)
  constructor
  · apply (div_le_div_iff₀ hAb hAa).2
    have H := (div_le_div_iff₀ hCa hAa).1 hCtoA
    simpa only [mul_comm] using H
  · apply (div_le_div_iff₀ hAa hAb).2
    have H := (div_le_div_iff₀ hAa hBa).1 hAtoB
    simpa only [mul_comm] using H

private theorem cyclic_normalized_denominator {p t : ℝ} (hp : 1<p) (ht : 0≤t) :
    0<2-cyclicB p t/cyclicA p t :=
  sub_pos.mpr ((div_lt_iff₀ (cyclicA_pos ht)).2 (by linarith only [cyclic_denominator_pos hp ht]))

private theorem cyclic_normalized_numerator {p t : ℝ} (hp : 1<p) (ht : t∈Set.Icc (1/2:ℝ) 2) :
    0≤1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3) := by
  have hp₀ : 0<p := by linarith only [hp]
  have ht₀ : 0≤t := by linarith only [ht.1]
  have hA := cyclicA_pos (p:=p) ht₀
  have hPow : (2:ℝ)≤(2:ℝ)^p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp.le
  have hMain : (3:ℝ)^(1/p)≤2*cyclicA p t := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp₀).1
    rw [cyclic_uniform_power hp₀,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hA.le,cyclicA_rpow hp₀ ht₀]
    calc
      (3:ℝ)≤2*2 := by norm_num
      _≤(2:ℝ)^p*(t^p+2) := mul_le_mul hPow
        (by linarith only [Real.rpow_nonneg ht₀ p]) (by norm_num) (by positivity)
  have hDist : |2-t|≤3/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [ht.1]
  apply sub_nonneg.mpr
  rw [div_mul_div_comm]
  apply (div_le_iff₀ (by positivity)).2
  have H := mul_le_mul hMain hDist (abs_nonneg _) (by positivity)
  linarith only [H]

private theorem cyclic_normalized_ratio {p t : ℝ} (hp : 1<p) (ht : 0≤t) :
    cyclicRatio p t=
      (1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3))/(2-cyclicB p t/cyclicA p t) := by
  have hA := cyclicA_pos (p:=p) ht
  have hD := cyclic_denominator_pos hp ht
  have hD' : 0<2*cyclicA p t-cyclicB p t := by linarith only [hD]
  have hDEq : 6*cyclicA p t-3*cyclicB p t=3*(2*cyclicA p t-cyclicB p t) := by ring
  have hNormD : 2-cyclicB p t/cyclicA p t=(2*cyclicA p t-cyclicB p t)/cyclicA p t := by
    field_simp [hA.ne'] <;> ring
  have hNormN : 1-((3:ℝ)^(1/p)/cyclicA p t)*(|2-t|/3)=
      (3*cyclicA p t-(3:ℝ)^(1/p)*|2-t|)/(3*cyclicA p t) := by
    field_simp [hA.ne'] <;> ring
  rw [cyclicRatio,hDEq,hNormD,hNormN]
  field_simp [hA.ne',hD'.ne'] <;> ring

theorem cyclicRatio_monotone_exponent {a b t : ℝ} (ha : 1<a) (hab : a≤b)
    (ht : t∈Set.Icc (1/2:ℝ) 2) : cyclicRatio a t≤cyclicRatio b t := by
  have hb := ha.trans_le hab
  have ht₀ : 0≤t := by linarith only [ht.1]
  obtain ⟨hC,hB⟩ := cyclic_normalized_comparisons ha hab ht
  rw [cyclic_normalized_ratio ha ht₀,cyclic_normalized_ratio hb ht₀]
  have hDist : 0≤|2-t|/3 := by positivity
  have hNum := sub_le_sub_left (mul_le_mul_of_nonneg_right hC hDist) (1:ℝ)
  have hDen := sub_le_sub_left hB (2:ℝ)
  exact (div_le_div_of_nonneg_right hNum (cyclic_normalized_denominator ha ht₀).le).trans
    (div_le_div_of_nonneg_left ((cyclic_normalized_numerator ha ht).trans hNum)
      (cyclic_normalized_denominator hb ht₀) hDen)

theorem cyclicConstant_monotone_exponent {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    cyclicConstant a≤cyclicConstant b := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained ha
  rw [← he]
  exact (cyclicRatio_monotone_exponent ha hab ht).trans (cyclicRatio_le_constant (ha.trans_le hab) ht)


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold

end

open Set HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction

private theorem exactLower : (6179/5000 : ℝ)≤cyclicConstant (17/5 : ℝ) := by
  have htp : (159/200 : ℝ)^(17/5 : ℝ)≤(4584038298871/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(159/200:ℚ)) (y:=(4584038298871/10000000000000:ℚ)) (p:=(17/5:ℚ)) ⟨159, 100, -1⟩ ⟨4584038298871, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hA : cyclicA (17/5 : ℝ) (159/200 : ℝ)≤(3257151922173/2500000000000 : ℝ) := by
    unfold cyclicA
    rw [show (1:ℝ)/(17/5 : ℝ)=(5/17 : ℝ) by norm_num]
    have H : (24584038298871/10000000000000 : ℝ)^(5/17 : ℝ)≤(3257151922173/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(24584038298871/10000000000000:ℚ)) (y:=(3257151922173/2500000000000:ℚ)) (p:=(5/17:ℚ)) ⟨24584038298871, 20000000000000, 1⟩ ⟨3257151922173, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans H
    linarith only [htp]
  have hB : (20005092247797/10000000000000 : ℝ)≤cyclicB (17/5 : ℝ) (159/200 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(17/5 : ℝ)=(5/17 : ℝ) by norm_num, show |(1:ℝ)-(159/200 : ℝ)|=(41/200 : ℝ) by norm_num]
    have hTail : (22852469181/5000000000000 : ℝ)≤(41/200 : ℝ)^(17/5 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(41/200:ℚ)) (y:=(22852469181/5000000000000:ℚ)) (p:=(17/5:ℚ)) ⟨41, 25, -3⟩ ⟨22852469181, 19531250000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (105560632861831/10000000000000 : ℝ)≤(2 : ℝ)^(17/5 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2:ℚ)) (y:=(105560632861831/10000000000000:ℚ)) (p:=(17/5:ℚ)) ⟨1, 1, 1⟩ ⟨105560632861831, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (20005092247797/10000000000000 : ℝ)≤(21130408547711/2000000000000 : ℝ)^(5/17 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(21130408547711/2000000000000:ℚ)) (y:=(20005092247797/10000000000000:ℚ)) (p:=(5/17:ℚ)) ⟨21130408547711, 16000000000000, 3⟩ ⟨20005092247797, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine hRoot.trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
    linarith only [hTail,hMain]
  have hC : (3:ℝ)^(1/(17/5 : ℝ))≤(13814328551943/10000000000000 : ℝ) := by
    rw [show (1:ℝ)/(17/5 : ℝ)=(5/17 : ℝ) by norm_num]
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(13814328551943/10000000000000:ℚ)) (p:=(5/17:ℚ)) ⟨3, 2, 1⟩ ⟨13814328551943, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact (cyclicConstant_lower_from_bounds (by norm_num : (1:ℝ)<(17/5 : ℝ))
    (by norm_num : (159/200 : ℝ)∈Icc (1/2:ℝ) 2) (by norm_num : (1/2:ℝ)≤(6179/5000 : ℝ))
    hA hC hB (by norm_num)).le

private theorem exactTotal : (13749788436193/10000000000000 : ℝ)≤(3:ℝ)^(1/(69/20 : ℝ)) := by
  rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num]
  exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3:ℚ)) (y:=(13749788436193/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨3, 2, 1⟩ ⟨13749788436193, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)

private theorem exactRatio0 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (1/2 : ℝ) (11/16 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (1/2 : ℝ)≤(4019301823049/2000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(1/2 : ℝ)|=(1/2 : ℝ) by norm_num]
    have hTail : (1/2 : ℝ)^(69/20 : ℝ)≤(915053559967/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(915053559967/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -1⟩ ⟨915053559967, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (55556663830143/5000000000000 : ℝ)^(20/69 : ℝ)≤(4019301823049/2000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(55556663830143/5000000000000:ℚ)) (y:=(4019301823049/2000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨55556663830143, 40000000000000, 3⟩ ⟨4019301823049, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (11/16 : ℝ)≤(10009580327813/5000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(11/16 : ℝ)|=(5/16 : ℝ) by norm_num]
    have hTail : (5/16 : ℝ)^(69/20 : ℝ)≤(90407108449/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/16:ℚ)) (y:=(90407108449/5000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨5, 4, -2⟩ ⟨90407108449, 78125000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (27411212243537/2500000000000 : ℝ)^(20/69 : ℝ)≤(10009580327813/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(27411212243537/2500000000000:ℚ)) (y:=(10009580327813/5000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨27411212243537, 20000000000000, 3⟩ ⟨10009580327813, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (2516788096132118787/15625000000000000000 : ℝ)^(69/49 : ℝ)≤(95559536849/1250000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2516788096132118787/15625000000000000000:ℚ)) (y:=(95559536849/1250000000000:ℚ)) (p:=(69/49:ℚ)) ⟨2516788096132118787, 1953125000000000000, -3⟩ ⟨95559536849, 78125000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (288846928680630684309/500000000000000000000 : ℝ)^(69/49 : ℝ)≤(2308880891097/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(288846928680630684309/500000000000000000000:ℚ)) (y:=(2308880891097/5000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨288846928680630684309, 250000000000000000000, -1⟩ ⟨2308880891097, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (2516788096132118787/15625000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(288846928680630684309/500000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (95559536849/1250000000000 : ℝ)+2*(2308880891097/5000000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio1 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (11/16 : ℝ) (47/64 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (11/16 : ℝ)≤(10009580327813/5000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(11/16 : ℝ)|=(5/16 : ℝ) by norm_num]
    have hTail : (5/16 : ℝ)^(69/20 : ℝ)≤(90407108449/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5/16:ℚ)) (y:=(90407108449/5000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨5, 4, -2⟩ ⟨90407108449, 78125000000, -6⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (27411212243537/2500000000000 : ℝ)^(20/69 : ℝ)≤(10009580327813/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(27411212243537/2500000000000:ℚ)) (y:=(10009580327813/5000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨27411212243537, 20000000000000, 3⟩ ⟨10009580327813, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (47/64 : ℝ)≤(5002735673273/2500000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(47/64 : ℝ)|=(17/64 : ℝ) by norm_num]
    have hTail : (17/64 : ℝ)^(69/20 : ℝ)≤(103211447407/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(17/64:ℚ)) (y:=(103211447407/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨17, 16, -2⟩ ⟨103211447407, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (54744821717583/5000000000000 : ℝ)^(20/69 : ℝ)≤(5002735673273/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(54744821717583/5000000000000:ℚ)) (y:=(5002735673273/2500000000000:ℚ)) (p:=(20/69:ℚ)) ⟨54744821717583, 40000000000000, 3⟩ ⟨5002735673273, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (239337936171520614351/1000000000000000000000 : ℝ)^(69/49 : ℝ)≤(1335201664031/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(239337936171520614351/1000000000000000000000:ℚ)) (y:=(1335201664031/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨239337936171520614351, 125000000000000000000, -3⟩ ⟨1335201664031, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (552108656143613383353/1000000000000000000000 : ℝ)^(69/49 : ℝ)≤(173295963903/400000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(552108656143613383353/1000000000000000000000:ℚ)) (y:=(173295963903/400000000000:ℚ)) (p:=(69/49:ℚ)) ⟨552108656143613383353, 500000000000000000000, -1⟩ ⟨173295963903, 100000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (239337936171520614351/1000000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(552108656143613383353/1000000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (1335201664031/10000000000000 : ℝ)+2*(173295963903/400000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio2 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (47/64 : ℝ) (97/128 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (47/64 : ℝ)≤(5002735673273/2500000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(47/64 : ℝ)|=(17/64 : ℝ) by norm_num]
    have hTail : (17/64 : ℝ)^(69/20 : ℝ)≤(103211447407/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(17/64:ℚ)) (y:=(103211447407/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨17, 16, -2⟩ ⟨103211447407, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (54744821717583/5000000000000 : ℝ)^(20/69 : ℝ)≤(5002735673273/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(54744821717583/5000000000000:ℚ)) (y:=(5002735673273/2500000000000:ℚ)) (p:=(20/69:ℚ)) ⟨54744821717583, 40000000000000, 3⟩ ⟨5002735673273, 5000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (97/128 : ℝ)≤(1000397895649/500000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(97/128 : ℝ)|=(31/128 : ℝ) by norm_num]
    have hTail : (31/128 : ℝ)^(69/20 : ℝ)≤(3001811657/400000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(31/128:ℚ)) (y:=(3001811657/400000000000:ℚ)) (p:=(69/20:ℚ)) ⟨31, 16, -3⟩ ⟨3001811657, 1562500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (54716655561601/5000000000000 : ℝ)^(20/69 : ℝ)≤(1000397895649/500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(54716655561601/5000000000000:ℚ)) (y:=(1000397895649/500000000000:ℚ)) (p:=(20/69:ℚ)) ⟨54716655561601, 40000000000000, 3⟩ ⟨1000397895649, 1000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (264847606724223906273/1000000000000000000000 : ℝ)^(69/49 : ℝ)≤(384967659181/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(264847606724223906273/1000000000000000000000:ℚ)) (y:=(384967659181/2500000000000:ℚ)) (p:=(69/49:ℚ)) ⟨264847606724223906273, 250000000000000000000, -2⟩ ⟨384967659181, 312500000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (271407736070222612157/500000000000000000000 : ℝ)^(69/49 : ℝ)≤(4230064611229/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(271407736070222612157/500000000000000000000:ℚ)) (y:=(4230064611229/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨271407736070222612157, 250000000000000000000, -1⟩ ⟨4230064611229, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (264847606724223906273/1000000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(271407736070222612157/500000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (384967659181/2500000000000 : ℝ)+2*(4230064611229/10000000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio3 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (97/128 : ℝ) (25/32 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (97/128 : ℝ)≤(1000397895649/500000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(97/128 : ℝ)|=(31/128 : ℝ) by norm_num]
    have hTail : (31/128 : ℝ)^(69/20 : ℝ)≤(3001811657/400000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(31/128:ℚ)) (y:=(3001811657/400000000000:ℚ)) (p:=(69/20:ℚ)) ⟨31, 16, -3⟩ ⟨3001811657, 1562500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (54716655561601/5000000000000 : ℝ)^(20/69 : ℝ)≤(1000397895649/500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(54716655561601/5000000000000:ℚ)) (y:=(1000397895649/500000000000:ℚ)) (p:=(20/69:ℚ)) ⟨54716655561601, 40000000000000, 3⟩ ⟨1000397895649, 1000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (25/32 : ℝ)≤(20005602207721/10000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(25/32 : ℝ)|=(7/32 : ℝ) by norm_num]
    have hTail : (7/32 : ℝ)^(69/20 : ℝ)≤(52822726359/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7/32:ℚ)) (y:=(52822726359/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨7, 4, -3⟩ ⟨52822726359, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (10938886599307/1000000000000 : ℝ)^(20/69 : ℝ)≤(20005602207721/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10938886599307/1000000000000:ℚ)) (y:=(20005602207721/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨10938886599307, 8000000000000, 3⟩ ⟨20005602207721, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (282230753099592440781/1000000000000000000000 : ℝ)^(69/49 : ℝ)≤(842037067781/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(282230753099592440781/1000000000000000000000:ℚ)) (y:=(842037067781/5000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨282230753099592440781, 250000000000000000000, -2⟩ ⟨842037067781, 625000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (268114313571556837473/500000000000000000000 : ℝ)^(69/49 : ℝ)≤(415796286181/1000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(268114313571556837473/500000000000000000000:ℚ)) (y:=(415796286181/1000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨268114313571556837473, 250000000000000000000, -1⟩ ⟨415796286181, 250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (282230753099592440781/1000000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(268114313571556837473/500000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (842037067781/5000000000000 : ℝ)+2*(415796286181/1000000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio4 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (25/32 : ℝ) (103/128 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (25/32 : ℝ)≤(20005602207721/10000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(25/32 : ℝ)|=(7/32 : ℝ) by norm_num]
    have hTail : (7/32 : ℝ)^(69/20 : ℝ)≤(52822726359/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7/32:ℚ)) (y:=(52822726359/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨7, 4, -3⟩ ⟨52822726359, 39062500000, -8⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (10938886599307/1000000000000 : ℝ)^(20/69 : ℝ)≤(20005602207721/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10938886599307/1000000000000:ℚ)) (y:=(20005602207721/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨10938886599307, 8000000000000, 3⟩ ⟨20005602207721, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (103/128 : ℝ)≤(4000757940713/2000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(103/128 : ℝ)|=(25/128 : ℝ) by norm_num]
    have hTail : (25/128 : ℝ)^(69/20 : ℝ)≤(35728816829/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(25/128:ℚ)) (y:=(35728816829/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨25, 16, -3⟩ ⟨35728816829, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (10935467817401/1000000000000 : ℝ)^(20/69 : ℝ)≤(4000757940713/2000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10935467817401/1000000000000:ℚ)) (y:=(4000757940713/2000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨10935467817401, 8000000000000, 3⟩ ⟨4000757940713, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (11994291148357087317/40000000000000000000 : ℝ)^(69/49 : ℝ)≤(1834046525527/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11994291148357087317/40000000000000000000:ℚ)) (y:=(1834046525527/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨11994291148357087317, 10000000000000000000, -2⟩ ⟨1834046525527, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (264671526256984710963/500000000000000000000 : ℝ)^(69/49 : ℝ)≤(1020744166707/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(264671526256984710963/500000000000000000000:ℚ)) (y:=(1020744166707/2500000000000:ℚ)) (p:=(69/49:ℚ)) ⟨264671526256984710963, 250000000000000000000, -1⟩ ⟨1020744166707, 625000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (11994291148357087317/40000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(264671526256984710963/500000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (1834046525527/10000000000000 : ℝ)+2*(1020744166707/2500000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio5 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (103/128 : ℝ) (53/64 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (103/128 : ℝ)≤(4000757940713/2000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(103/128 : ℝ)|=(25/128 : ℝ) by norm_num]
    have hTail : (25/128 : ℝ)^(69/20 : ℝ)≤(35728816829/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(25/128:ℚ)) (y:=(35728816829/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨25, 16, -3⟩ ⟨35728816829, 19531250000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (10935467817401/1000000000000 : ℝ)^(20/69 : ℝ)≤(4000757940713/2000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(10935467817401/1000000000000:ℚ)) (y:=(4000757940713/2000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨10935467817401, 8000000000000, 3⟩ ⟨4000757940713, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (53/64 : ℝ)≤(20002438408159/10000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(53/64 : ℝ)|=(11/64 : ℝ) by norm_num]
    have hTail : (11/64 : ℝ)^(69/20 : ℝ)≤(459741649/200000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11/64:ℚ)) (y:=(459741649/200000000000:ℚ)) (p:=(69/20:ℚ)) ⟨11, 8, -3⟩ ⟨459741649, 390625000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (27332298676313/2500000000000 : ℝ)^(20/69 : ℝ)≤(20002438408159/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(27332298676313/2500000000000:ℚ)) (y:=(20002438408159/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨27332298676313, 20000000000000, 3⟩ ⟨20002438408159, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (63535320208946791557/200000000000000000000 : ℝ)^(69/49 : ℝ)≤(1989362337387/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(63535320208946791557/200000000000000000000:ℚ)) (y:=(1989362337387/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨63535320208946791557, 50000000000000000000, -2⟩ ⟨1989362337387, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (522173396079565986987/1000000000000000000000 : ℝ)^(69/49 : ℝ)≤(4005318760897/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(522173396079565986987/1000000000000000000000:ℚ)) (y:=(4005318760897/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨522173396079565986987, 500000000000000000000, -1⟩ ⟨4005318760897, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (63535320208946791557/200000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(522173396079565986987/1000000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (1989362337387/10000000000000 : ℝ)+2*(4005318760897/10000000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio6 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (53/64 : ℝ) (7/8 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (53/64 : ℝ)≤(20002438408159/10000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(53/64 : ℝ)|=(11/64 : ℝ) by norm_num]
    have hTail : (11/64 : ℝ)^(69/20 : ℝ)≤(459741649/200000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(11/64:ℚ)) (y:=(459741649/200000000000:ℚ)) (p:=(69/20:ℚ)) ⟨11, 8, -3⟩ ⟨459741649, 390625000, -9⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (27332298676313/2500000000000 : ℝ)^(20/69 : ℝ)≤(20002438408159/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(27332298676313/2500000000000:ℚ)) (y:=(20002438408159/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨27332298676313, 20000000000000, 3⟩ ⟨20002438408159, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (7/8 : ℝ)≤(40001625681/20000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(7/8 : ℝ)|=(1/8 : ℝ) by norm_num]
    have hTail : (1/8 : ℝ)^(69/20 : ℝ)≤(3830977041/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/8:ℚ)) (y:=(3830977041/5000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -3⟩ ⟨3830977041, 2441406250, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (27324636112129/2500000000000 : ℝ)^(20/69 : ℝ)≤(40001625681/20000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(27324636112129/2500000000000:ℚ)) (y:=(40001625681/20000000000:ℚ)) (p:=(20/69:ℚ)) ⟨27324636112129, 20000000000000, 3⟩ ⟨40001625681, 40000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (68931197644388016663/200000000000000000000 : ℝ)^(69/49 : ℝ)≤(1115664777073/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(68931197644388016663/200000000000000000000:ℚ)) (y:=(1115664777073/5000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨68931197644388016663, 50000000000000000000, -2⟩ ⟨1115664777073, 625000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (31932678724773209559/62500000000000000000 : ℝ)^(69/49 : ℝ)≤(3884335152517/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(31932678724773209559/62500000000000000000:ℚ)) (y:=(3884335152517/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨31932678724773209559, 31250000000000000000, -1⟩ ⟨3884335152517, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (68931197644388016663/200000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(31932678724773209559/62500000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (1115664777073/5000000000000 : ℝ)+2*(3884335152517/10000000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio7 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (7/8 : ℝ) (31/32 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (7/8 : ℝ)≤(40001625681/20000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(7/8 : ℝ)|=(1/8 : ℝ) by norm_num]
    have hTail : (1/8 : ℝ)^(69/20 : ℝ)≤(3830977041/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/8:ℚ)) (y:=(3830977041/5000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -3⟩ ⟨3830977041, 2441406250, -11⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (27324636112129/2500000000000 : ℝ)^(20/69 : ℝ)≤(40001625681/20000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(27324636112129/2500000000000:ℚ)) (y:=(40001625681/20000000000:ℚ)) (p:=(20/69:ℚ)) ⟨27324636112129, 20000000000000, 3⟩ ⟨40001625681, 40000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (31/32 : ℝ)≤(20000006806437/10000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(31/32 : ℝ)|=(1/32 : ℝ) by norm_num]
    have hTail : (1/32 : ℝ)^(69/20 : ℝ)≤(32077653/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/32:ℚ)) (y:=(32077653/5000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -5⟩ ⟨2052969792, 1220703125, -18⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (27320837212741/2500000000000 : ℝ)^(20/69 : ℝ)≤(20000006806437/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(27320837212741/2500000000000:ℚ)) (y:=(20000006806437/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨27320837212741, 20000000000000, 3⟩ ⟨20000006806437, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (398899018504109775069/1000000000000000000000 : ℝ)^(69/49 : ℝ)≤(1370628940691/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(398899018504109775069/1000000000000000000000:ℚ)) (y:=(1370628940691/5000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨398899018504109775069, 250000000000000000000, -2⟩ ⟨1370628940691, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (486873879428961157023/1000000000000000000000 : ℝ)^(69/49 : ℝ)≤(36293709889/100000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(486873879428961157023/1000000000000000000000:ℚ)) (y:=(36293709889/100000000000:ℚ)) (p:=(69/49:ℚ)) ⟨486873879428961157023, 250000000000000000000, -2⟩ ⟨36293709889, 25000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (398899018504109775069/1000000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(486873879428961157023/1000000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (1370628940691/5000000000000 : ℝ)+2*(36293709889/100000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio8 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (31/32 : ℝ) (17/16 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (31/32 : ℝ)≤(20000006806437/10000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(31/32 : ℝ)|=(1/32 : ℝ) by norm_num]
    have hTail : (1/32 : ℝ)^(69/20 : ℝ)≤(32077653/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/32:ℚ)) (y:=(32077653/5000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -5⟩ ⟨2052969792, 1220703125, -18⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (27320837212741/2500000000000 : ℝ)^(20/69 : ℝ)≤(20000006806437/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(27320837212741/2500000000000:ℚ)) (y:=(20000006806437/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨27320837212741, 20000000000000, 3⟩ ⟨20000006806437, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (17/16 : ℝ)≤(625002324457/312500000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(17/16 : ℝ)|=(1/16 : ℝ) by norm_num]
    have hTail : (1/16 : ℝ)^(69/20 : ℝ)≤(175277459/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/16:ℚ)) (y:=(175277459/2500000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -4⟩ ⟨1402219672, 1220703125, -14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (13660577845003/1250000000000 : ℝ)^(20/69 : ℝ)≤(625002324457/312500000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13660577845003/1250000000000:ℚ)) (y:=(625002324457/312500000000:ℚ)) (p:=(20/69:ℚ)) ⟨13660577845003, 10000000000000, 3⟩ ⟨625002324457, 625000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (93994835279751637803/200000000000000000000 : ℝ)^(69/49 : ℝ)≤(1726619538223/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(93994835279751637803/200000000000000000000:ℚ)) (y:=(1726619538223/5000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨93994835279751637803, 50000000000000000000, -2⟩ ⟨1726619538223, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (113114223005157758637/250000000000000000000 : ℝ)^(69/49 : ℝ)≤(3273380391367/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(113114223005157758637/250000000000000000000:ℚ)) (y:=(3273380391367/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨113114223005157758637, 62500000000000000000, -2⟩ ⟨3273380391367, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (93994835279751637803/200000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(113114223005157758637/250000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (1726619538223/5000000000000 : ℝ)+2*(3273380391367/10000000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio9 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (17/16 : ℝ) (5/4 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (17/16 : ℝ)≤(625002324457/312500000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(17/16 : ℝ)|=(1/16 : ℝ) by norm_num]
    have hTail : (1/16 : ℝ)^(69/20 : ℝ)≤(175277459/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/16:ℚ)) (y:=(175277459/2500000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -4⟩ ⟨1402219672, 1220703125, -14⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (13660577845003/1250000000000 : ℝ)^(20/69 : ℝ)≤(625002324457/312500000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(13660577845003/1250000000000:ℚ)) (y:=(625002324457/312500000000:ℚ)) (p:=(20/69:ℚ)) ⟨13660577845003, 10000000000000, 3⟩ ⟨625002324457, 625000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (5/4 : ℝ)≤(20008878595681/10000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(5/4 : ℝ)|=(1/4 : ℝ) by norm_num]
    have hTail : (1/4 : ℝ)^(69/20 : ℝ)≤(83732301761/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/4:ℚ)) (y:=(83732301761/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -2⟩ ⟨83732301761, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (54725342571937/5000000000000 : ℝ)^(20/69 : ℝ)≤(20008878595681/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(54725342571937/5000000000000:ℚ)) (y:=(20008878595681/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨54725342571937, 40000000000000, 3⟩ ⟨20008878595681, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (71131677211783220769/125000000000000000000 : ℝ)^(69/49 : ℝ)≤(4520802138353/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(71131677211783220769/125000000000000000000:ℚ)) (y:=(4520802138353/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨71131677211783220769, 62500000000000000000, -1⟩ ⟨4520802138353, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (49840945443690540579/125000000000000000000 : ℝ)^(69/49 : ℝ)≤(2739598860413/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(49840945443690540579/125000000000000000000:ℚ)) (y:=(2739598860413/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨49840945443690540579, 31250000000000000000, -2⟩ ⟨2739598860413, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (71131677211783220769/125000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(49840945443690540579/125000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (4520802138353/10000000000000 : ℝ)+2*(2739598860413/10000000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactRatio10 (t : ℝ) (ht : t∈Icc (1/2:ℝ) 2) (htab : t∈Icc (5/4 : ℝ) (2 : ℝ)) :
    cyclicRatio (69/20 : ℝ) t≤(6273/5000 : ℝ) := by
  have hB0 : cyclicB (69/20 : ℝ) (5/4 : ℝ)≤(20008878595681/10000000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(5/4 : ℝ)|=(1/4 : ℝ) by norm_num]
    have hTail : (1/4 : ℝ)^(69/20 : ℝ)≤(83732301761/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/4:ℚ)) (y:=(83732301761/10000000000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, -2⟩ ⟨83732301761, 78125000000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (54725342571937/5000000000000 : ℝ)^(20/69 : ℝ)≤(20008878595681/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(54725342571937/5000000000000:ℚ)) (y:=(20008878595681/10000000000000:ℚ)) (p:=(20/69:ℚ)) ⟨54725342571937, 40000000000000, 3⟩ ⟨20008878595681, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hB1 : cyclicB (69/20 : ℝ) (2 : ℝ)≤(33597434553/16000000000 : ℝ) := by
    unfold cyclicB
    rw [show (1:ℝ)/(69/20 : ℝ)=(20/69 : ℝ) by norm_num, show |(1:ℝ)-(2 : ℝ)|=(1 : ℝ) by norm_num]
    have hTail : (1 : ℝ)^(69/20 : ℝ)≤(10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
    have hMain : (2 : ℝ)^(69/20 : ℝ)≤(1707550320943/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2:ℚ)) (y:=(1707550320943/156250000000:ℚ)) (p:=(69/20:ℚ)) ⟨1, 1, 1⟩ ⟨1707550320943, 1250000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    have hRoot : (64641610270177/5000000000000 : ℝ)^(20/69 : ℝ)≤(33597434553/16000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(64641610270177/5000000000000:ℚ)) (y:=(33597434553/16000000000:ℚ)) (p:=(20/69:ℚ)) ⟨64641610270177, 40000000000000, 3⟩ ⟨33597434553, 32000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
    refine (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)).trans hRoot
    linarith only [hTail,hMain]
  have hv : (797758175831318161911/1000000000000000000000 : ℝ)^(69/49 : ℝ)≤(7274760806943/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(797758175831318161911/1000000000000000000000:ℚ)) (y:=(7274760806943/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨797758175831318161911, 500000000000000000000, -1⟩ ⟨7274760806943, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hu : (48563559863464396509/200000000000000000000 : ℝ)^(69/49 : ℝ)≤(1362619526119/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(48563559863464396509/200000000000000000000:ℚ)) (y:=(1362619526119/10000000000000:ℚ)) (p:=(69/49:ℚ)) ⟨48563559863464396509, 25000000000000000000, -3⟩ ⟨1362619526119, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have hP : (797758175831318161911/1000000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))+2*(48563559863464396509/200000000000000000000 : ℝ)^((69/20 : ℝ)/((69/20 : ℝ)-1))≤1 := by
    rw [show (69/20 : ℝ)/((69/20 : ℝ)-1)=(69/49 : ℝ) by norm_num]
    linarith only [hv,hu,(by norm_num : (7274760806943/10000000000000 : ℝ)+2*(1362619526119/10000000000000 : ℝ)≤1)]
  exact seam_cyclic_ratio_le_of_support_chord (by norm_num) (by norm_num) ht (by norm_num) htab
    (by norm_num) (by norm_num) hP hB0 hB1 exactTotal (by norm_num) (by norm_num)

private theorem exactUpper : cyclicConstant (69/20 : ℝ)≤(6273/5000 : ℝ) := by
  apply cyclicConstant_upper_of_ratios (by norm_num)
  intro t ht
  by_cases h0 : t≤(11/16 : ℝ)
  · exact exactRatio0 t ht ⟨ht.1,h0⟩
  by_cases h1 : t≤(47/64 : ℝ)
  · exact exactRatio1 t ht ⟨(le_of_not_ge h0),h1⟩
  by_cases h2 : t≤(97/128 : ℝ)
  · exact exactRatio2 t ht ⟨(le_of_not_ge h1),h2⟩
  by_cases h3 : t≤(25/32 : ℝ)
  · exact exactRatio3 t ht ⟨(le_of_not_ge h2),h3⟩
  by_cases h4 : t≤(103/128 : ℝ)
  · exact exactRatio4 t ht ⟨(le_of_not_ge h3),h4⟩
  by_cases h5 : t≤(53/64 : ℝ)
  · exact exactRatio5 t ht ⟨(le_of_not_ge h4),h5⟩
  by_cases h6 : t≤(7/8 : ℝ)
  · exact exactRatio6 t ht ⟨(le_of_not_ge h5),h6⟩
  by_cases h7 : t≤(31/32 : ℝ)
  · exact exactRatio7 t ht ⟨(le_of_not_ge h6),h7⟩
  by_cases h8 : t≤(17/16 : ℝ)
  · exact exactRatio8 t ht ⟨(le_of_not_ge h7),h8⟩
  by_cases h9 : t≤(5/4 : ℝ)
  · exact exactRatio9 t ht ⟨(le_of_not_ge h8),h9⟩
  exact exactRatio10 t ht ⟨(le_of_not_ge h9),ht.2⟩

theorem solution (p : ℝ) :
    ((17/5:ℚ):ℝ)≤p → p≤((69/20:ℚ):ℝ) → ((6179/5000:ℚ):ℝ)≤cyclicConstant p ∧ cyclicConstant p≤((6273/5000:ℚ):ℝ) := by
  intro ha hb
  have hLo : (17/5 : ℝ)≤p := by simpa only [Rat.cast_div,Rat.cast_ofNat] using ha
  have hHi : p≤(69/20 : ℝ) := by simpa only [Rat.cast_div,Rat.cast_ofNat] using hb
  have hK0 := exactLower.trans (cyclicConstant_monotone_exponent (by norm_num) hLo)
  have hK1 := (cyclicConstant_monotone_exponent ((by norm_num : (1:ℝ)<(17/5 : ℝ)).trans_le hLo) hHi).trans exactUpper
  simpa only [Rat.cast_div,Rat.cast_ofNat] using And.intro hK0 hK1

#print axioms solution
